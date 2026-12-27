import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s34751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 936853183077679166) (lf 90117)) (node (lf 125905692565667) (lf 8412616101106624823320) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1144050659022061688) (lf 15503843527) (lf 15503843527)) (node (lf 1099004218327990436) (lf 828747003763834900) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900803498022609030) (lf 1008889888475185176) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 981901278542774316) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 101166210834470) (lf 121509793849485) (lf 121509793849485)) (node (lf 1949904) (lf 7453250300183650320406) (lf 1949904) (lf 1949904))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1117015860944044084) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 74772696530952) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 909817289648668704) (lf 1810621) (lf 1810621))) (node (node (lf 6107127827) (lf 1035947767908483083) (lf 6107127827) (lf 6107127827)) (node (lf 12819341497) (lf 9371927876426256826426) (lf 12819341497) (lf 12819341497)) (node (lf 14832804045) (lf 8781316788803793485836) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 7453277330577507614758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3391845) (lf 936857581124190278) (lf 1335431)) (node (lf 1035923583015338118) (lf 9150593950447406153752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846534) (lf 81369766297620) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552868493) (lf 1008900883591462956) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 134704133898320) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 747682203089240090) (lf 2007267) (lf 2007267))) (node (node (lf 3556974613) (lf 1026922976333217803) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 8412616117599299239990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966907031) (lf 7305703361494888349704) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 891817184522125344) (lf 3227907) (lf 3227907))) (node (node (lf 2214764557) (lf 1117018059967332363) (lf 2214764557) (lf 2214764557)) (node (lf 15235326147) (lf 981901280421822536) (lf 15235326147) (lf 15235326147)) (node (lf 15101321375) (lf 7674539165976971395084) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 891803992664358950) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527831560) (lf 1035922479140732972) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114362699792520) (lf 134699569905676) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040878251) (lf 101165002588180) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 112159246352436) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 1008908577555300404) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 6051198663690790535176) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7453223280784909303834) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 1035937872303685643) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987383320) (lf 882780300735184904) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 6862963498122637312024) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 9371981927318366765128) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600517712) (lf 828752500785184780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 93465468403754) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 765696606900404250) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 828747003898052630) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 2214731789) (lf 136348770959412) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1035940071326974004) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 7674521149379438624776) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 792718202718519322) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 119860995612762) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 8412616119798322495546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999920078253867162) (lf 5534689831825006821388) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 101166076461092) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 1143997876691959832) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150621000632472748108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 101164465848332) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 936856486981271620) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 8191246189211708604484) (lf 155659)) (node (lf 1026915284114751620) (lf 954875281389748248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9371954915616207143002) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 7453178241490100633620) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 1143997877296545816) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1117009267364134956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 134701986283568) (lf 121509793800333) (lf 121509793800333)) (node (lf 1704112) (lf 909828289865531414) (lf 1704112) (lf 1704112))) (node (node (lf 10134659219) (lf 1116992771199516683) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1144039658134208564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 855775192826560544) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590957989897410068490) (lf 1026943869403299936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466222612656) (lf 9371954898024021098554) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701915) (lf 7453160222693544607756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1071965570348154950) (lf 1597579)) (node (lf 3288653861) (lf 9371972893730832941080) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852041) (lf 1103458883646619656) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 8191093040436098662420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 1035922481355735084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 918834384642424884) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 5460866824533992112136) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 882790193923620890) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 1116994970222805003) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 954875283403014198) (lf 136351858475160) (lf 136351858475160)) (node (lf 122059885166742) (lf 855785093397463048) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 909835981346619424) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873453092876) (lf 1144039659006836836) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161633475) (lf 1117009269243183176) (lf 14161633475) (lf 14161633475)) (node (lf 17114587355) (lf 747674506507845644) (lf 17114587355) (lf 17114587355)) (node (lf 3391803) (lf 909818391173873702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7379517379178834346028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 134699570364428) (lf 50032947060803) (lf 50032947060803)) (node (lf 15973761194) (lf 891794095985967124) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302667) (lf 14228217908) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 918844280247222324) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 7231790284410349322248) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 6494001596149522546714) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 1144024264971190283) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 8486511180285328752694) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 891787499989942280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 7453232293481722200100) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 8412490000317058220056) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1117009269511618636) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 6272640659568023879692) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 7453340386469849055280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 954873083708637228) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 134705073340448) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958095) (lf 693636811892932630) (lf 1958095) (lf 1958095))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 123159530176564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709085556881) (lf 6051225685288554807304) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988130267224) (lf 101165405241370) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573015638421438472) (lf 125358553751652) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 17114325179) (lf 8043699252721969889338) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 6124985642184786214924) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 882795693897973796) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 7379535382582227583000) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1026940576035799130) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 891789699013197836) (lf 1859747) (lf 1859747)) (node (lf 3211601) (lf 108864000032838) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 936856481612562500) (lf 548883)) (node (lf 1368103) (lf 1008922874964869144) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9150621008329054142554) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 747678904554356756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 819749699509993516) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 16443179112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 855766399552307222) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 7379535399074901999670) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 828753600028393480) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310388959) (lf 891809487940616224) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 837756402512576650) (lf 1117015860944044043) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12617973936) (lf 9372062984415078187066) (lf 12617973936) (lf 12617973936)) (node (lf 12913153249393756454942) (lf 6125012663782550487052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 111057654448202) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 819749693805723692) (lf 7046832167) (lf 7046832167)) (node (lf 114912455614661) (lf 134702523547656) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 7453232284685629177876) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 1116987274916986924) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1026920777309929524) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 6272523563778688778248) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 84668301180954) (lf 1728691) (lf 1728691))) (node (node (lf 116558232961156) (lf 116561655423048) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 8486421108292781178934) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108007568218308758) (lf 936849886690279432) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178761) (lf 111056580591648) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1144040758250029158) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 9371927884122838220872) (lf 55530236715075) (lf 55530236715075)) (node (lf 17114587343) (lf 882782497342226444) (lf 17114587343) (lf 17114587343)) (node (lf 3522875) (lf 7453277332776530870314) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 8412535047308448284716) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1103478675661520916) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 909808495569223700) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 123154631229492) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 1026930672914726964) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 666607517547266056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 747682207518474266) (lf 2040055) (lf 2040055))) (node (node (lf 6715326495144419672198) (lf 1008918475777507404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548461) (lf 9371972910223507357750) (lf 1548461) (lf 1548461)) (node (lf 122610379350171) (lf 8191264170624869285896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 7453250307880231714852) (lf 3227927) (lf 3227927))) (node (node (lf 6509830175) (lf 900803493190074392) (lf 6509830175) (lf 6509830175)) (node (lf 117111478853765) (lf 9150566957436944203852) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101313232) (lf 747674510937079820) (lf 15101313232) (lf 15101313232)) (node (lf 3293511) (lf 909823888732012592) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 819738704393715736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 9150485875051465343020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344237589254090412032012) (lf 1103486373316771876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 909809593067241494) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 116560446799883) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 139652204838964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 7305604282303086018568) (lf 14027399313) (lf 14027399313)) (node (lf 1040507) (lf 882790196339834906) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 126458065109003) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 9371864826031473524794) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 7010429357724455305228) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 909817291662245924) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 8264979098121896673304) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 1035951073825439840) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280644) (lf 675621310113693716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 111063023288394) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 909835982286176326) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1144030863786229784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 9150612004428334268512) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941383) (lf 882786895388737556) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217674757) (lf 918828891312324652) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449485359) (lf 9371954890327439704108) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103496271203270726) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 909809595080851478) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 981886979388424203) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8412553067204515938358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005383) (lf 747672311913824264) (lf 14967005383) (lf 14967005383)) (node (lf 140204243140798) (lf 108863999754272) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8043618172539877081226) (lf 1035953267681312868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 8412634141893413404744) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 7010456379322219577356) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 882796793409601574) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 130849266532440) (lf 4630585349)) (node (lf 7046733833) (lf 116559775694892) (lf 7046733833) (lf 7046733833)) (node (lf 114362699792580) (lf 134699301928968) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121032805) (lf 7453277320681902964756) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 102258474123275) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 900822184887795764) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 630578721601978376) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 6493992588950267789338) (lf 958517) (lf 958517))) (node (node (lf 10256524826167014998022) (lf 1008916274136809483) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399583387) (lf 1026937275487649846) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426767385) (lf 7453340364479616499720) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 114356189265952) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1144050653250650123) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 76971719786508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 7453340383171314171946) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 134700107366420) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 999880487445659668) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 126452897726516) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 116561923375156) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 675614713043927048) (lf 14027448525) (lf 14027448525)) (node (lf 17114783927) (lf 765696604954247194) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346069) (lf 1035940071326973963) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672815) (lf 7527172404258653405242) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 936823496263729160) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 7453277329477995986980) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164884619280) (lf 1008889885857579032) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311429) (lf 9371954907919625748556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 882806691430170636) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 104465953390654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 684626317392527492) (lf 116558434197528) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 8412634126500250615852) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1103503965503078436) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 7453223278585886048278) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 1008906381418037302) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 1117012562409111604) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 765686706262507528) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 84669375381530) (lf 893021) (lf 893021))) (node (node (lf 828746454143238280) (lf 139652204912766) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866551) (lf 1117009268303659066) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 7674512144379207122956) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))) (node (node (lf 6778363941) (lf 9371783742546483036184) (lf 6778363941) (lf 6778363941)) (node (lf 13893181639) (lf 1117018066141511780) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076773038304034852) (lf 675621314945531924) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342681) (lf 891817186803892286) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 104460584681534) (lf 155653)) (node (lf 125905692565637) (lf 8486403077401597247512) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 8412724223781565628506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134155788124324) (lf 7010456383720266088468) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1138699) (lf 1035911486239457304) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1008922876307046444) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 134701315194918) (lf 121510062301381) (lf 121510062301381)) (node (lf 1949872) (lf 765694407004733462) (lf 1949872) (lf 1949872))) (node (node (lf 1543675923) (lf 1035927976698888203) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 1144037459110920244) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 74773770272776) (lf 1728707) (lf 1728707)) (node (lf 16376365244) (lf 1071946878649925664) (lf 16376365244) (lf 16376365244))) (node (node (lf 6107389979) (lf 1117012562409111563) (lf 6107389979) (lf 6107389979)) (node (lf 12819341489) (lf 8412724206189379584058) (lf 12819341489) (lf 12819341489)) (node (lf 1008927827197329612) (lf 5682272791614206427148) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326251) (lf 792724800862027814) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3424613) (lf 999907975236354118) (lf 1597575)) (node (lf 1035927981061849222) (lf 9371954879332323426328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 9371981942711529554020) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 81370840039444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 1026915282100977708) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 9371981911925203976236) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 134705073340504) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 765696601867157530) (lf 2007251) (lf 2007251))) (node (node (lf 3556941829) (lf 1026922978950807610) (lf 3556941829) (lf 3556941829)) (node (lf 12416639129) (lf 8486403093894271664182) (lf 12416639129) (lf 12416639129)) (node (lf 16577716375) (lf 7453277314084833198088) (lf 16577716375) (lf 16577716375)) (node (lf 3252619) (lf 909831583300042784) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626674442252) (lf 1117018061242564708) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 13624729795) (lf 1008922878186094664) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 693631314334793740) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424567) (lf 7674755353052736733222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1116987273641361452) (lf 1400875) (lf 1400875)) (node (lf 114362699776136) (lf 738667312957390860) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040681643) (lf 101165002719252) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 112159514787892) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 1026922976333217844) (lf 1450159) (lf 1450159)) (node (lf 53331750412361) (lf 6124985639985762959368) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 738675007189975066) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 1117002667811340360) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221098) (lf 9150566945342316298294) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 7379472332187444281368) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 9372062992111659581512) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 7010501415318493364236) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195205) (lf 909828291610361904) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 134701180551200) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 7010456384819777716246) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473613) (lf 139646432870411) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 1117004865827602484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027432137) (lf 675614716802023432) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543863466164312) (lf 855785094605422618) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233365) (lf 119860995645530) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325111) (lf 9150485882748046737466) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 5682263784414951669772) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 7674701308757696561188) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 7379517368183718068248) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 9371981929517390020684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 7453340366678639755276) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 107764488273988) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 891820485338775620) (lf 286731)) (node (lf 125355399856260) (lf 8265060162915189489688) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 8486529214475047567450) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 1144030865128407084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769924) (lf 1103503966308384816) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 958547) (lf 936849887629803542) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1116992772475125814) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1117019159478976564) (lf 105015642841239) (lf 105015642841239)) (node (lf 117112149942421) (lf 7010501413119470108680) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 891803990382395424) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752224440) (lf 9150611983537613340730) (lf 12752224440) (lf 12752224440)) (node (lf 69825498701903) (lf 675616916899020812) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 936859779073704010) (lf 1335443)) (node (lf 2617548809) (lf 9150620972045170425880) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874249) (lf 1103463281693196296) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 8781388850795878055956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401546) (lf 1035922479140667403) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 116560446799924) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 5534653800828964536328) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 891797393312579610) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 1116994971498381370) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 8043699250522946633782) (lf 1531963) (lf 1531963)) (node (lf 135254830104726) (lf 882806691161735176) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 936857579513495584) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873855746060) (lf 1117019160485757030) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15235375299) (lf 1144030867007455304) (lf 15235375299) (lf 15235375299)) (node (lf 14967070879) (lf 765688905285763084) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 8781559997477323096102) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 7527091331768779194412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 134699570495500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973564586) (lf 891794097059708948) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433739) (lf 119852807651339) (lf 1433739) (lf 1433739)) (node (lf 1450129) (lf 116561654906932) (lf 1450129) (lf 1450129)) (node (lf 101553310987325458780586000) (lf 7305577260705321746440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 828753601236353050) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 1144024265844047944) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 9150593966940080570422) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 8781541966586139164680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 747687705076613156) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 9150359763266782461976) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1144030867275890764) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 828753600296828940) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 7453376415266868084784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1677860873) (lf 14228217863) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964941) (lf 8265042159511796252716) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 16442523680) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 693636812966674454) (lf 1958063) (lf 1958063))) (node (node (lf 5435957257) (lf 900819990360948790) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 125358553464884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14027432081) (lf 6125012661583527231496) (lf 14027432081) (lf 14027432081)) (node (lf 16712122612) (lf 999900282681540634) (lf 16712122612) (lf 16712122612))) (node (node (lf 84122774184073) (lf 125358553464843) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 8265060181606887161914) (lf 12819292335) (lf 12819292335)) (node (lf 6510321755) (lf 6272559594774731063308) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 7527109335172172431384) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 1117012568583372890) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1071965575314260038) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 999906875724726340) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 1026937273474383896) (lf 3691307043) (lf 3691307043)) (node (lf 44535120453641) (lf 9371981937213971415130) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 765693303332274196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 837764092583575563) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9371927868729675431980) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989720716) (lf 1103490773510832196) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974899) (lf 891795196571336726) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 116560715898938) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 7527109351664846848054) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098995421161226388) (lf 7305658325498614562824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773386943) (lf 909823886718533664) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981871590588432522) (lf 1144037459715145824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 954875284610973768) (lf 1597507) (lf 1597507)) (node (lf 12913288357932668928030) (lf 6272586616372495335436) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375413) (lf 101166210678822) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1071967769371279434) (lf 872488965)) (node (lf 7046750217) (lf 837764092583641132) (lf 7046750217) (lf 7046750217)) (node (lf 110514274869385) (lf 1103489669972656136) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032807) (lf 747678908983590932) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 1144008872681259052) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1035927976698888244) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7305541231908302716936) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 84669374922778) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558434312324) (lf 981894679258415176) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957843482) (lf 9371864823832450269238) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769417) (lf 101164197281800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 999910174259494944) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1144040757645852683) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587295) (lf 891789696731185164) (lf 17114587295) (lf 17114587295)) (node (lf 3211583) (lf 909828291207708714) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 9150404810258172526636) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 134702523645972) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 8781559987581718446100) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 125353386082356) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 1035937872303685684) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632368042000) (lf 8191020976244990836744) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130743) (lf 6494019610548032061466) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1026932874287022156) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 121510733439179) (lf 909801898499457032) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 2214797329) (lf 918817891967991832) (lf 2214797329) (lf 2214797329)) (node (lf 125907571875973) (lf 9371927886321861476428) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101296848) (lf 7453250294686092181516) (lf 15101296848) (lf 15101296848)) (node (lf 3342663) (lf 936845486496284720) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499205) (lf 837753102903230488) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532857727317475340) (lf 9371846803936382615596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 855774097408770084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 82469277925398) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940489) (lf 116560447496246) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 1008926169741606964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206673) (lf 7453178234893030866952) (lf 15101206673) (lf 15101206673)) (node (lf 1007707) (lf 891797395594592282) (lf 1007707) (lf 1007707))) (node (node (lf 828746454143238280) (lf 136353670029432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 981901279482298426) (lf 17114325151) (lf 17114325151)) (node (lf 794717) (lf 7231790286609372577804) (lf 794717) (lf 794717)) (node (lf 3326241) (lf 8191291207615796346916) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 8412553050711841521688) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 1117015867118256224) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280612) (lf 828744804740546580) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178841) (lf 114361558171728) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 909835983359918150) (lf 1335429)) (node (lf 127005875298467) (lf 8412697165899917639704) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 9371972933313251541088) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 891794094777696276) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5167751181) (lf 116559775629319) (lf 5167751181) (lf 5167751181)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 134703462678598) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 936831192845123606) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 981886982677020730) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005335) (lf 7453250292487068925960) (lf 14967005335) (lf 14967005335)) (node (lf 140203706269886) (lf 111063023042592) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214813717) (lf 1035953265466703883) (lf 2214813717) (lf 2214813717)) (node (lf 13356277955) (lf 8486421118188385828936) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195679) (lf 7231817308207136849932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 7453376409769309945894) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 7046832137) (lf 981879282806980652) (lf 7046832137) (lf 7046832137)) (node (lf 936859236700815496) (lf 134699302060040) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047258185) (lf 792714905257377812) (lf 7047258185) (lf 7047258185))) (node (node (lf 647215) (lf 102263909990452) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 918836583665713204) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 5534689829625983565832) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 828752501724708890) (lf 2040053) (lf 2040053))) (node (node (lf 10256632912558071889926) (lf 1026930675263766600) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276715) (lf 1117009268035223606) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549291054346862616) (lf 7305793433487435923464) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3178765) (lf 6980042784) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1144050654123114616) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 9150611991234194735176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018337) (lf 76972793528332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326271) (lf 891806191687614506) (lf 3326271) (lf 3326271)))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 954865387127128108) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1103472078725873686) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291535) (lf 81370840498196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 126450682724363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 981896874993221684) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 828744803935240200) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 765696606027989018) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 1117004866834595916) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672799) (lf 954873084648161338) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 999873890375893000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 792723701350400036) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1026904284635496472) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8486529206778466173004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 909828289194442764) (lf 1876195) (lf 1876195)) (node (lf 3244363) (lf 104465953521726) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7379382255801213173892) (lf 116558434230296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 8486421102795223040044) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 134701181108260) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8191093041535610290198) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 1144034160575987764) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 101164196823048) (lf 14698586323) (lf 14698586323)) (node (lf 1711434936395595868) (lf 765702099425329184) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165338640520) (lf 139652204945534) (lf 101165338640520) (lf 101165338640520)) (node (lf 140200551833775) (lf 1144030866067931194) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 666609716570521612) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 7453250308979743342630) (lf 3457321) (lf 3457321))) (node (node (lf 3557072901) (lf 7527172385566955733016) (lf 3557072901) (lf 3557072901)) (node (lf 127007486189767) (lf 1144039663905783908) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909316706469) (lf 6051225691885624573972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 7674755366246876266558) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 7674737355146901635140) (lf 286725)) (node (lf 94569074278532) (lf 9150485864056349065240) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 8486511200076538052698) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7231817312605183361044) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 1035911484024225803) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 1026937274816561196) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 134701315325990) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973613744) (lf 7453277321781414592534) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812111379) (lf 1035927979182309430) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1035953265466703924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 765703198936973344) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1117012563684425818) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819308721) (lf 8486511182484352008250) (lf 12819308721) (lf 12819308721)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3457381) (lf 108858631192646) (lf 1204363)) (node (lf 1035927981531652230) (lf 8486529178191163850776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 9372063007504822370404) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108012517094375590) (lf 828752501322055700) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 774698310208405636) (lf 1026915279751708683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 9372062976718496792620) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 16442523736) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 101165404782618) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235091) (lf 1035930175722176523) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577519767) (lf 792708307113869320) (lf 16577519767) (lf 16577519767)) (node (lf 3293443) (lf 104460584468512) (lf 3293443) (lf 3293443))) (node (node (lf 1279072873855795220) (lf 1144039658738401380) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 14161600707) (lf 1026937276695609416) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 693631315408535564) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 909818390100131878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 1144008871808237612) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 747674512212148236) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 7453340371076686266388) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 14228185140) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1116994970222805044) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 6493920521460625080328) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 738675008263716890) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 1117002668079775816) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844221082) (lf 9371927874227233570870) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 7674737322161552801800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7010510435711887654948) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 7527046284777389129752) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1008922878454530124) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600452128) (lf 7453223273088327909388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227973) (lf 101166881767472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 9371783753541599313964) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 134701985955872) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 7305604289999667413014) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 837769590141796363) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 1144026463994478644) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 675614717875765256) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 891813891624452122) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945329673) (lf 123159530496096) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 666609712812425228) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 8191210142822503530532) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 954863186761662488) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9372062994310682837068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 855760901994168332) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 936857586492899398) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3293535) (lf 909834883848290372) (lf 548875)) (node (lf 1026915284114751620) (lf 8412634115505134338072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9150612001129799385178) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 693635712381304852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 94567328546860) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 8265123224305089069100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936861435992506508) (lf 134703463465030) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 101165136936982) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 900822189384204346) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1144040757645852724) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 738665112659066888) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 909818389160312864) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073901723) (lf 1035951066443415563) (lf 120409073901723) (lf 120409073901723)) (node (lf 12752224432) (lf 9371972912422530613306) (lf 12752224432) (lf 12752224432)) (node (lf 69825498701855) (lf 693631310576697356) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3539303) (lf 936859780147445834) (lf 1597587)) (node (lf 7046750245) (lf 9371981900930087698456) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 1103472077786349576) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 6494001592850987663380) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891447050372) (lf 1035922481624170540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468655) (lf 981884780365135924) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 5682227753418909384712) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 909811792090497050) (lf 1859795) (lf 1859795))) (node (node (lf 116558434312338) (lf 1144016568389681163) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576050203) (lf 8265060179407863906358) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254024700054) (lf 891813890416492552) (lf 135254024700054) (lf 135254024700054)) (node (lf 3547567) (lf 108858631045152) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1117019159478976523) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 8412697192288196706376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 101164465258508) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473723) (lf 91266445148198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702001000833034) (lf 954863188103839788) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175202411205714526218) (lf 1103472078591655956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15168258218) (lf 7674755343157132083220) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695883) (lf 119856096297012) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 7453151213295266594824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 7305658335394219212826) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 116561923891276) (lf 12282159251) (lf 12282159251)) (node (lf 1548475) (lf 8486529194683838267446) (lf 1548475) (lf 1548475)) (node (lf 104576584816600607743361050) (lf 7674755336560062316552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 828755800930730020) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 9371720692151699734552) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 8265123241897275113548) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101313244) (lf 7305658327697637818380) (lf 15101313244) (lf 15101313244)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 136348770959367) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 8412616112101741101100) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1103473179177041956) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 101165136347158) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 918834388602028086) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 126458065109044) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101206729) (lf 828747002958528520) (lf 15101206729) (lf 15101206729)) (node (lf 136905708437688) (lf 101165405372442) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715094462613) (lf 125358553784420) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 8412634134196832010298) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 6493920523659648335884) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 8191246171619522560036) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 954865385784950808) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1144034166347645018) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930430971941) (lf 76972793987084) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260753) (lf 936859785516154954) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 107759119564868) (lf 1106053)) (node (lf 3691372583) (lf 1035944472729141272) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 9372063002007264231514) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 101165002129428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 837764098019508268) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 134703328460868) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 7674755344256643710998) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 116560715268107) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 954865387798216758) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 7453232278088559411208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204243271902) (lf 96764002959392) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 981886983952621706) (lf 1144037459110920203) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4765294659) (lf 8043699260418551283784) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382577569822) (lf 6493947545257412608012) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 114356189331536) (lf 1409359877)) (node (lf 3288637449) (lf 900814488306352172) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614601) (lf 1103490769484300296) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 7453250299084138692628) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 100059182432267) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 1116992771199516724) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7453115184498247565320) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 6125057707475405668378) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 1008916274136809479) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 981901279213862966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287234073) (lf 101164197412872) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 111057654333472) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1144040758518464614) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715013) (lf 9150593976835685220424) (lf 55530236715013) (lf 55530236715013)) (node (lf 9371954918371161129118) (lf 909804095509102604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 101166478983210) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 9371765739143089799212) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1103490770289606676) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 936830092259754004) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 125351036878859) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1117002666804314164) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 666607518621007880) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783975) (lf 828755800259641370) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768341) (lf 1026932874555457612) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 9371981917422762115126) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 8781559980984648679432) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 7010555471708161441828) (lf 3293463) (lf 3293463))) (node (node (lf 6509830169) (lf 116558433517592) (lf 6509830169) (lf 6509830169)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7453277316283856453644) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 96764003287088) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110511187370117) (lf 900803497418096664) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532859376786243596) (lf 954875282731925548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114897932) (lf 1103496268921569316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 82470351667222) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 981884783653765174) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1026940568519524404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 693629115311538184) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 909811793030365210) (lf 1007675) (lf 1007675))) (node (node (lf 84122707067016) (lf 136353669906443) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911309487) (lf 1008922877246570554) (lf 105015911309487) (lf 105015911309487)) (node (lf 761933) (lf 7305577262904345001996) (lf 761933) (lf 761933)) (node (lf 3227943) (lf 936838889426518052) (lf 3227943) (lf 3227943))) (node (node (lf 3557072931) (lf 8486340027006813945880) (lf 3557072931) (lf 3557072931)) (node (lf 12027736546106338197510) (lf 1144037464882528352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678058756990325784612) (lf 7453160227091591118868) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227993) (lf 12348883032) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 936857580050448454) (lf 1597573)) (node (lf 127005875364007) (lf 9150566928849641881624) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 9150621011627589025888) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 909808493555613716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 116559776407596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 134703462809670) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 82470352125974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 954873084379725878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161600663) (lf 765686709349597192) (lf 14161600663) (lf 14161600663)) (node (lf 1148553160883421374) (lf 12348751904) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214813709) (lf 1035953267949748324) (lf 2214813709) (lf 2214813709)) (node (lf 13624713411) (lf 9150503904843137646664) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 7674737338654227218470) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667527847972) (lf 1008900880973856812) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 936859236700815496) (lf 1103463281961631756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032777) (lf 909828289731313684) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 109960223064116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 116560715268148) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040845519) (lf 5682263782215928414216) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 7010501423015074758682) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856673923078) (lf 1026930675532202056) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276699) (lf 1144030865799495734) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248486395928) (lf 7674728314962298044424) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3195149) (lf 130849266532384) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 774702702281457688) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512800755716) (lf 9371972920119112007752) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332689952801) (lf 6125057699778824273932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 909820589123387434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 8043618180232095678508) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 134700241584150) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291503) (lf 693636808134836246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 136348502523956) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1008918473160097844) (lf 12282388627) (lf 12282388627)) (node (lf 14027448521) (lf 7231799291609604079624) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 7305703371390492999706) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 1117004865827602443) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732412989545260630046) (lf 8043681238323460374586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 74773770731528) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 882806693040783396) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 1035911484024455192) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 9150611993433217990732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 936849886958714892) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 981868290979348504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1103512761596231716) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718415) (lf 828753600967917590) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 1026920777309929483) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 1026943867054456884) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 891787497707929608) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 101166075904032) (lf 2007261) (lf 2007261))) (node (node (lf 101165338624136) (lf 1008926172627337306) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200551833759) (lf 8412697184591615311930) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 8191020978444014092300) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 6778429477) (lf 954873082366459928) (lf 6778429477) (lf 6778429477)) (node (lf 15503794375) (lf 1117019165653139558) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370116) (lf 6125012668180596998164) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391835) (lf 909831584239665214) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 891820484265033796) (lf 548869)) (node (lf 125355869642914) (lf 9371846792941266337816) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 9150593986731289870426) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 7305604288900155785236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 1035944474071318572) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301325) (lf 1103489672657010736) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973613744) (lf 792716004769005590) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1117018059967332404) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 101166210138144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707987) (lf 1144034161448697946) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090993) (lf 9150593969139103825978) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034767) (lf 828744804203675660) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3506533) (lf 999907975907491910) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9150611964845915668504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 9372063008604333998182) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720617126) (lf 7010501419716539875348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918813498284261508) (lf 1026915282369413164) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 900819985864507444) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 134705073422430) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 855768595756744730) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 1035930178205564986) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 9371846809433940754486) (lf 16711622809) (lf 16711622809)) (node (lf 135254830104774) (lf 792708308187611144) (lf 135254830104774) (lf 135254830104774)) (node (lf 3318163) (lf 891820483057057824) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873855795212) (lf 1144039658134208523) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15235342531) (lf 1035944475950366792) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 738667307118886924) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 8191264187117543702566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 6863008545114027376684) (lf 32438613270563) (lf 32438613270563)) (node (lf 50033081294923) (lf 1103490769752735756) (lf 50033081294923) (lf 50033081294923)) (node (lf 15973761226) (lf 855765300040679444) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695889) (lf 14227505163) (lf 1695889) (lf 1695889)) (node (lf 1450157) (lf 1144016568389681204) (lf 1450157) (lf 1450157)) (node (lf 53331750395921) (lf 828743704423596040) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 1144024265575612488) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 8412724203990356328502) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961290) (lf 891787498916200456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 954857689203441688) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1026937276964044876) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944727638820388896) (lf 8781388846397831544844) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3342661) (lf 7305766433879904206896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 16442392608) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 7453178242589612261398) (lf 2089199) (lf 2089199))) (node (node (lf 2214731785) (lf 837769595577647158) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 119860995244084) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101206733) (lf 693629111553441800) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988264583256) (lf 909828290133966874) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233353) (lf 123159530528864) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325087) (lf 954875283671449658) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 6051198665889813790732) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 855774096133701668) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 9150404799263056248856) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1008926177526284378) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 7674737324360576057356) (lf 1859779) (lf 1859779)) (node (lf 3178833) (lf 108863999901766) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 936856480538820676) (lf 286739)) (node (lf 125355869642884) (lf 9150503878454858579992) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 9371972930014716657754) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 738671705165398036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 819749699241558060) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 8412697176895033917484) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 16443179096) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974947) (lf 7453340372176197894166) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 918836583665713163) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1144050653250650164) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 6494001586253917896712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544365527102) (lf 909820588183601184) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191664) (lf 9150620990736868098106) (lf 12752191664) (lf 12752191664)) (node (lf 69825364451407) (lf 6051225687487578062860) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 101166210547750) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3195245) (lf 999910174259609674) (lf 1597603)) (node (lf 3288653833) (lf 9372062965723380514840) (lf 3288653833) (lf 3288653833)) (node (lf 99135754527527676485877768) (lf 1103478674856214536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274597) (lf 828753600833699860) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 1116987273641295883) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1008906378532012084) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 630578716770140168) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 936833390257373210) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 918844284206678088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 8412634131997808754742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135254830006422) (lf 909828288926007304) (lf 135254830006422) (lf 135254830006422)) (node (lf 3383707) (lf 936859778536783904) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1117019160754192486) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 140202699612319) (lf 855760899175350284) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506491) (lf 7305703380186586021930) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 8043600165833586163756) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 1103473178103300116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857051963562) (lf 8191264177221939052564) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 123154362794036) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 7674512142180183867400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 7453232287984164061210) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 981896878281670732) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 909801897425715208) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 7010528450110397169700) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552459926) (lf 837753097467363352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 8412697194487219961932) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095056) (lf 7453232280287582666764) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 891809490222497840) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151881) (lf 83572212269080) (lf 4899151881) (lf 4899151881)) (node (lf 59926403915789) (lf 8486403088396713525292) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 134702523777060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 891795194289324054) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 918834388870463542) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 136353669906484) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 7010456377123196321800) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712106168) (lf 7453340374375221149722) (lf 16712106168) (lf 16712106168))) (node (node (lf 101715094462601) (lf 126458065379430) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325175) (lf 9150503897146556252218) (lf 17114325175) (lf 17114325175)) (node (lf 761947) (lf 828743704692031500) (lf 761947) (lf 761947)) (node (lf 3244321) (lf 891802893152731172) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 8043618169236979400728) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1026943874570682464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 5682272796012252938260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293521) (lf 111063023157322) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 999906876395864132) (lf 1138821)) (node (lf 6912663591) (lf 1117009266021957656) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964745) (lf 8486529217773582450784) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 855765297221861396) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217707533) (lf 900814492534374444) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 134703328591940) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 909809594007109654) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 116560715931706) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 747672310840082440) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204243271870) (lf 104465953177632) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 981886983751221386) (lf 1144037459983581280) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 8265060189303468556360) (lf 5033730115) (lf 5033730115)) (node (lf 15101321435) (lf 828747003226963980) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 7453340380972290916390) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 1071971067906293840) (lf 2483101701)) (node (lf 7046832165) (lf 918828887084269612) (lf 7046832165) (lf 7046832165)) (node (lf 114912455598217) (lf 1103492968507588616) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 765693307493105684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 100064886702132) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 1144014369366392884) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 630578720528236552) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 6272631660065350516762) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 1008916276754251848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559979) (lf 1008922876978135094) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769369) (lf 1071957875511640072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 1071967769371164704) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1144050653854679160) (lf 2080595991) (lf 2080595991)) (node (lf 11953832472922519257092) (lf 9371954905720602493000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 936825693675978764) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 101166479114282) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 7379535393577343860780) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 134700107235348) (lf 13758980291) (lf 13758980291)) (node (lf 1639370194458083372) (lf 936830093333495828) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1695903) (lf 125353654517812) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1144024264971190324) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 5682272789415183171592) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089207) (lf 7453250302382673575962) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 1035940073541779532) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705583) (lf 9372062982216054931510) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066955) (lf 936823495189987336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7305703376888051138596) (lf 3326231) (lf 3326231))) (node (node (lf 6509830161) (lf 981868287690702872) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 855785093665898508) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 909831590682116158) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110511187435657) (lf 900803497686532120) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 134701180977188) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 6272631657866327261206) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 1008906381149601846) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 1035947767908483124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 693629116385280008) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 909811794104107034) (lf 1007725) (lf 1007725))) (node (node (lf 101165338640532) (lf 136353670062200) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015911309471) (lf 1026937275756085306) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 90166933520420) (lf 3260711) (lf 3260711))) (node (node (lf 3557138469) (lf 9150422813661565763608) (lf 3557138469) (lf 3557138469)) (node (lf 13490512067) (lf 1035953272848695396) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076771388835266596) (lf 675621313871790100) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277145) (lf 130854232637544) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 8191291226307494019142) (lf 1204359)) (node (lf 819750800901554310) (lf 9371927857734559154200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 9371981940512506298464) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 936830091722489876) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112709673787525) (lf 981879286095626284) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 9371972904725949218860) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 134704133767248) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 738675003700281370) (lf 2023669) (lf 2023669))) (node (node (lf 3556941843) (lf 1008908580441292858) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716423) (lf 828759097586614280) (lf 16577716423) (lf 16577716423)) (node (lf 3195139) (lf 12348882976) (lf 3195139) (lf 3195139))) (node (node (lf 1812111373) (lf 1117018060974129252) (lf 1812111373) (lf 1812111373)) (node (lf 14161584323) (lf 9371864833728054919240) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 7453178237092054122508) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 891803991590617126) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1333122666856742920) (lf 1026915279751774252) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 110514207752328) (lf 1103466580496564236) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040878283) (lf 936849887495585812) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 109960491499572) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 981886979388424244) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 666607513789169672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007253) (lf 7305649328194964455450) (lf 2007253) (lf 2007253))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 8265123229802647207990) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987383320) (lf 882780299661443080) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244301) (lf 6272640672762163413028) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 6715389545532692463640) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 9150620998433449492552) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 6272631652368769122316) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 936842187961401386) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 8264979109117012951084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 134700509429786) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493358686254) (lf 6051225692985136201750) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1140957193) (lf 136347495333899) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1026932871938015284) (lf 12550824099) (lf 12550824099)) (node (lf 15101206735) (lf 7453160220494521352200) (lf 15101206735) (lf 15101206735)) (node (lf 2023607) (lf 7453277323980437848090) (lf 2023607) (lf 2023607))) (node (node (lf 48929945346057) (lf 1117004867103031372) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070832476190) (lf 8265042167208377647162) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 999920078253867210) (lf 1071931485487693832) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 909828290805055524) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1116976278525083672) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9371972922318135263308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 101164465717260) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 909834889216999492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 900803497552822404) (lf 1008889885857349639) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 9371864818334892130348) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 134702523793446) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 7453232285785140805654) (lf 16040730801) (lf 16040730801))) (node (node (lf 936845489248239752) (lf 1026920779927552054) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091751) (lf 1035951066443415604) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 909801896485847048) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 855774093314916384) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 9150566947541339553850) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 666609717644263436) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7305703377987562766374) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 8265042148516679974936) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 1144040763417411686) (lf 15503777987) (lf 15503777987)) (node (lf 134155788370084) (lf 6272586620770541846548) (lf 134155788370084) (lf 134155788370084)) (node (lf 3440987) (lf 909831585313407038) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c03e51c3895e1a128e0c0f1093602f28dfc747017946f60b79138a377098488c51b981fa12b406d518f81fa12bc06d473b8e76027203cc16b00f11d1602c80bd00b21d1441f8751231e04da8dbc0890f2146763e487308e8302f48ce8740a36b03f48d851b38f961f6642887d8a363024415380da85930b2406d476b8e9a213c3b581d88f9b02f43a08745109e20fc39887cd00e2001c1f651af80ca0aa406d51ad89821a228d5c41f099546a62738688a34f44dc0ec51a58372021c08382f10f21468e019809ca33f125c02c8399233d468602c919f88260fba8cec84f0fce13328cdc0f50d11466602c841307e5465e27580da8e971d2c05e51958efe20fc3a881388b2b1c1c2ca51938e0e0d8209cc05902b604e28c8c1090261461e06180c9230d463e177821ea0d316f4834518d8e6a1faa394c72907e520f63a080bc8d3b215c41e869ca3170b1c1c65189865a0d728c3c485014d461602c8039084a01c28c1c5bd09a1460602c815b02791ede41987b6a20b02f488281d8a213004c05e91090e3d1f1641f87c4a2ff078c145517d821244fa3e9c7bd0fa51cee39d80bca2f7078c10251798e8602f2834c0bd09a241a43a05177855a1a028bac2c7051544560f091149437060c50d517380a245028b8c7350e7d45be0838136a1db01948764249811209228adc6b522b51ea642b87a8a2db44843b7516b90661e028b4c0510251459e13082bca2cb023407a828121f9458e154821ea2c31b948afc6fb1086215c42a515d8f321dee41c877aa293023c8a451258186033c89250ed855243b28adc6c30dc9456612590ffa1fe1dfa3fec8570ff9455e890877ea2ab19643414845908e21123a4c7490179454e27685d2a2a31ae416882e8a29f0b44173514d838a0dfa8a5c62b20a54526085819690c70b5c1aa833090c3218c43090cc8f4f1ad416883310f4e218c42086e4a28f12c406d5145897a16d28a1c0f3223145060f08204a2671ae4899513f80c607241808150a2670b44899513d849644ee05e91090ef944e607980788eeb20fc3ba51378ede1cd641f8734a26b016c09c479180b61e42899c2e7217a0cc2898c8630f4d44be06b837ea1c31ae417390cb0dc91cf6428873c8e1b4384386483b8d6a4384866472f8e5e2184860481f8d3a20ec40f512d90a21df239dc741109e1cea88cc08d22311ca63e980bd0e521d2a895c745017944a641f87cca24f0e641fa5125808a01e2891c0930956036a88fd11f0179447688e80bca24320fc3a8511f8ea220fc3a2511d8e8e421c09b4791817a1d14391c7230ea204fa393c7270f2143ce04690f2a237213c3a6511980860292881c05b2205445e0a98078a1eb02f487a8730a22b0ad403282ff043d444e419875aa22310c41f0510f836e04da886c2b50639442e03080788f93213c3e4510990a21d0a883c0bd220b43d43b55103820e440605e874521ff1c8c3a88138a1fb013405250fb82e201e23a9c75310661dda87cc74d109e1cc287bc4350a4d20ee431883a8ef31c9c3bc420f808601e2103c2070036083a0cac08f032906660478111033143d64278740a1e7012c05250f1818603141bf50ef80ca0ad4876c1e1043d01fe030807ea1d7019415a81e1044143a6361870b21cf411c37150e5803a438e0178204a0bf012482f50e190c21cbc429c8530df5437e0478198a0931b0c82450dd8cda1c5a86dc6df0646052416d831aa1b31afc1e487a58b02143a396c72d0f49435e11682f2a17b42f43d350d58d7e1bb20f5c1eb03da1aca85cc5732171434e0a4831ca1a31b1431886e2a19f060c0d250cd8d864302865c8430f2b215c3ca50c98dbe1baa863d07d006143160f1804d0411430e365870c8f3f218c3cf50c18de21c3285fc861217b218c3c9507f85d21e5e37d907f0f2d1b9e35a86e6a17715ec38150b983aa170a85bc4eb0d0942d602882088ff7218c3fd46eb8d761baa395c72b0f460bd2859c7632163211c3cb50af871a42b616582c301b542ae158825ea15316041ea848aa14f15ec22c848aa14b1704851c845108e20522fec6bd0bf9428600c802d07bd427e0f281e3069142760f1827b04bd426e1b48344a133148428c811aa12f018407c8078a12b0d441a68a58a0cf0e8c8335093a126355c2088d46a12742346ac84151a8942461a78348a11f0d44381508d884e103c6a4508b80ce1b6c20150898f9e421e4198752a10b03340698030a1071adc2fc90818df6208c83fc84710b141f60f281e70d6514a636d852900ce12cc201507b8da21baa83cc6810d120ab483bc4bd01b541d62bf848ea0e71a9c356852aa0e3125c267506f8b121712402c84f100941b62bf84928ddf1aec377506b80c203e403e5069909e1f9a833c0930966117a297c52f0d5214a2832c5c90e05418e29585290db6418282bc093073a415a830c4ad00ce10c41cd8402a0bf018407d843700f9417625785b4a0b7018425684350805416603080fb086e01ea82bc4770956117a82ac1e904bd414e35a86e50be64146421882190ae2082827c271209b1bec3c4883910b5412e2bf870289df15ac2a444db89b613bc06d50498dca1c2c823c841208b218c43050438232064a820c6ad0d52189431082b7043d40fe35a863d0a661ba281ec6b50d8e1b9a27fc4fd09fe00c281dc1e9055e089a371c6b50dc5) (ReplayFast.packedGroup 6 0x1ae417442ed8d720bb2173c6b905cd093e044824e889f022c22746e58d6a1b92384c6f10e110cbe37a832e8a9b1bcc2a645498de61522277c6f309dd0cd637a833486671bd419943318dea0cc2374c6b50dd11c2e378870a8e1f1bc4387424d811209322fcc6b70bf117c635b85f08be71adc2f9482b8d7641ea03cc06300f11e8e42387a29047211c411481b90ae21523f0c8570fc11e1642b87848ec3215c3b04721907e1c823fac83f0fe91f5e427883c8f7f213c3eb47b18f7e1ec23cec7bf0f391e2e3df878a8ed31efc3b4481990362062400c81b10011f9640d87e48ecf206c3b34825907220aa3f1c8390fc51f5641c87d4902320e441247bd8f7a20da407c7bd10211fe63de87f88fe31ef43f847c78f7a1f1a32bc80f0cad20ce4078834901720cc40547f790661fda3b8c8330ee11c9642887248e3f214438f47c390a21f0a37dc85f0df5216642e86fa90ab215437d483190b61bea417c8590df5195e41886568e4b20bc32b40138e4a004a390c72100251c7e38f8012a2b30cb40dc829d06b9443e083805b221d453e0798043221544e60329162a1ab1ae48a750ab8da2435284ec09121554156048909c88bf024c22f40ad811a02b2054c08d015117fe35e85fe843f019410f422780ca089a111c065044508860328220844b0194112425f8122097a821c09120a9144635f85108807019c201415180c6054203dc06100f502060308080814f023405340a5811a0292055c08d0155180e35e86028c031af430045178d7e145a289c6bf0a25143e35f850e8a2b1afc28a407d80c201f2376c6bb0dd940ee04790428327023c0c94191811e06420cbc08f032d1bae0b6917c8d9f1b3c3754fab808e41aa3bec06520751d4615c91468e47018424a80db05723eac24e84a70ea102f639180bd1f2e3bbc79191591f9247843be816f1fad1df60218063227102f68de80bd0efa37566ea8ede8efb47043be8ecea3833a04117918799fe1d0e0ce8cb4817b1c8c05e8edf1f863c4c0cd8e3902da066c3a18e38817b46f405e8fbda3ca3dea7d2c5e700611e960b38fbc8f131e643b6c8390f1102f68de8723017a1db43be91f51f4a05b48eb476d9d9e3c340cd8e3102da3e2a05ec76d017a1df61178cf28e8704248ef40bd83be0174044829700c60cb4127877d10a21d0c8fa8fa50212054411781cb0186042402581b9052e023461b8cff1aa203b48e080bd1a9a12946a1851d0256029c8c387a4a3eb066c1178cfe9f4b08bc666476d81120a5c0318d151d9e3c3407481b9065a066c718810902a2030c0e58fa70eda21443be90fc8edb01643a1876d0f6602f41af858b03b2059c7d251f386a20a1a8f5c7030d4219328dec723237a3b7c8f58dd59baa067478951eb9f463f0a8dec72323d646f26e9c19d1ba547ae8f191eb23e308c477b51eba3d647be6ed91ed833a3c6a8f5d1e900c605bc0a8912523cd47a608491e7a3ce06740cd8d76a3cf36d40cf8e1ca3c7478c7d18ee6a3c703cc0318fa300f2477678d819b1c7946f67678f0d1f72445e0ce8dce9f733e2c7d1c04300c646f2391c7231f463e5c7e48eef1f723a3c791911722b306746f151179dde041c0db80872376010c0798061222e45628ddc0f3237545660ef829500ba45627d1cfa31dbe3e047d88e8523b3021c0dc832d020e017415081df05e247a27d1c74d1f363e8c8caced722cf374c0ce8f0e9f473e8c73391199b1206747384fa383be022414b8fa31b3e038c132824b0efa21443c782bc9f470bc40de81df0112017414b832d23d53e6e7678e819b9e0674786478d894a1d467d184351f351d3603080f3008646243a88ed71d02445c079829722de1d34427878d1e1e03b48b391188ea346543a88e66a1f7010c0798061222d1d4617881bd03be010c07982971d5a43ec41f87511dcd43ee04480f30efe46ec125475180ba01843a891d121f638228cac1df01120a5c196824f0efe20fc3a8804301e6018488b804301e601848b78e891ce2066c87d8df4a2df06e402e82f122dd46268c48ecea1ff016c87f5189808603cc03091171cfe041c02d81b91ef60cb4079829721fe43f2391c72323c542a6017802d041a42a4098475b810e1d6a391c72323b23e047bd8d151d9e39fc19681b9020e3c340cd8e31232a012c0448297049e09340ed81dd04c208147a450fd81120234127824d03ba098487e8f488f6b47740dc8059052e45bc3a8883f0f6a46228eec15f1f4947668ec91dca3bf012c09451dda3ce4772391d1e30e4647647c08f7b1a2a3b3c6e7829701120cb40748265049a1df4428878f052e0af2391d1df23c6021c0dc91e71f023dec68a8e7f1b9e0a5c1968059020e0994391824ca3cf06e4043805d0542479c7d88e85065a077c8f5c10723d3093c391c7230efd479e150805d0372021c8f2832d03be093c3bf883f0ea208bc66f8107027d47961178d1aa3c73e5c7e491e1845e34e28efcecf23bb33cc1178ede8eb706243ad824ea3b716d48b5c5010ac91c6e333871a8eb745ac3ad51d985e23a141178cde8f73203c3dc51d79f8608bc69747dd8f7a1f728eac047212d01e60228078a3a712c424751d18206055409b51cf811e071c8c751cd821600c28e5c4350a5947260f0820aa38f0ff42964747817a1d1c419880b0b2144ee89d824ea0b3012482c51c580c2)) (q (ReplayFast.packedGroup 6 0x34546c4822b04663b0414d81df065a093c3bf912122de479c88c8dc523de3e5e028908c9b8b37140ce8f009ee3072c0a84ec1a2ca3dc26f1cf971bc5362668a80bd1b123b048c351c18cfa1c528dec1a11b3d46ee07c913ca30f0e147734ec19d8203e407a91869d833b04854c3851a5d3b068548ec0a27f05bc89f8019221542a685491eca343176c2fe50a9812a4682760d0a91d8201e48f351a58cce192a760c1c905560a6c0ef805d1d323c6c0d78ec0a15342a46ed91a1a3ce44f602291a4a1530e1489e829b03be3b3c130824b0efe44848548e88a27b06bc0db8e709d830184044808d2286036c13084952279362605e8d8901f203d48c38cf29b13345405e8d891dde33cc75690ff1b3e3b0473381a100f23822760d0ff1b3e3ab476081a11c113b0617890ff1b3e3ab40d991a11d8247540b88ee6a3430a6c0ef826704961dfc890813ca1ff3ab414d81df22860984125877f224243fc7338e991dcd43fe02e82f110ae382474a8ee69b1334547d48d889ff705bc8ea4fa9812a0a6c0ef819d23ce33fc791832d049e1dfc890916f00f239c27cdd0ff2376092a74cc06102de083a6c4c0bd1a2a0a6c0ef808900ba3e6c7a48d891a7232d4196808d049e1dfc896912122f245bc24a8cdf00c6036c0e58d51093612a46a68e798cfe35526c4c29b03be39e46c48de29cf33d2414d81df011201748a18261049644b48bc8e791e46066c7228fd71d2b01847d44e7980c2023424a80db03be0a6c8a1826104961dfc8908043014e39e4271807c9cf345bc73c81cb1d2a01e424d8e4f03363cca73cd1651cf208b474c4fa982e2083a7cdc0bd055a192a7a4c1b9035e3c8a74acffb1e5e45bc0cd8e9500f239326c4d1e7065a01e41278d890efe3c36890916e9d9f450c0528cff00964682740c29f2255348e06c84f49a2b3e6c05e8d231a2a45947a482391f51348e7678e81017a3b3c7868d231f1546e61b380daa32b0aac0e6918ea0ef073479a50338bc219327f7c4f921b13f0e2df84ca9f7b0e541f64e318cd2036a691c061041e05c40cd8e30817b348c05e8fc29f0301541ef47518392018c3a84f7b8c0a100a79ac2b920ed38e62ed864c9bd7059c7f74dd5a06612a481740bd817a4654691cd231baa348c05e8e391bd647c276fc2d1065d37ae118819d1bd538e67568f351e1d02f676780bd1ef5348e71c8edf1f023ef46914fd1895a13d27dec2331fa13b7e71c8edf1f79460e0cd8f0e9dbf38e48c18edea2db03dc24380a69ca344c44294e399c72010c0798e511dae3c3c885817123713c4e8b691349ca3010c07982931dbe077c7288ead2216054c0b8816f1c1246ec7338103049606c487f4e519dbe3cd4118914f02e2066c7284edf817a3b3a71ccedf229e05c4789819b1c7146e60cd8e34a3570b8409451a582e2442a8d1c52119bd46860cd8ccc9e6b02f41188f34a32b08c47f85189804208128c1c22f0462354a8bec5810e05458e83e820ca26712ec1cd8402a24f011c8855019a062182c80c51178dae1c5287ec1c921d304240a850c3836e42a608391349f93175c8294fa789da1a227acc4e30d1139fe10281e70c991e363f384ca83bb42042fb40bd817a3c340ee8f588e470e6c1f141dda22e3c3404680f3229e3e2c0a980ed035e0a4c044816f1cfe016c08381dd1e924714391910083bb0a4c13181dd21fe092a391c723039a3e9c24d878c9eb33d6468a4fb187420e7c3594f5984763ea23d9c6d70b3e1c5218fc2f3049b1e7c3c940bd817a093418f8edf1f623f240ef829d065a0bbc3d9478f808a442a18fc31f0f1e4652742c859103217023c7c24d052a0c7c0ef8e85225a1e3c7ac8ead1b3e038413282bc9eb3093405e82ef03be0a5418f8e850f021edc7ac91591f2f06747914f59a2b2378a742c24b1d0a09946cf47778eee421c09f4e85849e092c19682651bc50c7e12680bd05de0c7c7cb8fc91dbe3ec4691829d065a077c127877f224208ac7e18f59009a3c4c0cd8e3920f63a14846c10902da04a283dc15b221d3e5e18f824d1f2e47927ffc6df06413e5e126831f017a47840ef829505de08bc6798dcf865a1ece8ac824f225a1eca3dac6df06311d36890813e863f0c7c7898edf033638e48a781711f850c7e8f1824d0e9a08c47ff4317862e1aac18f424d817a0bbc7678f971ef63e04196829d0f6a373c132824d0f021edc8ac4fb9820e04fa3dacecf1f2e06e47bd829d065a3e0405e82ef011a3ee468a87b51cfe018c786835d03361ecc718912d00960424127824d03b6077413080311e9243f405680f720f53ee67cb8f811f7246223a2c0650e8941ee00e90a88e77021439d470d8de21c323d3c6c70f4d14a6294852aa09303ac8d548638936460a2cac4a90b29217e15091a490bb1284893483b8de220ea42dc6f12091215e0d891d0841f03e4107485580ce46e209cc1b10271214624c91a0909f02148d148478dea44ca41fc6f510c520f6028820490731bc487448378de2430a41ac429211901c602c80708a971bcc2a545478de6151a2fac6b70be917de35b85f6813b021404e424b8112092a0c4c08703110fc602f83f087df017c1f7444d811611321f6c05f07d90fd602f83f487e7017c1f9421980ba086209fc05b027d04ee02d813a827b016c09e413780b604da225c08b08950bae35c82ea85d3) (q (ReplayFast.packedGroup 6 0x240e2cf890285930b0416449038cce445a442c34f0e051e9e33a80da8d1715f44b843378d161be419b8df50f5e02143b38087034e075444287ab0f4642c4722899b0e021bdc727835306d20dbc49289031c6a0b5c45582c707220c9c46d89ad0f4e0b9c36390d69c9f1b5c6e74df5866e1a2c6fa8701071a25c42c089590caa0b1c4554e45866e1a2c32889590b0225c219bc68b0df21b5c043808b01120cdc4928e451336194432989591156199c38a87170b0a0d4c19987af1002152c4c0908f08b21a843234e45866e249435e8e35211e22aa71ac68b0df21b5c043808b011219544ac85db0cce191c38a8e350e2d0cde36b8e4513361af438185db0cce192419b87169c8b1a2c32988ab0cce0d3c12c87030d42192271ec2590c9138d62c2835308b20ccc4c087af1002152a345c5730d15387637d868d0dcd38262ed85fe8d17021c044868b124a1bd446d86b910a60b4489883348d171a2c4c08db58dae0da42d487188d1736d434587030d7e25c2345c6f3010e022c345854d1002216435c88da9beb021c044835306660da4492468b810e0224345869b10a644c419a834d124937ae12c83429b6b1b5c6da89251bab0da46e74dd3858e1a126dac6f50dae021c0448db506660d4c6e7c6670e2d36d6043808b0f5e1ec440086fb0d1625c42a685791301355649288db1aa30b4419a4d4da2be1b9a6a1c4af09e6036a69cc2b1067e4532697c7e30ec9346e00c82049a2b15ec2b24cff809e029a679c0510415217602d885d211204fa66fc6bd041533362f08646986f0a5c3a487b78f720d723d2c039081a0fbc3c0d19d00e11d6e02180a68e87007c0c945a78b4e14042af46eb838604440c8458f8ab240ea1b0c6070cbd0d7e36b8716841f05b40a841d3837a0bc409b41058a0215dc2cb855e817b039401e846b013901ae05e8c3700d6041468d87a51e1d041676b8f0f02a601841078dd280d730dc082806b020a30dc0a980bd03a633cc756806101c2083c6cf41d3820a30dc05e835f03a634bc08280dd1c1230da0e9d1bb03a633fa1afce351999041661b8361020a3ab40b38ef4820b0d8468a8c37017a041437580bd186e34541b0835f0b1e1d0c0b38ffd06be1d0c0b38f4903be01746e2867f1ba91d0e7a481df00ba3c8c7998dc509521d6a2c7cf49017a30dc68a836106be04143a181cb0b1d1dfe2f48fa48e870a6c0ef81530e8604240a882ef0a421e040b38ffd065a093c3bf8775203208623c0cf4903be01747918f291b8a129c3adc67f1e6d1bae375875a86bf0d7c08287810dd71bac6f58f1a8f030d7c3adce9502b60e14744435f820a3d243db875b03961e040ef805d1b8a0d7c0b3902b093640ba3adcf490b1f163c3ad8cde8c33184c30c86b299bf077c14d832d049e1dfc8908d391ce11ede0a987430212054417787810536077c6e747819e46059c7fe47438e861d6e0b3815b1d2d1d0e738815f1e61163e791815b1d1d041614d81df00ba04121afcf2f09363cca082c7431a86054c1c28f491aa2163c1968dc51a9a093c0e587810f6e0d7c082867f19bd1d0e71e81611e35163e6a181531e9235441968dc51a9a093c0e587810f6e0d7c3a18105820a05843ad858f1e651d0e3a18e4c9aa339140b08f229a9b018c1968dc5049e12543c087b722b20bbc0a88025003247a407a80db057e02926a1cd431ce205846fa4d4382ae056c70e4d39820e0bc409f4cdf9c8a394c72781b9095237123a1c49b1c9d0d8668a8c37017a36d46798cff199a34bc6798d391a860a6c0d781df00ba054c1968dc523b2093c66f877f0f021dd43db874303be0a6c084836100c6125407e808d01b6072c6a884a91cf10d8606a82ad02a2355417782190cb60d826a1cd2f1a9a350c69cc3851a71350e0d781df00ba371424d84991aa2350c8ec91a29b6b02f46da8c369c13054c3c74db59c12054c6da4e099dde3ab470481551cce3b9c74c91bc9ddf43ec8f34e3582a6018410791e69b8b022414e832d227536d607c878e9b1315fc2454c379b1230dc6da8d1b01ce3c3a6dacc371b8a02f261bcd89186e037c0738e351b693a561c28f1a9c6b362461b80e71a2a02f48b2822b1e0132d62568402986f362468a80bd186e33cc65a91871ddd32d687f8d9f01c23ab261bcd891a2a02f461b8cb51d2a42a48dd8e349d9f13e42874e95996a42a406e8079016202bc74a81df1d12041c7cd4cb5996a479a71acddb01c23c6a65acccd011a0aac06e8043070a453c03e817723be137478d80ef1fd930de71a8d151b12037405e8fa9186e32d48dd8dda986f02f468a8d891c6a30dc69780b101ba3ea403c8f0c986f03747678283009646ec61b8cff01de35348b687029c6b34546c480b1017a077c8f38e35065a093c3bf912122de3bdc6668e9923b93c360ef8f0d03be34e466f832d22de455c1274f0d9bb6450c130824b0efe3f5c7868e88999b33340cd8cfe9def39c40cd8df49c6b39140cd8f229b13362476b8d151c6a02f41158f5122ca459a71acd89017a346c6e2cfb31dae46ec8c18e349b13345405e8d891b8a461c77b91e0a3c7126c3eb51e1870a47ba8efc0630392036a77bc22b070a45947af4dc59b12371468a82331ded475e1c38702a3a31b5c2cf8718a23310a40388ec18e72378e3f884d09b8b362468a8233045602f47608de3017a) (ReplayFast.packedGroup 6 0x5440b6811d1f6a1ad43d986f5026a005c8fc8ee711ea0b5c1a8889f0262233427c850f049a0d546d482e9130e1e748e8897d0ae614cc37d89330caa194c1e483cf179d3b9e8fd87b303063b9c08e91f49dcf0094064815102d605b43d981531dcd384604980910ca638428fdc7b30ade060c064802502a205b43d982d723f205ac08e86b50dea054c00b8351026213e42878ee720fe023c0488ed5011a365c00b8027111a026c13388c31d760f541064ee7811e36a47738ced085a3bb28fcc025019205448fbc16d071547d635a86f5116e15bc8b8c2d120fd20ee2c2835510753f6601280170d7e04c27dac093011e45aa773c093011a02440478ea51dce365c76a8ced08d20384135884f806601c48b8884e9c2338e447f424d8d8e0b5c174824d05e936a6048808f1dd23ed41968fd89b4306840cd8da08f6703246d480cb1c220dfc3d9889523db0d4416383908f671ecc8f6891e8f671ecc2cf85d10b9a19fc8f8c701072147b6377892b23de098400b80270a6647b44868917079e081430151ef811a023c7748ddf033a3c728f6c92304c2023400b80270a66243448b84f921b2244404d88bb041a07fc6e051e78cce1a1277ec82110361a542f94e119b52384445d8017004e0e2c1a88895040a07dc77e4e11811a005c013808f07160d4445d8895040a07dc6e0819d1d7536a601280c902a236a4193892a9b53239c36388bb059e0094064815102da05bc0658027011e087c8f68da91c22067c6738ea104663aca708ccbf05d2479c7084da9811a32bc6d482331b7547b645d808d23da066c0ce82e91952479c6b451ed9176023404791ed0342364465682331b4947b604791e9997a0ba46fe91e78f3a08cc8f2c84d0dc9380e70181a11b3147860cd819d1ae136e60cf8db89e2f375c0ce8f16a3bb0abc0f48220a3b346148ded0f9026d468e1549186a33b07bc0f886b2a30f0784110518389460e6430683f4a2df18341f9516784763e4a8acc5b90b25455e0e2833f03214536364870aa2770a9c13b911f83c6097a880c6db0bc6188a430c8611081414682886e4a1af018c86b50ff88ca118c6b947818f020fb287dcd7b02be358286bc0670a5d42a625d8714a0df0144097502f8c3a089a815c81910b1406607584971ea13ff604882b101b53f5e82b8d769f67040c0838d628e3f1c7c3994f5180b64402798c05500613c06162835101420a2a777c4a70c0e0fba73cc0d9018e088400d807c8fc312cc3f04d2f8362447c09e49b38aea026c23a8d2f035126b607a80a893370d8c16c8342931b0d5481e904721810f9e2be83e69303175c2f949718afa143a099c10b032104b609980190259256627d90d8924b13ec28748ab856641523f0c3a308050f9e2e985cd072246541c543dd87ba00741f3468b873a0f7a0d1c1a3105626b2238c2cf0f3a0b9a19bc57909f614420d1c47110860cdc4d9915b034618e44cd44718ffa068c4cd83371366021c04584710df219444ac87e10d1615ec73c898c8fc325c423881a313361ea432988ab124a1d7a238c4711e622632238c573066e26cc35a86f11035068e238898d0d161af438181a31ea2210c3d487fd08e226343f089591dde1a2c4209045066e26cc36186b50de2021c0458925103622ac27385cf0b0a1c242a58659130211647804eef8d1615bc4c08fb312e1399e27d85148fc315d47a888430fc211c44c6868b12831af438147e18f520cdc4d986b50de22494777881a88e33d4442187fd03461f844b883371366021c04580851fae399c73889810af214541d783cf07aa25044ac84c508e13f5e2b4856b0ae226044ac8fb389f63ea61ea85149ea33d444a0833713661b0c798898d0a661b9a7d2c6df0a613e6e36f831a9ea3068c4b88f49879e3cde27c85129e671ab42ff85fd00aa0e7c1ef4f31834625c4797c57d1e4713e42884f0d879646820d1c971034615d44ac8f0d130213ec35f85690e0611647914f2987aa1802791c1a30aea25642b9898d1e1a26042b4855f1a2a166c0858f1b869a0642787c45902093c362b781a3823a021c04281a30351236e3d590b122a11d7e35f87028347068c4c0811d010e022c3b188db0ebd3a2636f81490635236e3fd90b10a9a1a6c46d41a3834604747444ef584b24242744c33713661ad437888590ece3a220d1c501034626342bb85970abe3bd44cd86bd1e1a1c0a77ac6511de93c362bb811d010e02142e781a90ebe44c449288ab09ce19544ac4f018ca6266c77bc5db0c8d3bd622c89589ddf19544554e8f86a60d12729c57b08b2157a0d1c1a312e11d962ee85fc834713e4747811d010e022c04281a303521d8c3b2875f108a1f8c3fd8e530a6616ec4a0854b21b226044ac857908e20ebc287481d8dbe052429541a39d1e04740438085103a068a76bd0a30dcd207619b89b3011602143b287690fc620742e3906f0a6626044a0857921b2143c4ac83af08e13a3e08e833713661ad43788087010a25c474785330b7e250427c90d912b2068c3b486fb0ca2266c74cc5db1d2f0f3c2fe4e958bbe00c2747c33713661b0c37388430ec20474744c087010a06a273cc9811ce316242a54e67810e022c27b84fb0a9a2602729c3371366391636186e691b70ba446d4e35875e17c26fac5df0bba00c26aac5010ac124960438089069e355219bc337131a)))) (q (q (ReplayFast.packedGroup 6 0x85c17888ad1dc60dfc336864a85130754752426390861e548a8424d9e260762035c1231056242c1318cf9120a224416b80cb017e005c013808f043e01ac234889907020814446824d023a44f48fa82e911921e4c44f913103060cc43d982891d9208d467548b38922123c27083e291331d7c44e44698d8e1bd435a8569113a23242c0889f1132060c234881b0df6210c3d886e5107e18cc45986830cda22b2234c093012211a26ccc2e912671e7442686e680d7032c013821f120a22441c2838700d63662234c6511c72229a035c093011a0244047824d1fb247d438188c90b02227c44c8183126611a40354d99920a032c1c28027043e224416b86f5049a04748fa88c9113e15bc35a882f21620ba4446494f8aea15bc4a7486b811a005c048802704160a32126cdab10d60cb41264d918be63616408879899f3098c482889492370b3c09082e891770b3c17442639056242c09180cb004e098c473821f12461ad445d8917923e15cc67c884310361bcc48d88c9122d33e6363903f0dca24343198917124e13e4658c6db238d248e04980910ca638e449148bb922e09840468017004e1afc2be870307020e1c10288bb03ee36446e18e131222026c6c282f11b7921f643d88c910fa048446644499c1e06746b34447888e1124884426384c6009c1308017040a36440658027043e02340488d991b5e32c46e4819d1e0932c60468091045632c40ce8cf89b5f02fc89e8daa9b3302440478ec7045a3b6a6c8c091011e36fc75b48ff8d6a0d5442d4263824620ac485802704c2024c04680170122098c1c28e390c96082433288ff065a36444cec6330c7226726c8cde504ce3d9a47fc261004e005c10480cb043e02340478d8311fe18e40fc8ec49b0724cc13387b31d7924ce6c18d9105e23662126c08d011e0934435426384c61c0406580c912660e326cac79721a9098e09182629a17210c3ca90d484c736bc0468091011e0e1c73b8d0b1ca20234047826704c63652685c3810306342c72f8daa9cef0e041c38261002e009c1028dfd030636fc6858e5f865a21aa6e1cdc304ca3d52685c261002e009c10283870702032c10f80bf23ea44f446488f51a16233272ec1f703f2235a709c093011a139c2474dff8126023c2cc85629b5702446ff8dab033a067c7094dab9bfe02340488d6b033636aa6dfc08d012236fc0ce8efa9b5f024c04891ea92ab024c048865312a9342e04881f71bfa36bc1968f451a1608bc7aa4daf9e9e39dc1788f3e9193024c04785791b5d21ee43d81211191242e091892b1216060c4c28e5d0af225da72ec92b0246242c0c18ea09ca3364c1368ed29bfb0234048808f1b1e3adc1328eb89b5f13ec2b2490b921636bc47081f7108d242e6d7890b0196009c0478dfd043e1ecc0fb88e09bfb09846f7c017004e08126d7c8b1120b36bc48249bb811a024414647b39d6a0bc472f428985e2335c1158e5e849b37f41788def1cba06846c14123819603240468025012205443d98123137639441bf8d9f049a0e1419388e1130a060c42381f303ee0a24458424d819603243d98123137639441bf8d9f0dae1bbc485898505ae15bc0c183310f5e200412686910d9a15244d785850cda1c52126c7b31376048c06486ef12160b5c0658e5106fe367c12689849ca3009406481511ca202340478f171dc53a867da89849ca305b44354dfd811a023c7508dfd034236424ddc7b3019200940a8812306a622fc48583551c9e26ea630c6f50122023c19a8c611ca124161a8808d002e0244013908f19be0a3245fc3270ddd048e8ba87b3024622fc2b480930122230c75189050c953a8e0c18eac920b032c013821f011e24141aa8ea30cca26d2482c6b50dea024c04888911c2220c44088e390c9a178447f89050c5607e44c04ea38c66085c7684dff811a02440478d931d4606846ff51759b5e048a756cead1dcf261c1aa88f49d5b15e4479835512f53a9e2ec86b29c2f005c013820a9c0723e43724daf8e020234048917492ab38e44aa4d9f8126023c28085a90acd363637a881a917f032c0648123117e24ce1bf88c3812602448d248bf804a03240a8886b0e0247da126c135117d048e12681231f6a3c8c4b1486b811a21ac8f08e17033e36ba435c08d011e21aa45bc7a90f41048e064824d1e461ecc06581231b520dfc45b88f28e571cac43348b7811a023c0c1897b06aa21ae7018ea68247093479187b311e603240128f2302a2054c0658027126605bc10f8967030622dc04786c705ae3c8c09a88c306a60d5443588c912f61b5c38c85210a66048c8f4471f8f3a4792091c093011a020c048808f0246047c7568d8d1b3e36446568d931b3a075c38f4ead8126020c048808f03423a8c7568ce71d423aac06f871f80e2077c1cc871e916f023404788b71c1924ce0c1808d011e3a946cb81a11c0123e6396884c91871b1c16b88bf83060cc439587aa916f3ac40d08da2849b03240128fb50f66054409a80cb023a05b4499835306fe36a477391f509f2143c8f786b50dea093447c88b70ade060c29982d1066223ac3d883c9079e1bec477865111fd093635a86f505ae0934468856f030614cc19888bf0f620f241e786fb1186194446b51f5804a005c09851d18d6a1bd42b581831ca20cc2773c11d11ea09344664da98b3e1732499c0250192) (ReplayFast.packedGroup 6 0x3d3e764806700c2424c6ac4f4d8bae17c278bc53312e63bee36d8e5c9da73c5c7648efb1da610b4033806504663e7a769c4051056034c06780c100ce007c8109027193a13d47698533084625cc8058eb70a16143423b85b51a2a3d1e48881909df7103420c8417202a105c20c8f3b082e101477d841901a60304764903509ea12146f680df08ee40c424f808b090632940328fad00c63a7402b815b1a5e3b548014f179e2e3d1620c84171cb53cfe3ca82ec9d870e6424f80d3019e181431385b50a863b0c1fa4f1780ce3926725842d1c913c162c08f229df7019c77d842d082e3fa277dcfe708323fd2775c40d1fc13aae03380651f1208cc7f44db3803e00540984d9d9b3a3aac0cf8db29b3b06840cd8d9c9bef056c6fb4ee780ce018c73781571c353b8e27c85811f51370e36d8dc29dc31b0c3844ed98db617843144ed188b2191a764ced1085610a47648ed29dab0e043814d2f85e20a846974ed380ce4092768cec900ce018476885bf19f93b46764806100ce351a764c4130822103c763c0611ab9189e36a86269d8746cc2254ebd803e00540944eb98732112a3a1c0cf0e853ade36b8e5c9d6b210c673c79505cd32f66568cbf195f32a40ce8cbc995b32b4657819f19cd32b60d0819b19593ab673f8d2c9d4700e403883b90f861cca41dc65310753856097806300c23852750c56b0e1939fe209841f1fb939de39887c907d91e961ca87a49cdb019c03280611a263d1c11a8f7e9cc3019c031852c9cbf36141734e5d80ce018c27c852c9c2723dc10b898a99b7384c03180611a66057466d4e159be63854663806300c239460aa8cda9c2b018c6f98e1380c233ea6f9ce1302b605846f94e139c2a055c73647778eee0862708c2291a4d38060818f50902b42c440a462780ce019433686269bff199c3414d078462341a6fec12122a137961a6838c924f249c43c4cc59c7633141198e2c9baf0194031837905b20c826e4c22f04563d4a6e1c06700ca36fe2ec86249b7b0194031836f062d36be2aa845e9b571cdc3e7841307da001c0384d9f8c8619143104d95869e0d126c3c39508120fb26c1c04301e601ea67cd085080533ae25d840298c319e42f08620935311fc4cdc39d08bd261e36c87168ab3156486f497f83d6087a0c4c545031125f60e082a5232525ee0db8fb892c70a6c10c495f837a04fa3c1c0f300f9092e12587830f7a197a4aac3db00a218024a7c34d13352536575892b8242284a493c1211189248e0328221004e036a48bc843104217c2488c34d0e05243633686d50e29242e32a846e91eb13e4479c6df0d6523be022807e91cf1b7c29548b38db20dbc38c48ad8d861b8a455c5db1c7222ac323449188b2124244fc5d90bf9209e3f288268d1717fc2fe80550d1522562ed82530c9121c632a809b10621f8c23a486d8dbe149a2a3c56b0b12151a234c3c107a600c2223c04f0159099e04980912065091e35c8d94848b085c7c941878bb206161fe86248133241404bc09708d224ac35a88e7112a248c0918917012e11a449588e70196009c10f806b112a048c064808d0512244404d8d871bc2372c319863d05e2249c4868dd709da0dfc3368680812f099c234806b10e2227c4af88c9130a22c44368093011a020c00b8091004e023c71c89a311c208340ff8ebb1b823d7c7a68185030e026404b8245048e111a44fc8c9130a22c4049808d002e024401385811c72192c4d1848f0cfe2384106818303fe37f244ec6d521b921f604d827290e3099c2348976907707e42fc464f804e087a234c06b0ddd09ae81585c284cf01ac234826b04ce23ca144c57f1c25099e46488f50306024c04680170122023c76a8d9704ce39fc75d426b824601ac23482890c9e2324135897d0afa20ec32a8e1312a920ee46488cd0afa20ec709894e90771ad437a86fb0f3a454408e817710f909ae35a80cb011a0244013808f0ade060c16b86f51daa365c730826b0df61ec419882f1043e3b2a327c28912ce11a4035864f01260234048808f1c7221c44b6894d0ca6026c2ba8d970306258c6ff8563107625ea438c093012238e40468029002e22ca327c4690512259c2bf806b0126023400b8091004e38e4104894d013639746e0428988d21ad437a806b024615cc3278e1111e61bec464876911ea060c27c889d113e023c1448870913f13e40468091011e368c76c809b04ca099c4778ee11d8643647d5817a913b15cc29b853310e223ac86c88ef013606a408e81768c9f15cc23486b50dea01ac16b889d0ca61bec3d8864f115a258c0c191d1107e0d4c44f897a915b024c0478d9f0a0225ec41d85668c9f048c03584690d6a15cc37a889d0ca6214c82286fb0f620b5c36380cb0192024c04888ad0662060c327837f09f21b5c29587130c95193e46485b7019a032404980911c9e16d44c390730e16196432748ad91920d4c45681831c9e3b9a456c06b0ae622741a988c90b6e048c06680c90126024444f85b520e6193244fc46905ae194c63085eb0246032c0468017004e023c36b87170cee089c1048d82913b024c0488e390b6e0334064808f12da2324461897f0b6a26a40c185891dd5226633286829123024c0488e3888d311a444e47b39c2a38040ce8d6e88d301ac06580271192227c10f88910246032c06480930122023c0c18e611d96)) (q (ReplayFast.packedGroup 6 0x222621584251e5612147934057988e0e1c068806700ca068402b8f9d1bce22248b2822b1ed5222603380651f3a08bc7e64057870e019c031842b1d260e1c215806700ca3e840688387085632cc0d0806700ae37a2142c57b091d015e1428c47070e034402b91650856019c1158f6e80af007c0678191065610ac03388a91112258402b8497203522260608015014e033c00f81930af6019c23f88890e052586045822f1f9522a6033801f052a0a8414d8fc722ae3eba02bc0c1002a029413081b102060584073806700ae45e488e912d045e22a4109896104923eba659c19b00ce3bca623c38701a2101406980cf0182019c00f8cb309ea0a146a98c470e0615ec0c98d9c988f019c0d08c469aa7034c060840509ea019c24284870e06324c2128c9c850b0a14068806700ca354c0d08dcc9aa70e1c0338eab045e08ac1198d531f9e09fc7b74d538e021bfc0338dc323ae3d5a142c387050a0342454c8a900ce39b41158f569967030400a8d53070e03440d08cb29b8700548c44cb380ce01946e682331bd1259607381d8820b04140c9428581820054052819b019e019c032801f050a0d3c0c88ebf04563b321c3c38701a12586060801504fa02921c3c06700c2351c0308067023a033c00f838712c2064c678496180c2019c08e838712ca32cc61a80c1002a029c0528dc31e0a25840c188851225370e0338061090e12246a2841b1a75259603080670e86067c678438780ce018c19b852f0b2e20ac4b2853312e5008e01180150afa0e1a6d9c6ad0a29357e2c085169aa7139c0534d4b8db614c204ec26d0139349e3ec844c9a4b203c2c84d218f3a0bb2689cd131a5a108c7ee4d13882e102469540d181a2161486b4d038dca339686582e8995f10542108d3a9107019c030883d2126220c2078d58935726ac803842d201526ae21184252049223e2068419082e4052444cc99083e324a41ec4171079220e03380612126357241ec413083240d2068ccaf135603444448ce5080a104c20684171106223c20c870300ca008441e8f7719fb08ac7d648839106404c2e4900e99cb03444448417083201947d6822f1fa9336e32981ff05da32e66c285f8911f375c64a488981a2019c66580d100ce01944448f9f0466409241ec27f107922260688eab01a210b421189ab195e22242e480c100ce00548058c9d19721c0c66d80a71bd2223c1c08ff8911f018c0338e9300ca3e8417888ed045e08ac7e7809b1ede09fc4474cdb80ce01947d0822b1aa63dba65cc3231d7922a615d822f1cd9222620280672046108c2149009203e36cc2e640d1935632bc202806700c203444548d471a8a106c4448d3a9153018420288a91aae101c4448d3e91530184202840f0812222469e486190c2456a444c5d31107008c00a850d070f15fc1ef40d19356435c033806500c601840688d2d1a2234cc0bd8cdb082a167c3778889110e1b0c8ad884110f2411477d87090c1a220a068c9ab195e435c067806700ca018400f8e4901a20e1c20a8c351a2633f47698cb320ca32e433f8ed91a9618244ab809b033a22a4678834f032132e6030806700ca344c1188d20870f0e1c0308ed319710e1e03280611a32034403380611a3a3524042806300c2015c6728d0302ba06c40708d250cfe357c15184a70c1a0e1a692c0611a0603840318ce502ba033c00f8d270b2e064c82b8d249a3b019c0308d179a9210246a043879ea2356c00883f481a3019c0308d4701a234fc2058d5c81a301842028ed3196e008c00a83e11aba172478b80611a02033c068834f02663d12068c0610b923c5c6808c39070e01940308d1700ce351c30580d10042370c1328d1d04be0ce47a2c19d19e9370e6e188a89e2f018461c87029da7030400a80a69d8f13e44b84d53803e00540108cf307aa04c2690c06700c23482692c06500c6018420a8ce51a32340c6a98cf7052a06c4045849f22050e1e033806120ca0e1c690cd271a4210546924ec382ba06c40ec4e4989ce26aa6ebc023002a1afc35e83e29b67008c00a84830a1a0f7a669c6d91bad24ce4999150935736cc4d5882b131e3bec4c5863119a536ce6d98cae9c0f16047674d4f8d260ba2669c9ab1056263c75b8e5d119e264c36f915b11ee333e42187951175332e665842908564092665d01d085a4082664ce071c3606746ba4caf995e01840338e49199532be7a2882b00c2334c4d58caf00c601840ba4caf80c2353c2078409199e332465788810a72263a657c061080a008c00a85971e5e0f7c65f84850e8632ba6a7c06119a126ae03085b71da626ac6a78cd09ab71f3c89490872256002489a4d4f935616dc769806700c2353c6a349ab8b6e20ac76980d3019e019c032806300c214cc78b8973135614bc75b8e5d0b6a1b7c19b89071a9e085c6894d4f9da620ac7a78d4f0a66105478b89731356397446e86df120e0bb410b87990ef608fa6a7ced31d92101441580d3018201940308d571ab6345c76384f50816182c2308d3f08ee353c76189ab1ece0f544b74ec79da63b1a7a7ced300ca01847a78f5f0cfe384420a822d1efd3ea62ec85fe9eff01940308d169ebf10147a780d3018213d403280610d063d7c688822d1a693d9e318863713313d7e03083871ebe1c0c61d841518713d7e00f80150b0204c27aac6ad0d4e14b2708ce111a31) (q (ReplayFast.packedGroup 6 0x2bca92cc6bf0b02244292bc4c50b8149563578342a4a70b6447a525180a60f82927c11d117549362ef82010bfd492e6c882eca49315cc58052478aea15cc5eb52458ae615d45ea52438ae615d45ec5241983615c45ef523f8ae615d456e523d8aea2b7a91dc57909f6015402885149d1f16243ff88671ce243340bf8e8e88e31ae4238523997de3d7c5415237a162487291ac36706852f9e2b7857317cd22b685288aca467194c40d523190661f42917c05507c5172e2bf85caa45b210c0908f3ea45713b42e8514b8bae1b148a54ab38d8a2aca74ac6030bfe0f6474a52298ae62fc28bbc121142140f68bb86889d4f1b7c7534eb59d6a40f2913c6db07fa149a912c5010a4d488e2738680a40b1b14902522189821964342521f809a02b290ec2cf05cd348669086faa43707fc17643ab805e00741d54473813611ca90cc4ed0d0121f60ff887c88e311c437d5217869a0b641b18344a42b41341394cad813621643f2847287570eac1ce8caca427139c8fc52118ae615d45e2520f809a029a906c5751791482e143828b009a029c07b8688a197432c37150938956424a904c1fd1301481e3558fcea40b18ac37252038ca20342900c6d90e3147fe21c8049088147f68488343038a064a8fdd0810be53ad61678eb4a3f30b1c34451f78db61aca8fad0df0dcd4736049850f0a220e748e651ef8dae1aca8f5c10b025147a635a86b7160d250e0118942a3cb060c6a851e181f601f2272c4e501b5172e27385caa3a3052429751c78db618a28b8c6f50d7245c28c9d1512196456a8c4c3ab073a17f28bac1f103c617fa813d02710cd45be2828030a2db050c018515f8d5a1a9c29350bf917642fc38551598636455e0e181110325442640c85c69cb31bc472c510390861b926a7c81b105e210c8588d4f0dc9439e1bb831aa1bf3cfc42150dd80620b8441ec5050d6520d641e8834a1b314140a68fa4a19f162443050bd8cb21a02851c0f10e81426e00e820aa12712dc34250438d761c0a819d0a30dd140be6a890bd21a9333e667903ca057080c300443d89c60f2c21e5027908a456a811c6b515dd396640d884322b522f601188bc9263008c4984ca3821604c2634cca30b7216fc6344e559c4239542de8e58a03f1bc43618d4c9e17457c3744efb8d861b1c55b4ca398ce16f465148718aea21c24c6c6cb131937160dc8dc49b5703ac77d40d18c5603424d9c0eb1b5509163198244935719544d9488f8936456242ec1bf10b90d8625383608f6f13043db409d811a3c2a01dc03b013906ee44789aa831306ec0c444918af6124247ac6bf11e9404e253916e9ce315ac738486381de218a805c4a3089d16560e0859490b71ad442d4e6d892e39b26f3c1c71bcd40260e38cb2995703d465547439e5e1d0a7eec2b7205d3f6607b80a690af016c42b4fcf869a426a2acc1c70ab11e0e02187828b1f071c2c74fcd809645b27e5c2af20853f1e04380891aa13ee625e82b301b53ebe37888309f3f07fc1394f9d823a0bb27bfc1e1043d3dae2cb85ca9ecf0dbc4c34f5f8c5e07e432989809eaf0aa41124f4f8056006410547cd8f9a000400687809e8b07841114f35801a0fb2795d0f900e13c9e023914087e30e541f84f2181ee02aa78cc4bd039a1c4c2da496383be258a78bc6d70a0216a42934eb18b5235526dcc0510261221e4438db91d613c4607e85d08f6f104c3db4ccb8dba1764310483d907a424a41ac83d1ab220d46ae483d907a332a5f1cbc107662f8a2acc1190ab13c2e03080f31e693bee21485bf09a11d6e079875a9dcf0114084816b025508260f182089da713ec2b04ec9838e04ca75ec56f219d3ade3598fb11d5717940184e6f8d86439c3844e6d872e118c2254e4986fe0d341a44041808210742f783b89bcf12d42ad85b49baf179c22b86469b9b0074094420f82120bf41074dc38db61882670c259050d33761548220995709e448bc04f0149222620d846b007a12641ca8d870f961f0c1db469da2520fb22f8c6510be1034636285d7122e1b9202bc5d70c561b9442188210d3a1bdc2f8402380c6034402b80231112105c20c8e9c9113018c0308ce3081e10246708cdd111232ac0318061034233626a9c5810a29347638490470dcd32de08e8f2e9967156c0c94cad840a1802441c1b10499008e44180d10046055c08e806300c205d47978878910f06840cd8da29107220c01180d102ae04740318061105605d4443488391060184068811d00c6008c0ab81751101220e44180570046105c068841908261ba44258819111e22246f681a1192715cc2e348839106015a3a1c06300ce14bc06980cf066e3adc2da402380ae220c068802300ae056408e806700c601840ba852f1966165c64988890e8632b2659c881105614cc4434cad80c232b2649c4151a39008e649806101a2340402b80231aba102c69f8889034232da011c06101a20474031817500ae10146ab84071d9234fc44080230ba5324e03080d102aa3402623c1b112c3040c89a48a9837e44d2444c0c1002a121405347b78f6e107c21290208f6f4014215900a870f10946494057870e034403380571e3222a478887b71da6019c4448f2c8f6f019c0318e6f02060194785811d1dce033c00f8d9d03220cac1c28f21037a0a8417881d30f6e1d52454c38700ae019c032822f1e15) (ReplayFast.packedGroup 6 0x2a66fe898b0d8a4b8c88188cf0152199c48e40a9919e1e544108023126e37f4971898b0182019c0328061002a22847af8989087a254405488811c26026c6e849938cce3bda467c8211bfa262c9718993119e26247af88a121ae161447bc8f7204d2476163868291ef0b1c8aa48cf9bfa4b8c3ca85db0bfe07cc86b86bd1326034c06785850b6a409c43086591dee153c9ba88f711e6233c16c90d512394dd635e8355122224726fec06700ca199476c4dbd80ce019403186dd269a1abc1904cd3869e37aa440cdbd19a60c8c48e88cf1bfa22029b9ce3d04b249528f4c3cf113d338630e9302936712644d94c4782aa311a04ec1cd0139038e1a78ce08077038c01d4cfb8aee33ea492c57912491b4e35c91e8864b1b4c19240578d6e015a697c05d1a5d447602d911c986f06cc61b4d5b80b6356a9b8c41f007201c23c0c15b1366104c84381390022000c3c0536f808e431a919c6b724653bf635b8efca6db15b4417536b808a01ea2d2c5a50b9d366675e90b322a11e9e0908d988ce719cc3d3536986e60dc406d53678b1220da9b2c94f06c609dc1c65363809201fa314c6491f9618a2992c1bb1a7e4c946ae53618fc232d4245535f829a14b4994852aa6bb053418e535ba5fa4c32181c3030d654a1635486ab0235497e942925ea6b317741e385fca6af180c2ff85dd07bd4d5636f852ca6a71abc353831aa6a3186c359534f895613d29a6c6dd0c494cbe9978b3aa54f1b7c9534cfd9eee33f46ae4e51840a07848694bc58a6e2f126f9c66b26821a1267dc5971aa9331e6f98cfb1ca2331a0fdc1fb21a94d2e3328648907b1b6c41e5349811e02441a4531981264c629a3c1cd06894d1697e88f38a0223ca9a1d1db0ac54d0615382ad0c914cfe2ed8fa90cca44ec324533d854e097a954c0c325514c1e2ed85ff260e4cee02a85fca55f1abc0f292aea673070c08881509a3700ac68d5319873a00c26fbd31916e9338e6718e211bee334299bc21717e1198633087bd0f754cd689a933380121f5a998c2c7051d39ce15c837e99c7340467181611ce534060aa81571a0145b6031916c87530ea422f532f966e14cc58e50238d72408a996c14921a63e6c995c2b504414ca625c8402a64f176c77b864d03c64c2a992c40b1a8d4c8e65a8ceb0d0d4c863198a6ea6131a249848682a63f1b7497e86b2a63b195413a4dc98c662f0268fcd1f1a1237247a1531b83ee08f298cc53316b54c5e0fb90d4a62b0c7408a86b2a6270734297531185fa14b2987c411085634b2986c6df10794c2e326866b04bd4c1e2ed864d22f617fa97ec2db260d347e97e8d1ea61312c427a530785ba00c2982c4af09e94c0e15b8220a60327f429b8ba2a08f1b0c8234d1d8d86347297fc571098a171a955ca1725562fca97ec2350452344297dcd351f8a08bc7c952f988d24bde36f850505ba1aca97ac585204d4a4e9498c00a5e73c642da81cb1ffd4bc60a281748e1f1c3c8a68c110b123072977c147039d434e36f90d2a5db2dec86a8af0a5d7052418b4d1f9efa372468f52e985c63ec23e6c05f0f99219e0a78fa48f471e8c43352e7821a043c35952dba5b63df41198d1ea5cb0b441678b16a5c718cc4c552e19a16456a6e2c1df1b894b7e10b8c1ca5bb16840a78530a51b1b948ad928ca5b708c411d8d10a2bb45741735027a04e3b828dcc36523714b665348539138d4b5e36d8622a5ab32e417352d38a5a3dc429352d1888247fc885527183fe49c2967caa103fe2c2a486c6dd0c45167e2cf890ca59b07e451c52cb876618ec41d44e989c2174a26bc4e909ae036a397c5850e5d4b2629b8a12a58f0b3c288811d20fd397e72f85f2a58b1b6c3598eab8bc63aaa961c3c30a29152634d85489047194c41147738fe21dca411c6b703fe20bc2fbc82321620bb4173811d0d3217dc28a52c180aa458a138c2bb04e14afe1fe8438a57b162450e466d8cda243434191950d014aee0ff92b8a46f07fc91b52b983fa291295bc69109dd17de1d785f6a56b45e43ec8e6c8c1f1e543ac44e5842e183a26ac4d509c94ace295852d097216d2958c04b025d4abe2fe92ad80aa0812823c6e7208e1c2a955c53517514aa606b84f4875b140c1fb83aca03f1ad480f52a78a061aca376c4690bf90c9619286eca1c7015487183dea54b176494d41858db60612951c2b7043d4a86167907ea53f1764300529d86463a2294dc3fd1b854a66153838ca14b42943734ea782923ffa70ec01b005e0f7a6a6c6bd1d4d1a4e70e879d05ce1a5c3498d4ca52b18cc94a52978486025413952958c7a2e9a949cbf50a662eaa948cbf50a6e2862947c2cf0d8e0bca946c6c516194a2e5778ae90a662b2a43ac02310e94a269408342a50f1b0c36386c516a93c2e35a8f0aa50b15c42b58adaa5070d141a3809125030b7c1708030a033022c80c507f8d7241fa903d20724f938764268e1ca4ff0d0c32086b2a4fb0da438c527b8d86366293cc1f705cd49de0f990e0a4eb05fc2a64eb783ee487236ac6d51d6d09ae0ea826aa4e705fc90b5271a2b649be82988430d32339a72fc6931cbd49b60ea81a49f3b3e7419b526b8d721d8c3b490b10df61a5c17452698ca60342933c65308e307fc23852658dba17943595263981a15ac60c52618ae615bc603525f95ba15b4579525d80de05a292dc5730ade))))) (q (q (q (ReplayFast.packedGroup 6 0xc829c7c5e10c914e360fe92e0a717160482144e58d9a13929c4ce5f270f3d5c341527f8682163c93f5385821640229c1cd1527033b242af4f8383fe37f27a5cf4b1f054dfe0c18846a6ef012c0564edd9dba3c8a9adc1fd1bf919de33b8f66a68f16041ea850e9f07143c5084f5ba6b600c27a5c4f914211c6636b85b30e3123e61aa86c70c6611c447c915a9c23071c9a34471842e11c2686cf4b1c2234327a5cf4b045e08ac7ad4f4b9e9608d47c152b780b203a414991bea4e31b0c3299270a2e70dbc1c7514189f2423636f81490a593f1635f85790e053b862c48ee09edf15dc0c94f538e020a2a789ca6103fa28ca40ec4f910393b96797857d1dbb014c2874edb86aa0b5c1974ea98d722752734c5e12695365e7548e691b2d3b36085810f0ac136262738d889d7f19946664ea98342365a752c089010e3b6a710c1b301de1d2a6d8c24302fe0cb41a38b7898bf317c7b08fc504523e4a62fcc5f046e08b47be4c5f9ea608c47a14c418b1241143fd92b70e1117c61d985f0987f310462f81a1187d31060cf819b1881366e6cd819f033636c26cdcd9b03423aa2706c01d00f936b66bd8e0d033a38826cbcdad0336365a734c19f1d4939960fb81f9160d39067208ab103ee2942720c1fd03f228c2327c64f01b5377e01b807099ef0894110830703d533d668684171edd33b62ed9341231d335e8ce825e910712d42ad899a887b12d44cd406b9e5e15f435f89110afa10f48a0819d00d617342db8ec90ebe0e04441852119ae33b2678d19d2139335e0ce8e41082e3b92441cec900a6067404a817b025233b46ef8883085a39ac08080e103623c4c761475f8afa1d7a441d37719ea056c734438387061c0a035c43d26ea06748a0857d00d60e2c1c7834d1e5e014c2e684af1d92168466b88830252009400f90ac910705ec2908ee480d715f403585cc841b0a5c882406b9e5e1afc2be91d7071a0d3476486bf0afa4dd421e84052282067425791d7071a014c2858351004616dc67b820d078e335c0358d1b0bfe220c2ec906080d70d4403585df0bfe45cc83e908b19e23b741178ecc91070404084888280d70d340948031064601aa106c053004610141f0802f005200b41cd820d19ae399267bc4e726e9335e66b8417082a33da66bccf508323be2441ccd71106056c0ae8cf4910703844418cd69ccb33c475f82351db9335e66b8e69082e3992677ce630e6d041680481c7020910f62be8f2f0b9a014c8a085b70d7e2444764843d19dd398e3fb853a887b06740a9812902124ddc21e4cef8afa03840ce8f2f0b9a1afc4888ec90e06014c2db8cef26f21cdc3b887f703b206cc0d88e630a763902731c381211a398a677c57d01c245040ce8f2f0b9a1afc4888ec90e0616dc67a8cef036607643b7937d8fea14ea9bdc399093e0fba677ccef070233b29bcc03300e14dde0b3815d19ad10f60708cf51cd200cc0d8815b087a07629bac57d0ba54ba604d89caa463006491852e385ae0cc2963d1b1129e0ca2937c1c70321083602a8031078e0832918c02d07c1480e017802d25d11dae0d8918b0ed604da8c5c1551add45062be9137a0be174a892c0470bfa082a82ec1cb20b9440e0f482af043d435e084912502a13f267bf8047018a442a7e1c0fd1e5710d403e4f1d881e3f0a774d2310cbd3b4e22c8d149cbf0adc1124ddf9bbe3c74720c1a1033a39047648ee89c2705240bd4dfd9bfa1a3c72f4dfda4de1b926e8c6c51f91133624b84cc99cb14dc8fa420d80aa083253dc82b14fa18cc31c863d14f629e453383fd0db6176444f8fa907a6450431249b78bc60ffc31249b1896a117a4d2c9c70a6e2a0a4cfcb8306aa2d1a311c5e10c45266684986690c8d263e1b6838e931719646e949898a0a14b24adc56f1035255e35a85751cb1254e1a8918a92a3015498c49478c1a18247f4472b8d961cac41b493f837e258249dc4a51b0d24de24c8d86925f024415780da920f127c1cc83ec83e3097c0f88646920306fc09f48fb81ee12ac23d80a7003a117a476c5db0c912376333864891b315e476948d381ce215c01a8f2a919f1cdc03848c18bc238f2451c2d124f5225e2b8881a901b111432347b985a20cc23a1c7b9101911c616b82f2887b44dc03840d38da210f423888dd0da21b7c48382cf01521b5c4db86f101a6033c4a18fef21ae1d0c4ad85b5023a15c449283cf133e194483f4471887a1b5c36d86df0d5202a406980cf1182008c23889b1120224fc3788fef21ae255c2da8571124a15e41e789990ca24b1a238c6a90db61b5c21e88c1119e11c42c0850e88e310f436f86db0dae23044678023114623a44a380a901a6030427a892f0ae2225c37880230d4e195423885fd1275233e01186d71146251c37886df11d202a434f86a901a6030446784f5125e15c446992c70a1a1d0a469c92f0caa225e8fc8896919f0ebc01183d50b0224ec0688653211e225a451c0a90dae1b7c06980cf1fde435c3a185b5023a24941d783cf119e0b3c451895319ca4812451c5790d3e1aa42b89203134a1bc49638655211e228a467c8ed240623ea460c0d3019e236486b85b5124a0ebc45e8fef079e230490188d2887b10f443c88a180c6018400f8015110304c40ba443d815210f40318061003e00540a98537025e338a21ec6d112e502a6054882b131d) (ReplayFast.packedGroup 6 0x2e7a641c0eb2231314e02b8c52989f320c02b8c4ea78b30e402b8c2a8c47199431152fb9ea2356c00883ec9e833d047b08f93045634d27a0cf41046608b46844f419e8608e46884e49a5b64bea719c1c70aa20652707d2af040d343e07b84872609335635786411c9133162da8e9f01b5330e6628cc319aa08bc7194d0d822e0642661ce0f0462330a682cd0d1a1e3d04682536b81f64daa9e1c5ef1749343e6868237047208b4687487d8ca221f29e0d341277f19ac34153bd8de21bd45b253bb959e45445af4a678ca2299a9a1c413080e35028fbc04900f9153e34583dc887b11f42a7843c9b5b13e48fb499d91222672683c0930122023c1a3834b0e021ac42b2499d812239a44ce4887910e36b24cec99d1a0d3a7e06680c90126023c9a14e2d853a4472707c233047638b26fdc34d269111262248dfa9b4f369c74f819f1c1d3d06119823b04723d029dcd129120d4ede00b93b5804e24141024cc99b3a3322683c8911a0d4ec61a8828a9a0f4ec41338d07219226ba683d3b10c5e43244d14d059a0e34129d8c8c301960324048808f20f21abc72493b0a76744a41f753b181324eb6048808f27594ebe048808f069e0d1a9d6c34d068d4e7e2f086b2a1bf18e40fe90df22b536ce2c083d51b663ca29cdc57316e94e5e37c937f8c724d6a9a5c34f266e095494453378062063c94150918bb600b412c82e11c7a38e484884b7031e117a815c3db20554b3612c834f01c6472e14680f5014d471e2d49116823f0b5408f82e8a29b15cc40d427984f2450a857c4530c8d3c5e35286ff012202349a4828b012d37ae410869999ce1a642fa4dd187f214b2650c6511bf925a6081813a905b148421d482789320fca3fcc6c70e3e4872396cafd03f228f2308c1fd03ee2a5223ac65108ea209c2fc41058d320b9a02bc057023a04140ba806312d21af434f86bb0d7e1a8c3fc86110e5a20b46e88149272e2cec59c81470a4e07f42c28ca106a6218459e8f1706d22cd49bf8b1499431afc35e8b3903fa1aec59d869f0d4a1bfc1c68ca10e2e2cf49c69271162a37ac5264dd18d7e0524555482d92d2015c08e810502ea1fe4308872d00c604d4350869f0d4a1bfc35d86bf0d460bbc9cb882d15de051c29386c70b0a1b9442090450f3e42bc8a68af1219a0d548138abd0cb237428a6c6ff071a1afc35e8aeb0d3e16c438b82c9259a3282857c6bf0d762bbc363835310c20bd457882d706d22af2416c057023a04140ba89690ff21844396882d0d461a7c29385850d761afc35e8bf903fa051c16782ef272e018c09a90af06a61cac6008f1706d22fac9bf8b78a15f1a8c34f85270b0a1aec35f82ef0d421a9437f838d19421c5c600872b273637461a28de70c8d328635e84bd055a0b248c7820718eb31d42df8c62905b0b3c02b811d020a05d44b481350d8e1b9442188410f2a1e7c17a8353243a254c0fb86bd0d7e3742396c063026a1af4350869f0dfe1aec35f86a312ce2fcc5f78ae9028e05242938b37059e1b1c70182f705ea084499b8353238e0e3425e82c91f062a0a308c7f900ae0474082817500c604d44b486bd0dfe1aec35f83e91942051c0a49397229a2fcc5f78ae9166e1b1c16786110802380c17a8353215d18465f893370bae184417b872d1059453663585bb194d328602b811d020a312e29081748ff3015c08e810502ea1bf42e685b70a42041402b815312d231ac61d8c9d006a039c20b864f99de01c2082c96918d604143fc805712d2193c0b78c908c9f193c2df89690d3e1a8c2968ca10f06312a650c43519411fe64b48c6b18f6015c0a989690d3e1a8c7a58405192205bc62e8c470eae1fe429d85bf239632827a5c6bd008e082c0f182070dfe1e0c7d5828a987f1f243f941058dfa174c07d85cd0b6e25a46358c3f0209312e0d08c4a987f015c0a98969080a14ec64887f302de446c6238c5c820b1e0c03e8019020a30fa6e8c1fd1509015e4b4805702c631aa327c6bd0d7e2fbc0fe8ae880af015c35d86bf142d015e35f89d512d24ebc35f81fd0dfa015c1d78dd1142a193c4fe853307663d2c50484e7273d374635086a50dfe1afc36292051ba24384420865305a241144e389ed1c7a096432c8667068628641a9914c80af1afc0fe934b142a1b1402b869b21c14d2e35f86a10c9e27f42998a11275a28649c6927113da271c12c934a9dd33ba41f953af8d7a1afc4a64f838ca63e0a9d6c6fd1b510b9612c894e80af175c36286e500ae210c17288210be94eae2428cfea75310c464b4961837a25829d3c0eb26e14e962d891c0a7471aec35f928b0d7a2a240ff8bf8a0f30244049864c9cc31a0481e8e610d3e1a8c83c80db0976149a9d0c53317dd4e7e37e85d2a73b035c2579078a7371aec35f8b3b18020d545bc53938d7a1afc9c993990c564b269648beea7332fc429b8a14a72f1a9437f93949cc31a7c3518e60a72b4d2409153938dfa454a4b6c4f10d11193e34f86a107fa18843518527097a14b40e586250ce24e54327487b8ce21a0a327c0630d7e036c327814910f525a635e86a10d3e1aec35f86a3273225b45fc89690c6618f45fb8ba527264e5a9ccc6a10d3e1aec35f86a30c5e18e431d8bfd12e625dc5d483fd272f14b43108527039612f433880db272b13c434480f908814e4e35e86bf174a0ff45fb53918dba)) (q (ReplayFast.packedGroup 6 0x101c7de41ed87e235e40f68d611aca072c6be85bd1af61744a13840f028e27faa1fc3f11af207b46b081c31ac6021c0d680cf1ad201746b280ef039235c415081cb1afa10148344ffb8fd613420f6cd7b1aca0fc46bc80ef287e07b21f8c0cf1ad2030ca2a8ca91aca35fca2d8d6d045a35bc6b391c51ff635ec1f88d610f9e421c0f6c15d019e35a49e581ed28a10fc66bf94551952033c6b48405086a10dc6ba8d730c160fc2a2dcd7f019e51661188d68a8ab51546bf545781ce3592a2ac0cf28a708cc6b4545185e235c2a25c6431aed07b60d681c9038a07b46b05449a80a35c2a20cd6123b335946f1c15d1af507b67d99134819f030c06a81ed1ac2378c06791d9043e006c9f6d3ed221547660f6941c9bc707b46b080c301aa054c6f18ca92216006ca04821e9bc707b46b080d51ade50d41828f7e83db07b4a208ca923b2033a0f6c0c301aa087c00d81e103da054c8859435195107b68818d6b0112035410f801b044a016c06180cf00fa359420281ed0c3a10d4a248d811af635e46b8829f093a03bc2df8de31c4107b606a821f0036030c067807d080a35948818d6b011207846b382250c0a06b46ba81ed1afe08dc6b6867f1af203bc24c83f325f61f3c14e90871ae244d40e28fb283db035410f81ed1b860892a20d44b0186086c17781351aca35fc7e18d6d046e359c02391c52216082c0a985d91af64494219905f1aea51046bc544b8186035411082250036442c1918d6e819f35fc65480d50472359c6b78f7f060a0bfc6b080cf1ac94c4e0e49312a86b50d46b354458eae1f4c1f954279af6030c06a815323b232a46b2910b02ba006c6b08d6f284e35a4182821ea84f476465481530186442c0239426a667202c3e751d99aca3f5e0b38d7a8e8b00346b583f50c0a4772067cca901ce35c40d680d5019e032461e87451b024ccc11c8d671ade07847bf91a328960c1c17d82ef0c0a18546ba86b3083251146be81c71ac63ecc83d91d90eae421c6b987d30e6e3cc40388509000e21441f78d79093e3f5a999d3331951513611d8ca88e8b32a43a29333847635b23a2cca901ce1d146b181c71afa12a4a268d71035a035406780c900b230f411c8d671ade07847bf944523460bbc18382fb1aea185c35981191e6235cc8c291d926661cc2a25c0d50c3a461aa22c0e7035a106425287cd0f020a9414b8d791b0237c633f8d6c8e8b51346548df11aea129ca2587449be304d40bf81cf187a37c4083944d19521d1424e84a31af235dca2283a3035a0354067899d195230f47bf82ef23b235cc02a906126324bf430b930c8e8b041c04381ad01aa1d12a26cca9053e0a9414c8d6b1ae235b4a269444a89f0bbc10f544da1da0ddc89d54498c3a51246bf8ca928970784a22544983c20ad4013801b221601f4a248d7507f635fc8ef8177070a505aa24c5e507d2370aa23c4dd235d511611c8d66a8870a5c1528d6d1b0203f425891aea7bb06f4a0f4fc39ac20aa411093dd01f201f4202910b02a60aa41108d651afe0bbc6bd944320be3f0c33f8d731aea36041ca93cb21123bbaa21cd651af251041fe8d74a88303bc9e5943fa7a21fc43ab53dd9ac201246b7943f064603e40408d791aca35fc6bd84390c3a360424e93dca87f01246b986051aca03e46bf82ef1af610840ae8323010210d46ba93cb21120fc2a1ec2391ace35bc18290eca877125ca1cc3970899361e24c87eb2252361a3bbc4351c1a416a007c1bd00b60bc4005912b0f221dd400782188017002400587768e53181420283fd1aea017c3945437836206cc6b0830f1ae150d611c8d7ea7f303f46bc849909364fe46ba5181a1f24602a19d3f11add50c615a8c3d0056045ca1886b3261a1b6c113543180560ad430a9405044d41a624d9068a85f35e407d942d995250ae11d8d7ea85303ec07c8688a84f359c1168d7ea66b1fac3f391212669509603080f901b5508e0d982970fad50866b1832b0321507e044829d225546d614a829b1ada46d46b54f319f623cc2a0ecd6f060a3582a0dc60b1afd506624e8d80a82f359ca0ac2371ad9504e07c94119ada503e11b8d7ea81b03c4268540b881e35eaa04c3051add501e25383f284970a7c125540585fe35baa01c0ed1ac950061188d7ea7ff4fd43f553fd933a35fa9fdc8330fdd4fe62908d7ca7ef08d46b34361853203c424c805f082208c411b8d6f1ad2359c88a8d651ae206cc9fb8eef001a1d2c3de8360a7ef0a643e8883306c14fd689483f2a7e732a420b8d7aa7e30e146b853ef9afe08b46b38ffb1add4fb60b78d6ea7d718341ca84a707e9236e46d87b8a387036c33991c323814fa69f48d3f0826403a9f4c407081a355a955d2ab26034c0429c853314211c3e38586c30e1d29fe329865114fd1ece6cb87b29be3146428f81ea82cb057c0b281671be14f9e280852aa7cb126c64153e3934a2a229f0c5250d654f7e97e8f9a91cf053c47349c7938e048451c4e4da7be39342338d78a7bf11ac2318d76a7bb03bc2df842709a21fb49edc7711d854f662d59066a7af0e547774c8fa242311a629cc53191d4f560228130a7a71af48e453d1893216fc20784d0a79f007420153cd98ee015c6264e2d811238b29e5c1b10279213e06f884e899b118c2668d279a4e1fa29e4c05302614f1e0258130899b118c26651198e0e) (q (ReplayFast.packedGroup 6 0x35a46b88d6b037a02243a6912b172a35e42918d7f0c12258c3bc84350eaa32a487d81d28a47100c302895f065b1d4c4b140cf822a358408d8101003e009405a80db10aa509406e8d79195235940ad81b1026e447484380010e6e033a162d4631b021874110424f82360404015879105de088a08ac115049e360415b8d69003203141568d6d045e4fb4654424f849e04542918d6d055235a402e81111ac60b14043811b0ed645e49f794571951093e0888d63022a148c6b682ab1ae20a9c6b5832d055235a40ef811b049d148ea168115018a00649f642c58222358c0d78d64822b009408a82c509ab35a40c48d7e822b031c08a8d71058a35a4a258ca9227e35ba227d44b1951093e896824e831302d411882331ada5094654411589aa062444781111ac60b146b48113022a404c02e8c3d0a461acc3208dc48313135444781111ac6021c08d81b9058a35a402e8113022a404c3a587dd1a4a444c0808c3d1afa42646bb854503120cb46b586410d66113c1cc85251ae942666b1805d0c8637166e28d6aa02730f48098d7d094a12846ba8d770c7e4f82809cc3d0a4235d4809849f1aed404e31f85230d65349626a888f0222358c0dc82c51ad20174043811b003e009405a91bf092a036c6928d7d202612642908d74a02713540888d630372021c08d82c51ad2017444791bf004a007c05a849501b634946be8d79231e03ec6b68fdd845e32a2692c49b1af203f4a178d6c911f007c01280b501ba2e5406d84b11af113560888d63058a35a400f8025016a360426a80dd172a036c6bc84ad095e12ac6ba8d7d1aee15148c193330b2913566c081111ac606e41628d6900ba021c08d8d250ed646fc895880b2252050c26a8d7527d6404c6b9840526c64fca26ac1111ac606e4016801f004a02d42908d7d1af61c1c2ca888f0a8615146bc8d77196a13548334d258db604540898c3d273d1dae08981110952129c6be90991ae90b16a0482c48c3f185c30f86b28ebb00ac110431380563f7431f92f68237046c189944905ba30f4152829d1b0235ac320930c8627046c14882c58056087a151c13f2112241a14dc85d1ac10a5630a9350823735a414d8d6b054235c414a833f005a009400f801925020a8c6c0802b187a19041628d7d0a0a4374291811a858b35a414d8d6b054636043218d77054235c414a833f1ac60cac00f8d65236a35e405d80b7020216f42a281891a4a1d7214acd69052a35b405a802505220c4c1508d71003e036c14d8d6b00560b1484e4313803e35a48da8d79053635ac14a8d6d054235c41518d8101620a4408080b5187a12f46be946928d60dfc17782dd1aca0e1432085bd262a0c4c3b58d60a8d70a8c6c084b71aee12ec6ba8399097a35f414d8d6b054235c405d810106560cfc6b1854503121d743ee844ea8d30a8c33e8d80a36b0a8c6c080b5096246d2a33c7150d4e191aa32c3851ad93b0665484290b7250b46b68d7f172a3b046ef8d670466468c6b44ec189362e5476053e58b724f92693c49d098235dc72693d9072e349a834c1b520d1518e24e84a7094635e46ba8d77012621528c0d42b1ad921460de815b10a24604a30cb95019f033c0384851837a016c5ca8001000e000c01b81371ace1d5c89091a30fa618144288d750c3a3604a2fc49d054a44aaa2ec3ef2252516e3f58862926f203c3e98d73281e24dc6ba540f880a16fc5ca940f1afa126c0da94558996118487f9066a81f0e8c20285bf172a13046bf8443281a134c24e84611b0218fc833940f0aae359c0238067187a147c9a2907d1fba51629eccb95098235dc72684970995451e25d80b5055a4ff4a1250ff8a8616427d9c2ad228d3836073816700e1378e30283f29ab7356c6b68d7f01f6471411b8d669ab712bc07d80b51afe26748d7822d1ad10e966ad83ec808335fc1d283a31aee0e6c6b983931bc635e472684971af210745ca8d651af616fc26587eb0f8a01046b38fab0d11378e1d280fb1c190e9625c8d65265214846bd8d61074a35a430e8d811afe26741f88d2f1bc635e2697c49d1a5d0fc605a829105320fc26f1cd7f133a02d407d91c5235e505a697c1b100b62e542df8427266a13421f8d4251ad90e966bf822d845a08c46b38fab1ad907b63bc8962816b515465480b5080a0fc46bc80c31af647dc20d8d72819f10ac6bf40b59af6033c6b483f11af202d424d8d7d039a35c40e58d611aca071c7d981ed1aea125c6bb8b950b7e05740e987570fe2134c23093d8816b0fc46bc81ad1aca02d46b881c9038a07346b08fb31afa378c89a87570fe2218a05ac3f11af22e541d280b51aca033c6b4805d035a0a846978d61039641a46be4d2f819e35a41f88d79172a0a8400740b587e235e45ca80cf1ad2021c05a8d63038607146b0800f1ae12e560778d64874b18140f68d7507e235e40678d6928aa32a46b283a5086635fc6b98d7b0c1216fc6c0943f03da35d41f88d79019e35a402e81ad172a34bc8df87d710161f9c265846120ce150c2d585911af934be0678d690536190c6b54b9587e235e46bb8e4d072e349c26543a59aca07b46ba83f11af2033c6b480d70186100c3f0801d07360e946bb848d00f6022c87f8153028e35846978d71038a07346b185671afa15145ca54519ad2512e1198d7ea87f0224045944b1ad507b6a1f81eca84f) (ReplayFast.packedGroup 6 0x74c6bc81df01f6267405a9447282d077e0e98d791afe04646ba905f1ae6102c6bd84a7072a0fbc3e7880b01f635946ad8d7d036a16ec2c987071ae235bc89f852e83a735ec08c8d751afe10445ca84a71aca4ffc9e841198cb204642568680823335fc4ce8061000a04646b68231046e35a46b3804703c200c41cd83a7224904666bf899d07e2359403080b501f246c4a1291af1ad60aac6b4808903be4fbc6b8805d045a35840d9843505e235e410c8b950eea517a006c499036205742078119001a4bea08cc15d081e046209fc4b7055a509208dcd650b7e35ea08cc1b1074904566b28499097a35f4a0585bd281903a605a84b923020aa405c8922819f056ca0e40b99eae359407e8d79016735bc177830505fe35844288d70808300dc7068d64801f03f47d9400b9952003c0058df0801f4ff405a800f055a463a005c0650015003ea168d6c801708bc6b44005816a30f4012801f005a00146ba80cf1ac6045c08c800b092a129c252849f093236046be8d771af2156c22f863f0d661c446f384d709c20adc1568d691ada356c7ee400b801635f40078041019e358c0028d75022a358408d81010032007c01280b5016635b48e78d791aca06c43c08ca9284a03e425a910b1aee054c0458f50816702e4057d4011ad1003e05c8d69000a35d408a8d61023602bc0748d810c1a003c6b882ab280235b2057c0d9017235a40058d7d000a35d408a8d61020202bc5ca94031af235b405982ad054e04fc6c08d6b0eaa18340f640e9817235a408a8d610236040415c82b31ae235ac0de82f1236d02e66b280b901d20abc6b5808902360aa46b69403022a358402d82b51ae206f48959121020200647a8813902a632a4394807e81d302e41548d6d280604546b082b51ae206f41578d6b0112093a05cc00b1afa033c6b18119022e04546b0811b020200ac61e80410172360414a943f044e0bbc3c881bd286235c205cc0b9000a35d408a8d61020200ac0748ca908261d7430283f30f9e421c10f82ef12be5122074c0051aea0454015821f1afe3f0c1b08d6c8173002c6be8041022a358400f8025016a35e42578d6501b606c407d8ca902b6002c6be80cf1ac600146ba81151ac2046c0808f510f9a022c2068d771ae6156c82b4041803e009405a80dd172a036c2578d78801700ac0208d6901720ad4a2780411ad202e415a81151ac206fc0028d75019e358c08c8117023604040158c3d12021d5c3e9800b0f220224045800d1ad635dc1fa8605044e191418886b2801700ac00540b9808235a401580b901d2500c6b682a90017002c302822081d335c407480051aea040408a8d61017224043ab87d3224201046b481bf019e358c08b805b023600ac3c8941f001a35ac1fa82af0c0a3e6c11340e9800a35d408081151ac202e448087570fa644840208d69037e016c08d80e90f22507c3a240e9819e358c08c8c3d280635b41548cf70c0a002a05cc0411ad20bbc08a80050b0a033c6b181190056352c1114041a80235b40028d750082360430680b9022a358408082a7055635ac6b882f1065a240205cc1151ac203a405c800a81d300146ba80411b021834a008d6d022a358408d800f28650106a1f8d65280235b4156888f022a35840df811b02023d443c880412315033e08a817f250a00144c440b99ade010617893f0801700146ba81151ac2040400f8025016a03745ca80db1af212bc2558d7d10ba35da002c0411ad204546b0800505e235c46b7946500163f72020c00b19520014177802b22724602005c00b07fa02e408a802d0032010403e80c72116141429540b9822a5102059c1151ac2007c01280b50a45002e08a8d61020200b4005840303a635e421a8ca921f6033c05c80b3226a43e418940cf805a002c20181d31af210d465481151afe358400f8025016a0b146be81bf019e037407480db1ada0aa4a2942c583a635e40058005022a358400f8025016a0b146b68523a32a03f46b891af05e235a2162c02d0016100c0e98d79086a32a408a8d6128061d3406741d3822a35843a6811503a632a487d8b951ac2046c08080cf203235dc162945083a700b40058d7b0806101408a8d6102360404012843323b235946bf8d73036216fc69791351b021d5c8a387f1101e35b4a0793d8819f00b40058403080a04546b0811b0202033c89a8f51210e000446740cf822a43ea005c1151ac2046c0808495097212cc2568d7d1aee35e40df808b172a51047a84005822a358408d8101000a125425c84b3095a35f46bb8d79037e022c5ca8790800b00640e980051af2002c8f08ca8801746040028d79005a074c201801f016a03f48d88e68800b00b40e984030c0a04546b0811b172a002c6be8d7b0c3e32a4a15852321f610a46b68755210e033c3bc87371ad201c400282188c3f01040ae8d6480172e5401681d30806181428281151ac2046c0808c3d037e126c3c880870016358c6b481170c3d074e0e98ca90ea635a40679180862710c487d8d7f230a35ca162cc3d093a0c4c6c040cf805602d406782a905891d4e22781d383a61d5c3f88405004a10d42198d651af235cc6bd85bf27b224dc6b680cf228e50620e9c1151ac2074c3a6c1b11ac9148e08a8d61020243ec09d41d3822a3584080813e819f04546b0805b0236040401680cf055a0aa415582a71b02)))) (q (q (ReplayFast.packedGroup 6 0x164e0fe86392495148e32a8651151d13865e8865515211356326828d096e26a2159c02f04be0acc6eb431183fa0c4417644ad88b2469224ac5e9018101fe023807e891b09641a7828c889f3dbc38143fb83fa0b4487043f595ea28ec7af8af687e33afc73490671b3d0fbe0a282d921cd0f2633288c0874f19ac71843a587ae354a1b0c69520a50cb627c8f232282143c093812507fe4bf436a431384860cba188cd850be90bc62f183ff0c410b16028804702f10a9e090907e853700b46e6424f89c241b211cce8b1c7e055c6984231a6061922116c2c70711089e9f4841f1a8d08660328188842b0b3c3d341ed89f24d1a0f5c655195907a632a809b0aea48520efc3c91abd04fe32c88ec82333adc57441158f2e3ada074c2590c99033e01885e904ba030622c864c816b029407b90a6816715cc5f940418d5e1a9c18c40378216064a007c0ef23c5002e0f091a3040e4ab444f4009809e4c62002c00f018e031405f84d51aca001405d800f017e045465480b5001235c414b94431ada35e40598036800b002c6b68115195208bc6b4800b1ada001408a8ca900824fda005c005001e031c06280bf01fa35e426a800b1aea0454654849b093a35f46c0861d01d1002e08a8499094e12946bc8d81001635f2020c1e1001e031408a8ca90442460400780c5016a03f4a318d791b02126430e8d74800b001409f8d690013501408a8ca921de50d2002c115195251440048d6d000a35c401bc115195243b46b38037001e01046b08d6502b603f46bc81bd01ba01648818d6b283e1cd4a304009800a04546548235045e00246b381e11ad102e6062821e8013003c0628115195208bc10f8d68800b35c400780c1022a32a400280b91ad2077c044808b1ad635dc0f480091ae625446b380cf1af203f411a8d6c819f00140448d6b03d2022c6bb800f018225446b380cf282100260ef800900020bbc0208d61037a003c06e8115195204646b680fd1af2359420f815b237a01c20efc2ef008235840de800f01ba04546548059225644840ef80cf2301077e0208d61001e037408a8ca900b2001405a8d7901fa35946b6907b284230da0c4c1e11e61033e08a80cf195102e600780411ac208446b880dd000a02d436f885f0642358c16c8190808304546548d651fae010409f8d68815f16f42c94041a81202bc0078115195201046b480b90db60622020c00f015e35940ef8d750a4235f40da80fd1af2126c6bd85bf022a32a42148f110082037402c81eb042a0ff458f893903d908565a481a303db08543eb41eb801e02bc07e8d7903be35d46bd85211afa04543028ec083bf01043e4800f015e03f46bc81151952104c24c941b07e5062602087c9001e02bc07e8d79018a04546548c3d017218144bf851d1aea4fe48cc40419af6003c08a8ca9015e04fc6b480b90db61cc46b280fd1af2037406080bf000a30f4214816700824dc46b38d7321da07841868f30827f045422740af9ada02bc00280b5027e50240a8413f829235b400780c5022a32a47bf93f682330454a16400f9afe003c08a944c801f35b40078d7e819f02cc6b2400f801e181408c400f822a32a4007806528a5003e4ce81151952001405a8c3d001e08cc11c81191ad2359c6b791af21da07841839115092a0beca2b8f311ae6109409f8d750f4a033c6b2413f9ae635c46c084b9096612b41fd8d7d0e3a12347269118823707ac110400f933a02d415680db001e046608a8ca9046608e46b491a31acd003e05a899d001e35e408a8ca9096e35dc25d8d75233e1f4c39c84bd1afa10ac5ca81191ad2186c08d943d21f601c208dc1151952001461e8003007200dc6b98d6721da078479882ef061a0a6a08cc115046632a208ac0b500c235fc4ce81191b0204fc08d81151ada0ab433780da822b046c08c8d811afe267403080b5022a35e425881de822b046c09f860503da35d408c8d811afe267403080b50932104405782b701b612dc08a8d770fd60e649d9411b827e35fc07c8d6d01f635e40f68d7508221264302811b27fe503209fcd7f133a08646b4813f018a031c0c4413f83da35d46bf82191ad2182c08c8d81133a359403080b5015e35b400782ad027e35e406d8d770932104425e839928ba35f210cc1191b0235fc4ce8d6500c202d415b8e5f2606461ca1b801b1ace504c06d910b00fa054c2028d65023236042588d79097a35f42de8b95092a13443f6877103b107b6a1481191b02451c6b684bb1afe267403080b503bf036c15b9458823335fc4ce8061000a046430286090c0e35a46ba81d31af22e5424e81ed1ace011c0f09187006203141c9839b0746077c6b98d77080a13320f6d4131afe046430286071aea074c6bc86091ad226746b280b503be10142198d731af616fc69384b3235e50520efc07d1cf24f3a0e9c0fb0eed04660e98d79023235d42538d7f20be35cc205839507de1f443bc81df03da35a410c80fb133a018405a94011ada4fbc6b082f11ae20aac26e80da843303ec6bf8061016a258c1188d6b1ada13748d841ed83da068c0ef81191aea129c6bf81d31af2417c6b9840b072a0fbc3e980fb00be26746b280b523ba35ac14f8219286e1d2ca0194471ad908666bf8f571e8a505a0f6c1191afe19644ce8061000a3b640f6804703c200c42f18dc283db196408c8ed91afe) (ReplayFast.packedGroup 6 0x6c424c800d223a041c77c4dbb808e07840308e74855f011c0f08061055e36ec03c81091ceb02fc8da4dbb9d0e46ec74643159a9a082a157c791055e0c5474891151d190c5602393d300c20c52157c791008e4f4c03082af062b01e4084830d062a02fc0c442af852a0a5c0d980ed0f2210cc82f804727a607840308e9b1d26126402f8e8d055e33cc89e9187060e0bec2ec80bf25ce0622157c047018a0abc88580791d06054c88c808922091e4621981e100c23d146ba904119610a5614a81711e3d0a562198f2d20be3ce424c804727a6078403091d51f92442c8a78f1505de02fc06280dd1b76461c04291b502020b74084810b021e39d47598295036e3cf414c8790a36b11a41055199a332467a8d9c047041546be7238e5b1cae392c71d82970019467e02391c8a333332c219889e8ddb07840238061275e0d3c9448343041600b42ee82d90dda02e27eecfa90bb23f728c5c48919fd38f607484b71c79460e026820aa30313cc3424b918de21bd45c851678bd2095c3245163869e458612c828aa29b12dc981899b0a120a526cfd10323ba1b746cf5073a0e64b5a7dcc0911f710cf60e2833d1a19451e2f385e91c9944fe35f917ca2730d341a151199d3a16fc74d5007a00e41ca05cc0b900f9444e0fc92b886074bf4181511183920e2a844d089218544360448293225543ee6e291b3120d3f5e7eb924d08d1245e12c88ec8ab315647648e330a21122e2478917091529ee53d8bdd0caa2a7253dc6530ca229f240fc6530ca229ea2f8c5f10bae207a87cc4b7133517c631685d70be1430636485892181439e37986f5157d43761cd9310a1af1ea43fe83310d3613ba307c1d502424544307853524b9431e08e8f22a18b13e4862426384c640fa681c6c71a0516c636b839b0b62100a862c50f2282431440e5013829205dc809802b0a0a0434658932c9a9f1ad46a750c587364ca2744c4f91e464504726839b0a1d39467288195038a3a2285fd2fd006217a447a50a98d8a18cc3724fc381ca3f0a851c12113e142762c48548a13312dc22f507b8b42239a829c21d0ce24b5a65dc15d1975413665a81d3203205d2819d05f1c253f5e7eb85fca03b28640908af0a03300b400e813082f3005400f806102f1404e0a4817727aa384a803d3291ea9401637f8fa90bb20f1c7eed2e71a8d3f5e6fa82030c051bb692686ec8a93060c2b785489d63032c97e8eb082f304c40bc4eb18dbe44349ef4abd957a3ac44e74fc388ca3f0a55ec12115793f0e24b873a9f6713e483189709f3f285c0908aee9f3715cc5b54f678ae62e1a7a9c57317e93cc635788ac8a5314042944ee58d5e0b743764ec1a6060c82758c12113d914a6294855e8e57161409a872a854314042d48eb10dae1bac295429d85420a747bc4eb981a63972294c5011aaa1bac2944ead8d5614b2745c5970b9939e633391c68b6316c48544e5986aa42fa3a2c7450ac9394608b81969c9b04940938030801b03bc0064e3f82ba4f2a718c0ef27a137c620893429b5b1afc6d64dd78c724e326e6c089256d189e313889c845f08bc8b34dc5893e3ae26c0c463287535fe24c942685e31b6c1784d7d84fa4312687c5c91a1d35ee2c092c29af3037c9bc4d77858e47ca6bac16b21ad26de36d89b6927f056449f492f80ca24ba4c7c323131d35ce36b93a49ae313e47724199838606626b7c0f7275535b6030936e9ad712f497946938d721a4a6b4c35126c919b63298f9e8c4f189c3364d0182b234026b3c3512661359636f92dc89d315fc2744d6385b649926b0c2070416078c7a94d5b8d6a1ae457c4d4b88623f426a3c051218d3516094812d00a6249269dc22304420bbc148911c9a5f05c49b54d2788164f5a113c22727d2105c20784091a79089e1138d270846106c6a24d27a00a10a469d4227844e401a692cead1fc9342e15a822499cb0e6c8884cad8a6e40cc85c420f841e42aa238c6cd08e132a6165896c987f0b1c3bb9330987b049c1e88512986f0ff436d84f90a4d2e5635a8e589693175c2724a158d8a1b924d4c6b70c5a175c32890810be125fe2be85cc92c70f5444f4227844e40724afd23b22c508b61a8822c92731b6c296467d8b5e519a2d6c0db0b5a19f4a334275813615d48268274926f19548a64923879617f2480cd1b1b71233e296810925a5230624e90a2915b0c6c18e82b50235223e7838e7d02b634421d0c5892171083e27c8f230a1e014c1f0802d07420e6c293852d039605b40a8820f11e9217e1b182d91d11217636388518d6a4582418c35514c50b160a490e5058a4bf4728431386be19241a98312901f16a43eec5011ca51f4697590db260517ce35c88310df620443ce85f28f4f194c0ff88210f2a17ce08285f28f4b03043568ed28f031b0c67247799a1639123bbc20722fe082a3bac77f0c991dae2b892568ebb0c8c86947558d5e0b7416d86ec8ea70b4496a458b89f611649c18514898714cc261858b115902d62ed80c10c061244026827d016919ce9b487190ce51d361e586028e9718ac36290e08a93433443287a90ffa152419847458322065c0e3855e8947128ca1c4729942a0484576471d8bb617fc2fe805522f51c463338f668dab12942dd83ed187e14ea34ac4ab08bd187e25085bb0b21186e1a88fc48c1b4e048b545e380963f62053c04b014d)) (q (ReplayFast.packedGroup 6 0x1dd4325907709d6027c142444180ce1bc45d5421584b24954074417987b6255428a40ad815a111c0268602819f00541f08ed3031e033a09fc0150efd034e22d85ac8153179c4d840678dae37540304065848604fa031d27d0d3e0d34903818f031a113a030d3bd0dea1bcc73c8b5c80470cfc0ca40218436243200ac82b0029007e3588eac802b00544a180151262007c011801500c623a401080a90a6e1b1c10a88bc804315f4031801f02a60194030832900423d02031c0151262019c03184f926a9007e00a887511423ae400f857d0d7e01940308dbb0042475c682401f90ea005622080d31cba228400a844101a6397443c40158882034c72e88c50882034c0a980150652007c72e80a9122625cc29b892705a224cc93d86c512f225bc1b78dbc803f019403182d906c60c8200ac44101a6007c00a817902a6397470a41798882034c72e887900c605e2010c015004208141a880150042337c3814dbb80c601840bd4db78aee1c0a6d3c5791ccd367e1a990c09b1712641f64d498a86117a69dc6f326d9340e1678d02888313b40338061088133ce2b78d8c977f3b443568e5292d315f48a949618d660d0466b4475876611d2413c827184218ec5df48278c6a18bc5dd47b78f6e37c46a4479185ae0b44557472d89b213ac66247198d7e4b9c2858d468ddb1b5c2d8852c8ce7177c0f085fe8cc70df438c435f8ce64da41af4611808a01f22abc6110e5911262ab8448833f198c0cf819d1c3d198e002819b1b6d155e6d381a10336363a283c6ff072104de04d8004821f02e47828fa907c102e67d483e28017018402381e127a6002c03e80b9017e03148c3810f0c2e04dc1cd8f5a821f011c005807d018a461c332810e87773cec6f681a11cb5043e023800b00fa03148c381e1021e02e218ac557096a0ea2183c10727f6127414c8662856f0d3c1a141418dbe14b47aa86b10175032e2be851681774a9c7ad400b8016078405d82b7026e078402380611e8a08840a0820b019637d489242b78016078415b84351eaa449215bc00b03c210e46708687026e468a157ce4d0a25062601f83ba8277142409d41599962140c8b7413b8a0e00c209bc0470416176489240bb808e442c06291870016078405d8615224902ee05d8fc9008e442c062810f230d02ee023910b018a461c00581e10c2e4492005c0bb008e442c062918703c204ec02380bb221603148c3800b00c207844ce8fc9026e1b749e992f7031104ee2ec820a826f0b748da40bba0be078405d8cdd26061a1a05dc04703c20184005899d017610cc087919f08d218549e992f6821f0784665820a817710cc08781e100c202ea087c00b133a10cc0f0804700c204dc10f8f45056e043c8e441378416050423440bba08224e2005c04703c2082c09b80bb001604ec047808d02b237e4735819f1b15056602380bf22160adc0a48f7e827704dc15b8f7f03c2011c9e9806108d24c0c30a92f6826f011c9e981e100c204dc8cc82210196082c2fd92f8826f07847a28433008e082c087c5fb1b85041e24e84d0801702ec219905f080a07840058107220643b410f8fc921de3d1415b81531e5a181402d810f093204ec1f9912902b238dc71d81371c8d05664b08f24821f395c800903712c2129ca224107817610cc82f8405008e4f4c0f0806105de043c72b9035204205644b4820b0eae0f2c3e98907205a024c98c8ee5020d043e0f08047021e0a568ee930311da082a09bc0f127b9043e2028605021e04dc09dc7570fa6209a09bc2ef001602ec7118f3b0206056409d410f801610cc796400b817610cc2028137055e0bbc00591dd0c0a043c42b87570fa60a540d08de904fa450a14ac605104d043e72d8e4b0932511471f400b826a02ec0f08047052a461c08791d50016082c0bb91150dda4cfa087cf27080a417c2198137055e0a548c3860505de03bc0d881350176011c03083072216054c0bb9115235e040c42b87570fa6043c4138fbb1ff2406c24b8e2c860f03cc9d842b59bc206847214295880a417c2198137055e0bbc07781b10176011c03080c505220adc15a82a9221646bc0a9810f052a040c81890251f82400c24f8e2c855f03bc0d8805b03c2440c10f90ef1e8a0a4415b8605052a40947e090032072126404493f528bd0a5607781b100b616fc0068fbb2052022424e91071d8504de0d880bb0866417c0f08e57204205540818137220643b410f8fbf1fa60a4415b808901da3d442539036826f417c2028433204202ec72b8c470eae1f4c483902d008e0184087c1e126320b749e9820b0796041e6cf914d11d902ee82f82950f220abc05d8025005a043c09b8107060e05c47f94307821e0b740f080472216031418a9186826f011c9e981e100c2054c0ae910b1fea03146799187060e3f72083c0bb02160a541578791086610140f08047020e3bcc0ce8de901e6029c1e5820a820f04040d882ef026e1d5c3e980ef0216078424c8de323ba3a9469d40bb80c207844a882af0f220bbc14a843320be10140238dbb2216054c8da808f0196461c30280bb204240b424f8e82817702ec041808f008e442c0a9913d055e1e441778295086603bc0838fe88177032c8c38605011a023c023910b02a60abc3c882ef052a10cc20280bb1cea3a0e1f987cf210e38fc8878ef89ceb37a40ce8ef2820f) (q (ReplayFast.packedGroup 6 0x24e2725c99d077e0f446de83fd1b5a392c7aa4fdf86da0dac7e94fdd8d7e13ec3594fd787a2110c02285129fa7137427880da9f93157c37e86b29f8318e45fd4e4b87fa26740a691ff1c950dd61ba837701b50c6618c831d06ea477a6a1cedd1a853efe2e486809f7716047dd85110a1e0f0c7264fbb8b0213f427f8e4d07ae145a79cc28723060a2a766c4df01b50f866b88ec724460f8230ec6ad0a32188230acd711d990c3630e86151272053c18688f322893cb631e863917493c467888f2789e61a2278ac6c30ad616248524ecd87c23b1a75cc6ad0a3a4d3228acd470a29257e27d895e9d430efc0184e9ba2ca221a749c2d906c6456490b4e918dea48ca0a0c14d028109d632a82749bd3086c9a6495f8d7e257a673c10906392eb61b680da972f36f405d4b9387fa4502588c34f26e5140e2818e468257042c0954a6b859e49da2f6cdc31bd115264748061034a2f0c5dd8b2516c61adc2a48bb50ae617b44328baf0c363bcc538865310a521961aa93670b12060c86b88648bdb06945d4454996c623a45e18ba90afa15247458bae8a9315bc0c1883f0f5e01ae3b38f2f1d8e047403545298a023b4a0d2c6b500c22c440d285290a9217b45c98a6b0c363bcc19b8793023a22ec5cb88530ae64eea5cbc653146929ae78a83550d6a018484e8ecd0ca2194c5cb8e9b14d52e4e1aa8bb3213a2eb45688ef3066e1e4c92745ed80c22d845af8e931572499c52b861b16ba2e8c2c482cf0d8e1ad49b38ea110c221942f68ce68a932c440d28529172615241aa897f0b0a18e4430454986aa1524666c57d1d1515265d685490b0a25fa5c9c57d16c22e4c7458e90972715f435f8f2d00c22e4a5d3d36717470d4c4a94b93a466423c52b4529834a2c445ad8529174a3c9c16b83550d8e1ad45d1909d17423eec3d0884310ca0bd41799205106e1c2c09a8211174e161475c452996b62e942948ccd0aea3c3c5c9452985ae0d5436386b51e722e842bb8fbb0f42210c43282f3240a20dc3858211174e161432c91010a513eee3d48d8d107e3b6c328817f04861e945c94f3986aa1ad403085491d9a161432885cb17253cb6421863922b53c9e2b98ba2834b2c4436388e900c22ef47dc81a5176e15cc79c86bf0ca2194c5cf8a730ec7160484741a591d22d942be8f2f1e4e3b1c745811d176215bc035876321623cb2035c1a500d606a27dcc8e917553d6e2cb93e69e7b1b6c1f84f398c722142796c8bb15ad3c9e0bf818319f62ec2792c4e70afe174a78acdd715993b961218d76962323a45938b211dca2c42779c355208a44c441b85851de64b8a750c5891d413bce0bf88d89d9b060c2b78ecc9de3440c96b4ee59bae2a9a766c853226220fa75cc65920e533362b78ba08cf719e433d80da98c319e463084b3199938b66e7837106e6199c35f85811d660e0c71640a98cce02a46e74eb3859642da758ceb716413ab61a6875e916f22dc19745ad8dae16b2755c57310a13a961d7811d1e6d3a6e1a8913e862b18cc5dc40a9862a02a26a7c1211a9d35167668d449d2b15cc58f4e938ae62d7a748c56f16b937762ba8573172d376e0fb81f915a137666ee8ddb08ca118c6ec4ddb9fbe11ac6ed4ddd9bba3fb42338fe09d131c5c156838c95a7452c569436986d2393a2ccc2cb06bf35cc1af40638b32018a38cc0f50155005600a87189d0f00547dc4141802a050209dc015027502ee00a80ba855f00541574159802a0562741c015228d39d600a8e889cd7005485f4d47802a351a726c0151c99399e00a90049cbb00547eb4303802a0c0a72bc0151d610b1600a82c48eeb00543ba432d802a0cb23aac0150ea9392e00a8eaa9c8f005496243a7802a0e9a1afc01506bd38ee00a9122801300540044951802a254271bc01527bd38b600a91c29c4700549a54e1f802a4c7a70ac015266d37d600a8df4998b00546624df9802a4e726f8c015258d33b600a8cec9bd300549444de3802a4da26eac0152689370e00a91b889af005426b4dbd802a4bf26ddc0152501362600a92829b0b005474a4d43802a4732234c01508d133c600a91b094cf00547fe43e7802a0f9a164c015059125e600a8d4292e7005483b496f802a46524aac015239d250e00a918e8cfb005485640db802a036a26dc01509b500c600a803089ff005427f45ad8cce0964054871481a7005433388c308b212b406989330cfa094c16490b70b5924ce3338459095a3b440f886a70562373a069c01501b2031c06b80d29167194c53345a98b5222ca498cd851ebd22f600a8905058e199c4938685211e13ac26c847926d222f43234927802a230c333869f0d420b1c6e7871511ba266434281cd0562465a489c243205d18a62f08628921b090c3244315856207c418a8cf08153469405488dc9143199c6ff88a10d0123a600a88c31ae60d7c1658dfe918b005433386811bfe230ca338647232a22f63538dce9143005436c8987232a1c52198c35306610c5635483a9062a470243cc35107211cb680b900d0a8a3bc2220c5791221019e00a85db08b2193412e806702760f648d04067802a11642ed864d04ba3b4c227872d06720f641e2933680c31bc403380610de62ec422088758af21dfe35f89108e5b0054769818d1ca611642bd8d89214e13ac39683a704b6192a227c0151da6063c7298459067e) (ReplayFast.packedGroup 6 0x439422f83df8aee1452180c3df23f20f84010830107f219ba1efc02107c20f7c18086810afa07b46b284bd0b9d359634482cb207a4d642be899d01b64c1c22f85158b36173a1efc02109ce0f8426083010afa0fe41ef86f11aca0ebc3018d1b0a29359635a863d199621c49904ccb8c662e6a28ad3590d7a26742fe86ad0d4e1452337d3590afa13e47978d71218a1886184812887f3137c279899d0bb2414c06d84f920f50c06010862124264a541f08f330bb20c0433783f90d1119be1f0889f0736332c337899d1aca0b2267bc4f309be477a310c3e100423c94310802f19ed18861f080211e4a188267bc01d040a4d5a310c5db06010fe62ec90530dbe18844ce84e709e63ccc18080db07fe359218dc6bd0bb64bda186c1cd0b6908c68ee8230852b11a46fa85fc804333dc010829509ba031c1fc92d0852b1b7c18d83e1004226743aa8e09052a47e472e924d05e23f7c0a68320852b0f84010831b1c1232a436f899d21ca0a540a7867d277e036a14ac99d0eaa0a541868fdf070a1a226c2c3cf1be10dde0a28377062d33de1f0831b00420c8c4ce875519ed2e5e191836d028a0c5a18dc3e100423f8444f83d31f521b741028673030d0c2636f935e860317f47c085fe8433483c145402180420f8410c831b172e0c044a983090d5a36147cb85fb0a2536161f0814d1b092e5e1f08d4d07c226749ac85fd07b61ed66de88f486370f8410c91ed0bb60c262ff92af11e908661f0831b1ad600845cb82190dc21af479992ab0f6a04b4671830905fa176c35947b5843247b474d8e1d255a38241f04295933a1ed42fe80551b7a0a5419047b58d5e1ed274dd1a107c10c6e01083e1064647b418d4df1a6b226742fe86ad0bbe0aba6c2c99d0c0617fc1ed8df486370c8c67b86af063535ae03f93630c052e5e319863d14050a5633982948f6b177c19082f1a606468c341421985e21b841f081ed2556008435e899d025a08643da8b97029a36148d083c507b217ec6ea91571d3612144434b978dbe1af44ce8d4d0bfa0f141ec8dbd1ad62e5a3dac99d06d60db41c28df084330f840f6812d0dc24aac36f86bd133a47b475c814f029a361495791a10bf6086447987b522ae0dac2418e9b9d361a226c2c99d0c060f146c24eb98dbe3534186831ba55e17fa186c31d061a0c6a6f8c4830d1137269ac83d51dc617f42ef8e4c85e30f8401082f09ad719cc1904d4d8bba401a67bd32d0ce6434a4dbc2a919ed120e27584d901b50f7e31e8dc885e30bc41ec83c5064605244ce8dbd1c6e434c186c67326550bc619186030bfa079c357932c804300841f041cfa3f20d4424189408043227c7d480550bb21af44ce8021039e4d6427c8e1e839f1b7435e83df1e6626dc17883ff061a149a010c99d113e3ea402a83c51b7a1af42ec8dd50dba18846a692f7017608648ba80211ad63ae44a78671063a4e440e780db070a37c2796c00b087d39564ce88a09be313ac344492f848607a244bc651112d0fbe3198c0a87c33cb41f083ef129e485c1a683631be2190416c892f097a12dc25d90d90dbe064c2808fc89be319fc1c643e18d020fbc1a68363129e0f848ee831509ba0e2c2788e550dc23cb46f8838c9e5b0f841f78363129e477416c921703863ffa72ac2d906c63a9a66bc575178d305e2769153125e174425e8fbe87df0fbc1f0831512d20f84512c639103f18cc5fb47d18c7240021f7c81f07c20dbc1a987d107de19645128c610c72403240fc81f07de199c512c3e109f21f441f78659133a18e48008a25182e14dc68e8cd70b0a239c34486690cf928963198a2499af0f8418a84f109f219644ce8d1d0b0a239c1d3481f87de199c1f0881f23f21f4463083ef0cb204b431c894d2002391468e88430b0a1e5472a8cd6903f0f843e88315133a138c278835f12a63cb440f8fc10caa2a123e8c3ef133a40143e8836d1fbe24bc25d84bd23a1403682390008fa30fbc1f083230fa140161f08314a00718c461143ef87de0f844ce83151fbe1a02800c63318453f063198bda87df0fbc3404c178c66305a66bc5570c722bf486a8b8287df0f8418a84dd133a400c1f0891d01aa0fbc36f814f06421ac435286af19ae1922796d21118c2407c7e04c618c664e621f7c22123ba17a432443158c7218f418a41f183e2192a1f0c3e120020c8c36e83ef18c124e60bb817b008a4782497c99d10f719f434443e18dba267449c887b20020b641b19217129e392c27384ed09e6137c4978321038626dc06d867107c204b243dc939025a400492c887a8c1b13ec2bc860c8c4319bc20086209273401472584e312723cb20e7c14f06da1b7447393e70a0a065c0e750058dba392c8009217129e401427984df125e188a802d00110f7392c36e887b255231864ce8c610cca400e33e868290f7253c90b836305b21b7426e84f1125e0c840a7887a925f24bc0c683f0a0031b7473486650c4624747e5487b89ba26747e9867d10f5219e28085ab10cd3ff654f809b17bd3d1e06180c70b6924e649c8d5f1e8d3fe607b93089e8f24e46d38fec9273392c49c84771d7d30fe1a88c3e9273392c49c86771e8e3cbc25792a9066e16d27a3cf2f127248c472592a91e8e3fb636e83f09fc3199448e4f478d7e15e47a388d89c97199434049399e6e30dc33b8e4b09da10c419b905d09f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc6b884f90c430a6c31051cb829205da181c30312a5437635e8dd4873f0e7c86e51c9824227aa8e3c363242e455c7ff51c385ae0cd28e0c24311d937c61a882c7091a359c6bb825319fe35bc06191e71be146fe07c828ea1971b1c8658eb6a37b199c47651b98e3e3ada8dbc533147946d61a88940938b27140908a3689ab0d3c12c84d4891b4b34027848ca36307dc3fc51af8962122a239c57508e5414e8298baa949719443298a4aa1af1624656424ba2b6210436186f1049621445b6821314a21954597421386aa084a42eca7f208e2e3442e8b5084973a6c86b8cd71de640da109d15b10821e7c42187a910b6218425486c311f20b5c76d82f30486084c734824b0caa2f6a5b6cb6d0caa29828d6c5770ac146963329218a33f2ffc8cf8bfa9f3715d47cd46298c52419c75f519f9ebe2a2a8ccd18101b5465e8a791d5051546563f08ceb0c95463e22980da8503013414051838a6e27b28bac0c505820ac410c828b090e1a128b9c5750ade2f4215fc2bf09b7136c2e9516f9c9e199c1b883731fab3f4c6e94cfd8ce6088a114cfad1eee33f411491bb1fa93b160c18ec4a0eb1bcc37a8a5c9157116445544d789ae41d2887c259221d45662b98c18a29b15d45f0506ba0d62ea20eec6b703b9451e544809b1791449612b90fc91bb1a5434040a9918a02a489286a711b938d62ea8e3497bf0e9c3244a7f94fe2f7a89ec03108ba1dd209fc8c9027d1a3e347900ea20b44147f5512f8ade2a02892c6671bfe1a0499e802f0d2902a633380a90e29448e1d7858aa23b194437d51198cca178494d5117848605fc3d24bdf97be195454f51158de21bcc60a4bcf8a462f3a09fc13f1fb9443e1a49235006d12fe22984bea20f1f848998646a20b00ac3a24ff38fc23fcc01791048567179c1598456a20b179c7f55101974a4e845fc4bc797822f0c3158bbc94eb2f1c328865314e922ce4598b990caa29b287ed1cb050d41ae8358bf8978f2a1432a8bc6a1df15bc5f550eb8ad21c0a835c3b3179140d683c83a71a7d40462b785731799403e35b91fa9fe7100c67587e101b207c27f5d30b0c8d3f8e016857908ba1d121a2d33921fa0d127d0c6f30dea2dfa22bc4570c99169e22d85a69de34a1c3724e19808a41aa702c51d063920d689988348c2b3b1c1cd86149b373bc42954d4181860dfa69ec09b263932be1cd908a883b350420e842d0842109c69e41bba64a06ec6578d1699931784281483d999232f42068d9b000a38640ce8e048a0720f428180309c371f846758ef69c3338642068e1a9ab317846d64d41883a3504211841b1ab135066a0842920213cce96c8a889de3035c8744d57805a0f8a215c1771b0510762158d57083a107c6ae4d579aae109481a4eeb8cca3bc473446298cca18a273fc5df0c010e2687591a3071134ae2be908e82bf3e3c0af8e7c9a27344c69546078c0e18243058fea8c0f3e243038f949a631a0469886469a7f19243258093027d10ae80a900f085634fa699c05307c534c623c934e9a4b10347d04d178376345a209cf330825101e69284071dd634c2209cd351fe6104c7f44d2b9a663f8a203ce7f080e34aa7fbc0d9225d3f9e7f58f950c163fda699cd33081a3f9a7adc6df02923d6a86ccdf50f6915b64e9856d13ad41ce2ba9072a1af15d45b650bf8ade2bea85bc56f15cd42b62b78be8a14b19445ca509d824a049c6fa4db383e636ca42ec6f510b941ee3c1828e9eaf1e0c6884f0b83fa487272fc5d91b5935367ab8e5f0d09209e2b98f0a8d1b0c8c8b9461d8bb2353218ac6db0c39041e18a882681e303c408343618d1a0d82057c49b015d3c760778f1c80470714011506d89ce41b210ac34f042937e62d085d09af7031c6fc4bbd91d22ef227ec4fd1af51b4619f927e865b1afc19644d589aa1922266c4970999083e368820e87f718e41fd41eb8aea07aa66ac2b919a936c602d933491830a6446046f786a636c21b0c6f706c1187e0da861e8b1715ec2c54e1581da508a007c1b5001d02be0da80ae9a0f341c70a50778af64e0a78ec4991e39091e37a8246a0bb41745444e23a75e388a6fcc0cd1bf133b64488ceca0e715bc56d505d94d214cc5414fb19f62014c1f250538a722862723cfb51c8d411e2ba8bde935b061c95192a485030a044d64e9b8aea3a6a820c79d1d6d279659b853713c940f608e8da6a07315d456c50378aea2cba816c7510a5d40a62ba8a0ca0430f3c30145b38b66445a80dc18d202e158c3588e10a02f06342b2500d86a20862559c6c71565401e2b98575165940162ba8bcaa00315cc59b430781e20c1a76cc6711db117b61a685ec830f1b6c0c34ff98ae62fba7f2c1431a993f7e6e1838c9f2f3e5c984460d8c1a0cda7e4c183205d3f0615d91ac9f7f16844bf4f9781ee0a2a799d30f1a6210647f24f2d9ff21a2275cc0f7241d343627c85790abe15947ee85ab1a193a6e2b78bce8e171b0c3854e55825a0012723c5011c8d37c61bf838c843308641434dbf8a72284a6b2cf2d1b7d123e050848e92df15cc57446758cc635cc1bd8ca901b50c26282830880433954010437b86f619d44c3466f87aa17f228ac6f104e90f861c585cd12de174a180c5fb017500861f08301133a00841fcc31b1cb900861f08021060213b46548f0d07f2035c60b43f9a07a267406d8e09260e) (ReplayFast.packedGroup 6 0x75e0eb8639005217140eb45c79dc2488478a45c58b8e18a491f861b0b8a429456e8adb23da16241918cad13a5171e314923f0b8d1716314923f22b6210c3d482c71aee038c12190a50b8918a617b90390b8f429456c45c595523b6c55d42138cb223fa0ebc0291c12084c0eb44c7858e3e9a109c633123a199458241d78052075c704821305ee2bf430d8af523da16241918cad13b50bde35f8d2a8427382457541d79c122b7c0148e091562255c7048213058e038c56140299c120bdc0eb802914fe4dfa014ce0900520bdc0eb8a7f00422b9488984c7160615c42c9c3610d1e2142263ce0900520bdc0eb802122260d845728a4514fe1ad42ba908113024b2c58691a515ad075e17b802903ae131c2c9802124e2375c2e28a5905b20d8c86f929d1389171601086510b89164e010857d24e21afc2c98dd7212a1c0a2c9c65112ad131e01482f703ae131c010915b10862084378883b24660ebc4929072898f28dc32880211699075e01482f71c1200840eb927114ea2d320ebc1d70042456c42186f1246628e217bce0905ee2a7c0148b0903ee29fc8238bfb098e164c60d86930a6614dc5de8b931451164e704802905ee411c5fd8ffd153e2c240fb8a7f00420d6c6218dc10646353c51444c79c1200a417b9047153e2c2453f802118461b14372885110861a5c3ca927886b73c849ba42f7805238241ad82f70042456c42187fd0f2a1b0c37886b50b2618a426388510b8e48f2314c6dd0df219542f08ebf15be111493c93170d360b345b68fdd242e49d45e742f78042456c4258819150a446453c86dd14da0bdc35f857d1222333431445c783ee32dc176435b805238241ad85c70042456c42187950d861bc438c8851247a3a6c0fb8f9c8e33195456f81f7262e0bb45b68121069a0d8c5068fc5064614c22e3c0211c12164e36186f119ae29d4428435b950a0d6c53c802112d22a542b88a3f22b6212c40c88430ec21bc435a84c70b2627240ea81210a6e47942e34593914e0c8c35f84f90dbe05248a08c3d115a11d61fb8dbc86b72a1453c802122b6212c40c8a6d239a0bde54a85330ed64bfc2c2881d03aa2722014c029049717847754223a08220a20ebd397207100a670486e10052075c3e8810712d21bc470486b50c7218cc9228a9b17b6195441790b108e9075e2c98e090496075c53f928706b6444c8a58c1f16aa2c345518a2d0a6e432a0ebc24b0b2600a49438e0904461afc38c915b10861e5437886b503ae28643bf88a50caa0bda452c91b14a11dfe57e8a3f126e2b7a125d2871c12092c53f835b2226452c5868f8315450d6e5848b5123722a7a111d15b10861e5411141d78ad215e40eb424ba2b6210c3ca85930496088e11185c484970d6c704824a86b700a42c98e0906b61dfa32dcb9526fe497a2e2cb9526fe48fa263d24510350d6e8ad88430f2a1bc40a992870d6a15a42bc81d70446206a0ebd15b10861e545ca8bcf03ae195456f82f79d6e2cba0ebd15b10962064420879f208a210c3ca8a9514a22a6c51f88a514f243042c48ee1042e0b3c08f82a506b6196c17b8f5103ae131c2e2485d8a661daa3b9c09b15c9164e0148e090ee629fc797811d1d5a21748898c171896164c66d85d712d22f8a625d14b1619305e5518a450bae164a42ec7731c1221725a6d37f172a15d451b477380521dcc8ad88430f2a088c5ca937f199a41ca50cd15b10861e545ca90372052246c91e47738afa1afc70487199222092a23ac6390c662a6c5828eb7169900a67048029233d08ae07d930884531dcc43142238ca6292c3288f0b146d06962d5852e80531b8470480290652414427681a5182e174c2e88701039a0e2a0d2ce0900523a2c68b8e0914ea2e545fd8bff222626044148a190f3a2cf448d8af081ff31ec642822b187500a67048e8b1e9a088c68b8029245616742d080ff0e3219f40478017004a025c9d68131070a1eca07fd22b0b42454c38084ed0d0a0e3415c837f01fe023c66a40298dc2041c53a8b95189616742d08cf90ba613042798475005208a40d24cd599aa41e268bccd7272e41ca23ad00515162bc45e58bfb2576026c23a4cf98ad217243448b95059600a433e4c4b8b9a1744788856909be2e540148c4b028e41342974c4b8e0219f406d868305720e32014c027002e0094014894b19f201f468b42239e9a3824370822322a648ac27687010b3a1684625867d01fe0e3473986849897023c00b8025011a04c444340ffa45616842ce84ed0cfa08a403b80ff08764ddc6254223820e481c1114563811e024c2b14229869a19f47ef42239fea3cec6f681a1033a396c77c8ca30452006c11152078e323c843444e8b8aee3a2a828c12d020e3d84721894d03f2271a7a6c3af250e3824512905114ea481c7a685f903fa2bb2903cb390dca210c3ca8aeb1d6e2a128cfd287144a41449088a75172a467a7b5c4ed0aee3daa8fdc14d1159203632c880ca3e72244301831b21b10abe27c82aea39b15f486291cca3cb11b40d550f98bb6193487c88eca3c72dec57891e517d9478636c8dce9e631ab47984531929e485c8ee8530a3b30c8c8094a238a6614e451150d987b60f1c86c4e198292472c70c817a90bf0c8c42f4531a2ae0c5a281c50300621ac41ff8530a39f43142bc84f90dbe0524959462189f23c8c76e8620a39b)) (q (ReplayFast.packedGroup 6 0x1bcc607423183c208c238dc5fd0bfe015405d43c5878a0f646de45d38ba61c6c9ba4aab874e1a0244bc6b7112d14c61b185310dba3a4a311c6dd1cd23f2c3114aa98de21bd45324a9b83fa07e451a4a958ae62a0a53fc4f91ac639d253cc1fd03f228ea53ac1f903fa26f2535c2dd26b929660638453235e07c252ac29b09f9294654b81d51395293606d83a7212607c2525c6f1201d28fe1a7910e94632f7c1d3825b231e191a514c5752021286e07e8ecc94331e0c8e28a0d81f6124a504cfef0b0243124e2cf4f1b7126de1d38fd48cf34e3c32686790751262e33391e71b9e1c540e6848292ab092c083467b8bc219ec94d48bd901a351a453c9d50a6e2ba2412c5b5228a42ba406c02f21351d8e5e28a088da3460c5ba4629840e00a22f6c4590c1911061a884408b4b060c738459f8d6e194c0ff904e891f139c3328dd287eb431c68140a38b0a2efa04bc63901461afc04b87630b59028e04b85ad117a16b448282c707ea09648b184571e02028c2f6866909b2374a1fac5ad06a2241422083f5167a1b1c1fa86e510861ea43ca92ed23c607cc77244418af6116485d86a30d42157c68a8ed1038e19ac1d38483091d0f7e92d86d0812f203404b85ad08820fd441292bb0ff1025e2d6880d012e0f7c220c6d70c510f7e1fa8b031df6291422085730ca6214204bc5ad24b2025c1fa859f0b4a2914329844124b2214485f83df0b1619941d79269161920361fa880d114e0fd41b48f831515229e1b48af0901b203404b83f50b5a3e0c3c68a8a904b3e0c52a480d87ea025c2d68af10f1b199c759835e8b4b172c273857f0cce479c2d285a31d660b0c06d46d18d6e206c77e90e703fe41d2272c7bf0f190f7e27383df051215fc75986850916114433e43cd81460f34248444f9dc220342a3421588b203a410a86ad089d0fee12c8cd31c7a3c046e143f5849616b41fa835107f644fc4aa915b10861e542728f0b058e456c42090450b5a1b8459a8b370b8e3b84997865909c6374a272c5ad06a20fec89f82c722b621048228849104a2aac27286d10b8e2ba2368c6e125162bb427186d089cb17ac57b85d711f2139455f865904b2459c79c43fba1761a8c35088a687eb25548ad88430de216b435b83f510364d6c8ad88431042496c4b784fb114e496471a858a87eb456c42187950ca60fd478583fb0b590fd632985ad14620fd492c8a3892ab3c942d6493989f6229e7688e530cb24bd21fad15b10861ea441083f50ff2290447c8a3287eb17ac78985eb1db620fc121817f03061e940fe83f487f71b0c51883fb148e496452645ad8bd618e449c85ad0d8e29ac01445ad92aa24e44538029165a401c2d68e691d7e19941038d7d1ba630fc594801d24761a522d6c1f316621b142c990e1240a2ca452582cd05a2210430d8b13208a2cac2d68cd31b3e2cca4aac955114e00a431b862b040e247426386651735255649c88a7005207cc6fe802903e61fe452582f7165124e631c88a7127248fc01481f306c22aa436386e5108648cc51b8351108241143d482c712aa2b948f38eb922c60a2c55d824305ae2e8c1974955858e2b7456c861b15b645547704939914e00a449c8ad88da3374c32c86d0914f18e4453493985ee081a453c5750ca200a40f985928b3f2acc2cf8efa914b00a40f98ca090771114121864c8b5f3d6c2cb85ae86f30de48f048278bc2387a3e8c84b0a6644223bfc4c113150c3625c830c88831afc37986f515f61104563471ba0663b1a2e9c14923b224e470c91f10ba514462888edd0a1e48c409447178dc22f1c31b900280cf224403341a5828e0692368c62f1691179e27d8fe2861300b418444578bce115a34bce67113d1a4e19c86d08be31adc2f846918d963962347c0ef20d113361cb84cc8cb717647f24629918638b22d7c5791a8a0cda277c9c70ca625321b9c9b7064100a601480a9918a37fc33382c705860b2c3408e3b06e61c5c38d86ab0d3e25542d78fcf01510ac60fe87f881c719f41c640298052038c01082c71aee359c88181d78eb63412071c2b109de075c01482c71aee038c12186290c361c645b88bd303fa3f22314c719179513be15881d7005238243148c1b24820b1c6bb8d6701c6090c04a8b8d17f6186c60781831aa21eac3d788450ece200437486e5034e1a442dd84ee8c530ac4704802906a21d7c5fd45e381d238f422f42b18562075c0148e090dc235dc12185e323da0ca417286290d1e186c32d86511bae472486f468f8e321f42314c6930c36456c42187a90f2a18a48a88d510242286a314c9f31706435c5be45e383ae178c9bf85e30d1e456c42187950ca2075c0148dd723da3c2c1918b128bc71a3c8ad88430f5238240148d671aee090c12991ed064618a46f88f3716ee3b6c59c42b183ae00a415885e30d2e1dfc17b87d19bae2d9a3bfc69703ae1c66328937e8d2f00a40eb82b10bc6382417b8693929a464c5bb45e38dc247b417283288563359c3ad89051aee0b1c4a983530562216c32c86850bc633dc0ba4629814e35044a941d783ae38245848ae50ca218e401486b50aea1a4c581862913c214dc37488431b1a1a3c56346298c722bc42ba86510d2e18a456346978d6a1bd46c6882710a2210c2998efb251a2e4c56b469383ae00a417b8af08d1f00a4314c2c701c517160628d410719) (q (ReplayFast.packedGroup 6 0x379c33e919886bb0a94254897d0e0e19820dec2a506560bbc63c87030aaa455c73d81bd06ba1eec3de8551094e12747b68f7308f2419a2a8c2a505b2197c3028b4d1ffd05ce020921701ae12cc25a845b02e5038e77f8f651ec616f45808a970b3e3062020c34d129e097416c8ebf169a0b943948207242e0d8c864832b05de038c35086a70c82010438183210646455c2a18fc52176154409680290e3a3e7c7138e2b1c5225f43a1859481c70d3416c8dfb242e0d8c32386690ee606340714773869a253c12e82d91d7e2d348e3472985ca4c1c4a7864305ca0eac1a68941242e15543bc82d91bf60d8c39481c70ee51de60638eb308bd1dce1a68941242e155417283ab0bb60b646fd83630e52035c22f8f0d129e190c2e58d308e53176c51880aa8e3b1a0473281fd14851aa68898bfa8d234af451746819cca2a7226bc28509ae3d1a31fc1cd14cd13562ed80ba891b176c12c860309aa0304246455d8d960bcc3d188368aa704840ea8d988a2b0d5423843fb8e3a23b21e5c34d04b20b1c6bb91631e723d3c406804d03ce0b7c84f87751c7a0fec6d7434b804249c218bc6b70d722b4211ccad721aa2d920c5c6e522b61b145e04173a2ae40ec7d240ab812600548c480ab08be031c06b8aaa81570054344918901261af411c855d0aa602ac44f85d900aa387c876866525ad02ae2a9828103e608e42aa855d0696393c15d80150d7a468c0b991f9059624448eb8e0f12021a04375863f062e1acc0bb91d51056331c75486c10ee602ac1e58779031509fe10182010061062e4f089bd0a2a274a0b9c2390aaa1af44888553247607cc11c85550576005404986bd0d221a0413f84b70c7e17f474b91331f56475c33e86eb031605cc0bd812882e705cc663841300c227ec4e189d10d7209d2348c2390aaa25022a9c0150bfe18fc34043738d4e1abc1b993528473176c2ff85db04721c043548d548473462400a80930bfa015440b84b70d52392c33e90dd04724bbc8d191d510560ca46948f8504663f6a11cc093102e12dc33e8fc50d1632a435e8703002a46247258553069643ac35486590bfa015472791f91b12081483e882b047111b6545809b179508e63608901050207cc97791d5065244443b9823908da1a44418872912161de63bc8eb51629242e36888f913c920c68fa8c611c851a4666380aa88db11b45628355156911b6453901f0caa2b6211cc329138e1a449f18005047220c480f91f508da28da418c83114a51dce545901d000a1dcc600929123e9205e00a86808d5316ac25a80930cf9173e2bb855b0b9d0d2e00a86810c7e12dc2fe899b0d12024c3408577096e173c2cd867c802b176c8d0801509da13cc2a793c11f7e38ea00ad1a1069610c4255899b002a1aa491247dfa2761a0a354c34b09e2176c8d084311c1212ac4cd801501261f7c0f188ed17be19fc35481c30a5d1aa635485610e020e323efc431012625449e08fd3029614ba1a5d1a109561af42ed8e091336153c27d801511b2098c35592a9069600ac0f1913903210d2e2ed91a10956266c2a784fb002a23642bc8d4284c71acc83e811712a100562ed8093189600549e08978802b12ac8d0899b0bb632142a78337173e0e740498e09002a1b04355811d1c9e20ac6258ced0ab601540f9843d075e161435e8dd50fbe1a0c32c864312820d2c1a8881704c6290c68e8a44902f098c8db8a4284c70bb43c990450e122a94532826315311a464e689bf137a1a444e047df823a07cc34187df0cb2205c1768793208a1c245f28bd9166614cc667481795ca2b8c56e85331a391f7e08e81f3098211143418659195a0bb491f890b0fbe1f8c82288170e122c3c42e8b02995b1e643c987e3208a242c3849242973f46841ce85db190a153c0498e09002a1b0408e8e4f1056312c0f9843d075e16142228061195a19644a08351196a1ae41768793208a1c245cf81eb14e532d60308ad5159228d435a81ea995b33b43414c859896176c04993c11fa5312e25591a10b56266a621ca8503ee2baa5f1c0210b25231660882171685137626e8aaa8ec71d8c46249a599d632d434048dd883a32d40dd47638c8623722d4c6b91a410f2e74588a71d160f2c4f285a9252200848ad88430f2a1b843b192c90d7a26949f19279059a2aea4d2ce8b079627942d492910ec64b240109301134a1b4497081f317b5269674583cb05ca27923b1c0211bae49c436882e513490f2e74588a717c63a2c0f9921d0f3a1b84177809725924c0435a91a107961d8c90880a925221bc437d8655134a305e19491ec97c70bbc04b92c926022f6e3a680288a3f147c28c907c889f210c42087fd208a113a5e9c49708c641225e3c4790e0505966718165178e34040b18cd8978f059465d8cbe851b094c1464bc58032355a5cdd14f237e02025c6c0c51a4513fe27f851296e3016402f8d2c96db0a6c0948dbd19cd1c7e38f82ec894b3e242528f9096ab008442d4b3d87a60f0459e8468833f067c757819f1b42382a5a6d1dd26560d0a5a4c6df1b7a47ec0184b3d829a29ac72b822096631ab481584fe94d71b7c5354b2d88b24c1a4acc57d09b504de2b7857517f230344ac8bdc8157272c507812d1f3e02ac09b4b29a0423d24589cd1b22d12b7e74b909d1e911d162bd84590e892b1e88f8bde9577176c4794ab38de2) (ReplayFast.packedGroup 6 0x25f41178d1101f23df41498f79037e1fac89487ba845f06d44188f8d093625f406e80c7016e1fac40484cb08c211942358f8b1f0e43fc4cd40b7806625f439a822e80e73e54783805f12fa20c47c6807310c61fac3f380b7100a197405740b792fa44a4a0340739e0e02144188f8d12fa1a3a007c03b1f123e440078f8b01e634444188f8d1f2202dc0398f86816f2f4c3f487d91b0101ce7c583991e0e06d407a8f7d00be20c47c6849b12fa03740398f790d3a4432039c04f01ea03cc68f827d260e0822007c8311f1a126c4be80dd09a23c1c02f88311f1a126c4be87eb0fce44a42a28f35001d00ee7c8807300763e2c05b8dcb0a8b03d42a240b79f2201cc01d8f8b016e344407c85459efa0a6414988351f2902de01d8f8b016e20c47c6849b12fa03742a287310e7220143f894548a8b3c1c019897d045d00ee4188f8d093625f43a387eb0fd21cd43ec873d00763df407a80f91b963c1c6888033045f38347c7403b90623e3463f829705320a4c7c28f951ef21f5c6e5846500763d0c0f185451f0e01541178d1110fe244e3bc8f068a8b39b42a1854500463b2a43fc0c7017e0e6c21980310806422c30992e68faf0aec0798e488e8f25f44188f8d01ba132c2328dcb01ea50347be407390623e347c8849b00e6372c07981bf1a223c1c4188f8d12fa03743dc80590fd61f9c39a800f000201c20dfc97d10623e3406e84d080e720c47c68f91093625f406e808500e639f402d81bf0e8d01ce7838f91036a02144188f8d093625f406e80730e8f1f5c3a387e70a86132c2308465122501ce4be8831017e31fc02c8d1101f224d403b843300e63e3c2e8887f02c6317c95f83f70a4a1474717907d169235d249ac5d1126925f64188f8d1f1e109e2138f9292f338bc4b7c8ab1f15244e8338f8a882310447c9490b885a3e4a455c19d1d96042c659483f833a402476548358c863de2418c0fb1a2203f41178f7c902f16ec7c847bd9d96040480447bb920e190c7c547b982ce3e3a3d1c19d1d951de60d08e2e8ee73c1c688888f02c243a471747438fce36aa383cc590e051aa624182848c8b00847c1459f86f6036a059c5690c8a1aa47fc80970166410c2cf896f0c8a1aa47fc90011e161e644088f5f049648a2376cedb222e20fa354d2110d7a2f9c2b48911128222ac704466183e63822322c6611ff215a4322904301664e5c4b746618ad22504322c66106a20d344b7939b05a22a5491492790f3a213485486448cc30d441a6896f0cc219dc7a94661a7362a5486480b3004207dc9704645a19202ca2cfc3511529115e4fe81211595114e22991d31ded0cc627d8744818303045c78457066226bc2cac2c706a247e448e84b11b8603dc8b0445792a60cc20c7c18f227903061988351018230447e28bfc818303045a9833108ae165461386bd10ca30746958bfc8b2b0cc422b86bd06a203045a989af16162ff47e28c11030615443d590b1123622ec86a8a2b023a07cc56f8f371aee1b5c27c83db078e1bb48ce916c8aa32e8c3dc44ef9fa647e222bcbfd08ae30441988c2106a244fc5f0865109de2c2a22bc457066113be35b80c116a634ec8588f0a86632ff42778be124b22e3c0608b530b3e30845508331183a15442ca459f97fa13bc0f68be08b2b26bc35b86530b2a1e3461345958ae621944298ef3182113be58584ef0aa31bc437a8c2706d22e3a277c6b9154219541988c1d0ae61e5c55080c11d6e2d4a033c5db0af61164280806722090cc65fe8331199a3042198cbfd0afa13bc1988b8e80d701ac3cd44ef869a1d7c5fe4331830615bc0608b531b52309c41f87af00d62ff2060c041171e2c2c35c80c117c20cc45508655229a1bd43cb8331154201045c7931716150cc6198849d864647b2198c041171e2c2c16880c1229a2f84515812122a21e4c3cd91310ece0cc40c18c1108af186c5fe433186621272060c0c106a244fc5fe40c180822e3c585845718422a8496786530182090c817817f030614a460840c180822e3c2778c11092a1e94060845902fe1bac35786a70c96211c1a98ec089df01045c784a98ade091a22bc041171e26bc35e85db161612a497b84ef0c0602d40f9827f1822115c0c1891289df0f545fe44a980820acc5508b8f161607dc254870109de090c817817f0306304422c916a89df2a8458593170f261fec2ed89af1c7203042228c110ade060c2a68bfd09ee1542254c041171e2a8458593170f261fec15985db0d7a26bc25484ef048638e406084451822060c2a68bfd09ee16042a8c1791e52346c73544ef80822e3c0fb86bd205e060c85d8c10895315cc2b78c1d1b6e304224ec1a90136254c550441d929a025c7cf435d906a107212dc035190506f62ad89b082e7075464940e381123a02020d217129e096c12e82d91bf60b941b1834d0e221ca41038041088a190c0b9849d071a19f40c6885f01c60084014913f0b962f9c0de85570d52456c4228e8f14f22fa20dec12d0042081c1ae81bd1c4e40742778b9486bb31f47818e2b0e0606842408dc681c705cc4a7825b242e0d341b180410c860e3442f82d90e22127432282e50e52081c12e824321921c7407181bd11ea04b47cf8e2a81c70aec6388c730e0615a42aa915706ba412c23c80e286bb0ea48338fa4837b0cac177835d037912766fd834d1c22)))) (q (q (ReplayFast.packedGroup 6 0x3740008f93133a07047f786ef014e372c07283f71c9a08343fb87371af2344421989251e0e16fc6c281ee841b037463f853b0a7a16e4014851f1f2103967c680011fde029c6e580e5080a3e3c06e8f8909323c1c2df853b0fea3fea0f7c75b20ce37645eb8bd5004216b20e0c1611fde07047c78f8d00024b440008cff1b96101406e84331a2235e439b87f7037e14ea0e0cf8f1f1a03747c389250872419c7c58463141606fe2df8f0682c300040b081bf1f0e07047c5839703de3f449828f911f1203747c784090daa3c1a0f7c1bf03823e2c2028f87072e03747678fcd1b9600f423383b70f821f1c3e48739120e35e47c484351a2107067c78161000212ac27a81bf124a117c1d49067005a0e4c2878fcd1b963e2420280dd1e0e1b5441f8f90837f0584000850b1a9606fc2028f930382415c25581d90b5623640e1906283b326747c4800101b60e9c1488f950c0e129c77441c1837e10dc68881610002352c7c48f8f00a63e2c06e815f1fb2372a0dfc1610002352c7c48f8f00a603749548b8d1c763e2c7ec8dcb02be01f4688416182c23e2470384771d7e41820b0ce071f1e037424284771b963e2c0b0816302d641620b0c4771f163c1c7c784611cfa05841cc80dd11d21b5448390fb1f221f3c2a184af0b6a421c0e38191a1863b2a0b1c15f1a21058620a8f9282bf105c0aec399093e39dc6bc40dd81ba3c1a09cce17117903760a980010f72344406e8e7d02aa1e3c71740dd8f7234440008f8f02c601e471740b78252012c0ce8dca801f11942654001817e030c00786ab1e0e02dc6e580f31a2200040a981610ee638bc0258b6c800302dc6e580f31a2203d47be80011f223c1c4188f8d12fa04e47bc80dd04fa347a09cc05901120a4c34740dd816e372c0798d1100b203d47be80011f223c1c0da88311f1a16f424d800f0d5e1aac35880dd018a31fc0f7825f12c20cec7658f85010e083205bc0bd1c5e3c1c05b80c3022706742a240bd83423c1a05bc0b71d9602f41178dca817b000400780b711b23b2c783819b1c5e04349e340b790623e340008f910936003c0618117067a06447c2834105b207047bc80b71b9603cc07a8d111efa3c1c6e685bd0ee225940a98772816f003c19e8f85022e030c0c883411ef200047c881c110623e3424d80dd017a3df407c8f071a22016405b941e817b003c08b80c303220d047bc833d1f0a0a740008f91038220c47c680dd057609940898d111e0e16f405e81a103b238bc0a980452355044e4188f8d00023e4424d800f0d5e1aac35880dd18fe01a402c80331f861cec68f8f8b08d6098c7c340bd80023e444188f8d12fa08a201dc1a109c9000600788311f1a00ec7c38001017a34449d387310e721f2488d87f11afe3e242908f8f1cfa430c76581171e0e16fc5e990091f1502f6000803b1f0e25f44188f8d01f203cc0898f7d1b963c1c7c4808508d614847c78e7d0b7e016c0d881a1118238bc7ca80bd26fa1cfa05ec00f0d5620c47c68c7f017a06741328ecb1ef21a4c764400180023c1c0898f890a423e3c0ae8e7c822700ec7c380f3037e372a000c15300763e1c00788311f1a344409c8f890932223c0898f711f1e0c2c4448f850002372a09cc52102bd00ee4188f8d0a32126424b8f891f16148473e803b0c3234440af8f071a220c1c398911b0272430c3de43079a2225f46bc8dcb01ea392201dc8311f1a146424c8f890a4239f47c780dd060e344401d8f07224216fc3b78ec28a333e3c28c83071a2219740b38f06860f003c35586b112fa20c47c680bf01f201247be8f070b7e1a74296839b086636ec6de932921e218143828713060e3e5234ecf0701e6372c00786ab0d620c2c089852125a605ac3bc465d92fa20c47c68d111e0e16fc32e8e7d0a423e2473189b28cbb20c47c68f0700761d5c3f88daa80773c1c0d8897d10623e3406e8139000600ea28ccf071f0a1464688861981f20e3a28cc1b30002372c4be88311f1a0374019803b1f1d00064be88311f1a037407980f51a223df478381b31f1e00ec0008518807716fc0b391a71c19003e0078dcb01ea00ec724451980b238543a14073892e3e2a007cf07007634440198f8f001e25f44188f8d0b7e383439c87f1033a3b2c28c8f870c32118423280728c3325f44188f8d01ba030c0d084cb1c5e125c4b74519807634447c7803312fa383439c87f110623e342df800f01862f4c0d0897889cb22ac717403b9f1e003c4be88311f1a037406180f31b963c1c2df803b1f0e11ac0d0819d1c5e3b2c455803709a33e2c2a1849709ca39b20dec5211cf900ee01d8f8901f2003c4188c7f073610cc99485190c321a1a01dc0f31b963c1c7c7800f10623e342688f87007611842328f8b073a06f43d1403b90623e347838f8f001e3c743f487d901e6372c78381a11c5e030c01d819d0a86151601b8eca89a33c1c0798dcb10623e342358d871e3906fe41880f90d0e017c4188f8d093211ac2a28f8512fa03742688f190b6e06fc26545459e0e03e47be808512fa20c47c680dd052e06cc3a044d190623e34235897d0a8608bc765855b21f63e2a117c19d1e0d06fe3f591291afd01ce4418f8a8077030c0d08dc512f1003e00788311f1a3e442dc8f8e801f3e4401d8f89001e372c783808500be20c47c6897d0d1e01cc4188f8d0936) (ReplayFast.packedGroup 6 0x34446778010806701147954015811e04d402d800f1f1200347c38003000212e40e390090b1e00dc06d8f8b12e2150c148808b025a3c1c0bd81b1008a01f421a8f8d092e03bc95a401180723832007c003001e0034763400f801e372c00880151cf9004609a8001001e372c87983e9001a3e1c00180dd18fe14bc2cb85a106a200dc8328ecb06763e32007c00f0006003404a906c801f3e3c06e8001014e372c0078f8b002239f477381628023003c7c5849f0002029c6e5800d1f0e119c01e83951f1e102400185b701ba3ef40ae90fb0f961f3c68885430f86421c3fb878f0772430c29f8ecb012e042c01b8377032d003e00080a71b960fa40088e7d001e1294783819d270a3b2a008cf8f001a3e1c20480dd1dce34446bc87310f9224ec7c881cb00763c1a007cf8f001a3e1c20480030b6e03747de87cf210e1fdc861853f1d9600a40858db8801b000c007857700663e2400680111f16415c21e85d0801b00cc7c48f8f081e105c0068f8c8067003c28680af27910046000800f2316372c0018f8f0b6e127c1cc80111a2201e473e8f0707da03849ed87ce80230004007918b1b963e3c06e815e801f003c7c680111f123e3c82f8d11082e003c7c6905f1a2235bc6e580dd1af21cdc3fb8f8f000616dc06e853a801f00447c48f8f01ba000424c840f00e61fac3f3873500663e2c03d8dcb1af2344403c8e7d1e0e06c4007407b88fe029a039c0111f123e3c7188f0680673e3c20793b88023014c7c780030b6e037400080331a2210cc03d816b1cfa00447c685d103de14ec3f98df90b2e446c01b8190802300cc688843300a6000403d816b015e4f2400181011b963c1c0088fb31e1e16840894033800600cc7c684e7002302bc9e4850b20c21b6c0298ce51282004434b40338202372c01980af1f1e000c2db80dd00e611842328f8b20ce320c24d85971f2101ce06e8f8f085235e439c87f101be000c2db84cb0936125c7c88f8b201201ca080cf8f01ba35bc7c681011a2203ac214813d0fd61cd46ef8f4322ca3922080c053000210cc03e40af81ba00040808109021639f476581b7015e372c07291350eae1fc409e91f71a2104f66b78f8d0002029c7c780030b6e03ac214800681cb10cc7c9826325b502be0858073845e3b2a006d05f1a21001e230847f00e6132a001c003000e0004006847b014d003612f8007001a344421a800100f214bc0068d111e0e001c12f84351f26372c00184ab080a07640e387a2801b372c006810b1d96097c20280dd1af21cc488d810903810036034800d1b723d02001c003015e372a00ac109278d000e7c9899d0002000c03c801504be10fc6888f871f160e5c003840501ba35e406f84670e62213c75187bf04c217ac2f78f4300a208247838f79033a09942518ecb1efa3e540e182ad10a902be025800d2322000e7c78003008a01447a040039cfa3e2c05780dd04be101400384351f12241c3e7908721863b2c00a8f871e0e06c471f913505de000c072812b88c2119c3ad8dca81cb097c20289070f9e1fdc3e587c3002a3e1c1cb80dd21f60ee42a18097006e14fc0e38816815f39f412f8405001a037405787312236430c10640af9a2203741374015800e097c202800d01ba014c21b84311a223e2400a80af1f1500566888f891f1e03947c9839d09560f9400a931303b102be6b7815d1b95001e7c68f8f037e001a008c99d1f25001e0578f871f1e3e3412f840501ba00047838007086601e47c48e7d093206c400787e71c61003e3e4911b07da004489a40079f1a3c1c077812b1f2202bc7c380531f1e097c20280dd1a22001c6e583411af205ec39c81cb0fe222ac7c58497001d001e0778001014e118423f8f8b092e132c3f587e90e6a1f647068007089904ae7838585015e3e1c029825f080a003406e813d1cfa0d64095852f1d9610cc183c30721850d662c2817b086614ba1a0c00d02561e8a09ecf8d1f1e16e412f8405000201e46888863036a03743f6877112c902be7c78f8d04be101406e800106823e442dc849b1e0e02bc73e80791a224e9c39c87f106164122057c1b501de126c2dc80dd082a02bc2c88543027a3b2c86187570fe20fda09ec0dd02160c2c0c984cb038a1fac6d88f8522420d6409e441581de202c3f683f78616132a1a0cf07075e097c00083411cfa01e441643419f1a3e3c2df80ef04be101418583411d96042c0e3900909a2064a1a0cf8d0616097c7c785bf01de101419ec0dd21861d5c3f884d2867742246bf430b8002118423580a71b950c1e68880dd210e1cdc137cd791b963924131d1651e81097e00686ef1f1e4a2c08e800d0dde3e3c640825f23da4174000890121e63d0c1378dca84bf4aac059907f25420b34869932e84531844688420d99463b2a0b0cd79278e372a072c0dd090a11dc6e5815f1f15003606e81611f1a3e3c072800d03de0834114817b13fd08a60b08f8d037e3e3a106c0e5000218420f7c001083610a47c38d1100a601f2006cf8f02c23e342138f8f02c23e340068f8901ba14847c885b90a761fd4a2d8f06801b3e3c0b08f8d03de13e47c781611f1a103c1f480e51cfa14bc29685850dbe1b5c78385bf001a2b3c5db8b1f06b20b3c2ae41ef837e3e3c0b08f8d081e039406e89ff0a7605ac3fb89b31a2107068618e7c81cb10147c781611f1a)) (q (ReplayFast.packedGroup 6 0x10140038f87007e0e5c23184cb0fd61f141db4007800e3e2401d80e51b95001e20280330076372c0078f8d0b7a03bc00a8f8b00020e6401a8f871b1644a40034035802a3e2c1cc800f00663e342de80ef0942118c26587eb2252362a003c7eb000d00ce01a80151f1600cc7c3800f094206d404580031c5e3e3c05b8d1103363b2c01e85430086455c01b4043802a3e2c04580331f0e003c25081b5006a02dc688839701ba101421a86d51f1100f67c780151f16003c0198f87011612840da8035016e34441cb861f100e1f64095844a806b02c401980351a2200f46888f87001e000c06e8f8f02fa16ec21189ff019627f201ec0031c5e00cc7c3803f001e037420280710e6e1fdc7c785bb0a7500d601a8e7d007a3df40218f79053e19fc7ca4043806a39f401e8f7d000638bc0d082791b9500f6000829705260a647c28f791f2a02443a8403580663e1c0018e2f001e311c01a8d110076372c3c180031c5e040c00a8f8b09420374202843500e63e2201ad0870e6e02c40198f8701ba01e2019c003017a38ba007c0151f16000c7178f911f1e003c24f84971f123e3401980431a2200d470687312236148401e40439f2200547c5800f093e3e2424b8f8d086a148401bc0031c5e05dc6c1809480673e3c001890b1a2200cc01b8f868067011482c400f9f1e003c4858d1101c601ea007c0af1f2a02747c281b31f1e3e4400a8f8b0116000c7178001001e344401a80e701c20a740198e86801f02bc7ca809d1f0a3e440018e2f000203ac02d8043053a3a1c0e3800e80b73e4402f8f8900b606f2075c0ef01da03aa021cf91015e3e5425e809d1f0a06cc00a8f8b0116000c71780010e921c9c01d8dcb011a010c0cd80a51d9609840e380db055a0af47be40eb9efa19fc7c640e180b203c2057c07b01c23e1c7c78f9101d6042c68880af0201042e214810081d702747c282a503663e3c00a8f8b0116000c71780eb1a22016401a80e701e343d470640eb81c23e1c04e8f85054a3e3c7c8800301d63e2402f80f1020335bc7c640f1802a3e2c045800101de16fc71087f1000f001c67f40eb8866148421540e1813a3e1415281b31f1e00547c5808b000638bc05b8d1101c2016c73e81a11b96038c08080151f160e5c0018e2f007e0edc3e087bf0896150c0cd91571d95038600a8f8b01163e3c04e8f8503660a9405b8d11000638bc070809501c710143c140e1802a3e2c0458f8f013a3e140d982a5016e344400183af1f22038c07780e101da3e346e58f7d1f2603ac3e087c91a4e3e2421a8fab1a1e3d0c3018517278503ae00a8f8b072e000c717803f03120edc2f7846105023d0a071c0151f16022c0d982a5016e34441cb80031c5e00fc89587c502560eda05bc0590846039c87a8010813b3e3c7c880151f16000c7178001039a02dc2578a671ef203ac7c3803f072e0274688817d00b2108c07380110e621ccc39a87bf0f860edc2338dcb011a25cc7ca80e3201606bc0d885431d9639f40cc811106ea3dc204ec0031c5e3e440788f95013a0252078cf91039a000405b84af14ce03c2080c4610eb503c600a86590c9503ae0018e2f016e02f66b78094816f3e3c0018e2f01ba3e342df80b704b6344205bcf8f1f1a00047c8803b1b9602344b98f95015e03bc2df80b71f1200547c583991f263bbc89487eb1c6102de000808d12e63e540e680151f1612e406d829105563df407887ef099a20cc7c3865f073610cc7bd40af9f1e000c202840f1b0601147c440958342372a03dc03b1b9501e68c28f9280e722a43ab87d31f7900560018e2f002a01e46e58093000201cc7c884b50ab6071c06d9009032a00ac00c8117014a334c128834f12e60aac44a8f3880e701e46e5844500f63e3403980431f1e16e424d8093000638bc06e80010eb6118423f8f87007e106c04a84cb0fd644a489087c50fea24ec49f83b7077a15047c48e7d0726025c25986eb0a4a36f418c409580f63e340778f0680e73444075807280f701e46e5844508f601ec7c8875b1a2201cc0738f0680f7156c47d40798006244a039cf8f1f16000c7178d11006a037403993e51f1901ce2c28f8f000638bc688803501ba0004255807300f213d420280710e621f2488d893f1cfa01ec6a58f89094a3e4c0ec83f3035a072430387cd1f0a190c14e407b9f1e000c06e8f8712763e2483383371e0e05f42dd8a1080f3000c717847b017a372a039c4e71a22000c03c9057066e01ca03cc5b71f1e000c717803501ba3e1c211864e80e713b42a783dd0bf63d02022c52102ed00f66238e7c8077000c3bc40398d123eac2ff4033800638bc0e380159e0e003e0cd8eca801b4e9c8c68bd280070034001800f1d8e005473e8109001a3e1c7c78ee71a22108c019400f802a39f40068f871f1e000c2db80dd0e6e1fdc7638ee71a22108c29f800d002a39f4001800f1f123b1c29081091b72172c014401581ba00540858ecb00720c1c00a803b000600347838f8d01de3e1c185803902163b2c2db833c80770054086802d00320094015800f1f1231fc664905a807300347c38f8f006f10847c94015801a3e1c7c78001002a10142118228802b04d40068003002a3b2c01b8d11008a3b1c09840379e0e01a40bd80b6806703740b04015802a3e3c0078f89001a3e1c00185b701ba000478385d10066) (q (ReplayFast.packedGroup 6 0x42a02dc9e11056277c08c805a8217118408789d9013a15f44ed810b041e277a087c9e10262043c4e884610226276c35a86e10d8638240f98ed708c2044c4ed86f10ed604d42c489bd13ae07a409e91c080b7042c4ed85db13a204ac04e89d90d861af41ea858114aa3ca4373805b113e4d8450c884113ae411478a8ee10982196420391d70d0904d63b58589026904f632c89df0256042c4ed809d13b21bc435a85010cca277431890d1107239bc42183530b0a394c4e9893712a626f209ac61b13ad04c608c89d1021e04ae085853313b602744ec41199056277c08589db1d322752089c9d30ae217ac378811313b6042c36789de821f20ac4ef410b8dc20464087810b13c10466095811913ad04ae04b80210e2227844a9835310c216244ec82f713a9046630d89d480b7124427d8da700b63b4a08ac57f1109044e4d489dc821f277c04b802122b6210c41089bd021e3d7c4ee410f937a17ac04b802122b6210c02089cf1d22178436e810f0ada27544af8028821f275449c856f13ad0436020809682171c4404b410185fa0ca207ac457198503c699d85fe81df1c041a1834705c23dba052c5dd0c01027607785db013a1af42bf870301e20a0c8b280f50c020f6405240f1813a172c27385db1be615fc448845301e2168406d40f1859603be8d4809c81d715d4074c655105d039e9748a0e813b176c04e80e70bb603a49a0809d112203ac67d818d1436173a075c89101de031c06b84df155503a604e85db133203a479380eb01df462422f40eb8bb6224435e8db719f6063419c8bde81d302742ed80e781d24c1a072c3671bc902762ed85fd0bb617fc07285db01ce165c66685010139039e07186690bb64f0407080e5220e224487c913b20aa1a2427980db26260e32072c5db1c123e9c2fe8f6b227643e2071c7df11d9038699f8898800f001c00040b1a2262a7c0fb8b08813f02c404f40df8e3a31ba019ca75006503766e19138816f1c747b0409f8af611647da87a5092a12b4326864b031e0634356866b074e120c2af809f09ad02c622c857b01621c0c19c916a816315ec35190170abe02c405b82848197015c63b40b18d4615ec2af9017016202de26c84eb19e23a1c34140b1816215ec8cd848a816315ec1a780b70162406c4a0886b058e032c14782870142094474384830d09032e058857b069e1c0c4a0886b203602dc065825104fa1aa2065c2c70d4a0d3c435828b056e02844b9868509b2370a05ecfbb14a902c605b834f0af6156c22880bd0e060d3c35282c71c2236541a48a67014213ac05840bd816e1154228855b01260d3c015801905c2341c708834914ce0b24050828f0af625047a740b78af6158c10a40b1869e0a2c147849304aa2542057c5e1121902762bb855f1ca61a2a04acf9f1ca901ee194805880f3176c07482010406424422e803080e70ebc8d040718646174a02fc6bf1d8e35c427c8fef0786209c8e6405b809647aa022c0450d1213ac437835e80b3085c000404590de1662021d05f007100f603f8b9a806f20ac01b803d17dd00de5f980371506010c3198fe117e1010e5f98e0903e600ec59b87f915d100f65f98097007700f45f980210e222fd48ad884315d21ea43ca803715060b4486a915103e635dc121832f06a608b41919176806f02cc01b8bef0ca607e401d8bf317c6025a01dcae9006e2fbc329803b17ea1bc405990c9006a2cda01bc82b00762fd45f980370042456c421879515d24c5c01ec04116e900de1308037113e3ea402a917b1cd100de5f98b3717e200dc854403b86d21c443338b75166e0b5c01d85db15d24c5c3c99131062500ee3888b3704c2259c3138bf115d2088c91c403790861e5408c40358d720452019c9c903ee276a00ac57f0051003e00a800f000220ac0c380210182182c30488910006382435e8e49046634b469b8033167a19fc22140338dbe0794702907c802b00540a4800f00063924704889114d63974594906f22ca0ad478f4015801e224436f87550639003e7048003080a0784007860507fa26b41778b71002a023c048808d012626746f08d351f6e3fc47f48eed01be4dec24f87cf2252421c4bd8e8d061e3f6c0dc941e802b1af400785d91c1207844d692f708d2227a007ce0903c20bc2001ce09008e4ed400180471bea0a542fe892303c610cc654910b206a069487c400d804a00ac0a04007928e3f9a001d1a1086e47e468d40019e0e000401d8dcb001a3e1c001846119fd000e01d8dcb000e000c02c8f568007003c0198f8d01de00547c584a1036a022c0018e2f006a44ac8bc912d03363b2c0218033001a3e1c7c680ef002a3e2c00784a1036a022c0018e2f01ba0e6c01b8e011cf900de000803b1b9600347c3804f014a0984046811122ae1bac0188e2306560cfc0ed82491ef100d601d8dcb001a3e1c0278007011a003c2c28003000231fc14880351cfa00dc021803d1f2a0a6414f8f7d19563de2021c0331f1a3e2420880151f160e6489480331b163e3201ec39b226612ec36d861301b6147435988e70296043c6dd81e505c500de019800f1f1a16f407780151f161fac8384035800638bc00780331f1a16f407780151f1612842678c8f0fd5003600380330076372c0078f8d0b7a00547c580dd001a3d5a003c00f00663e342de80ef002a3e2c25080031c5e) (ReplayFast.packedGroup 6 0x4346eb89e883b70d4402285eb10ee410c2b483cb13d207f4123865113f64e2c4fe415f813a43240af41d9813a15cc4ff41c9904207f434c413fa3ae104a092c127024a179c6de813e80f3224403c415782ae234a06ecdfb01b9003600c800c838f230c3c641c3920a11020d6c6a70359070683c8bde837f195423941bd813e24ca008c423002106e62f28de8836f0f841c841b3857245d20d6c6a11e61069676792aa8333101479941919aca4a7a0c7c1210ae649b20aec17b02ba20ac4f1809d163e2c9c592832923da048452481f70f0105760bd8b27013a22fc59286c31d2a2c7412588eb1b922c6c592809d00c22c8c0ae86331492195442841898042456a0bdcba502f62d841a6875f031e29b4568817b16c249644598b99062e01845d985710df61e740c48eb0831f24f40bd8b61031b0b1c1a78259031a0b7c79c418d8b2a334a0c4c17b00822d820bdcad1031205ec86a87930f3e43245de8b210a2a092c5dc417b82f62ef48648b2106aa07cc1638d671aee1e0c12191031dbe347c3d583272162246c500418986562ef45dd854900424b848c981f3023a00a47828ba482f7376c53640e381c638220b0d2df1695057e0af816082d7254c7f0815f02c20b1c4b68905234247e4830891d12e640b20b0c91d23f224145c692a912a6199c2ca837e82bf073c8d0415d923a0b1c4828adf1b924c244a985950cce43c20a0c0d1105605840a980bb182d040610b815c817720ac58080bb02022bf402081408203034446883f9105605840a98b0100422b3c29c806f1ad6357205dc82b160200840b0815301a2234436e86771606057c35e8fa90bb2080c100891d23da1964813858525ee02ec080850282bf20ac0af416181a20b1c44c882b16022bfc319816101a20b1c4b6891d23f21964258895310562c0446883531bc6216c581416195fe2764068816102d604c44a98353155e0344121825902321e4445b847082d71274068416181a20d4489f882b25162c0457f863302d62abc0b082171f5905ae068849d13b105867a2877d1aed05761168d0b000104d66b983510cce373c2d991750592262a068c0d110562c02068c16102d62bf404b86d9147a194c0ae8aff0c561b14468866706f20dec4c381f10e2a04641be84b50dea214406880db247e496c1d7813482d705840b1d1bd06d238247278371223d058658186f102ba2bfc3628a3d02c22bf4315865301a221441d780b3247e496c04f858a82c305848d0415d82c62bf404b815d02c72344313889f02c30ebc51e8b030de21ad42ed816115ba38240f9814a82c30f54574414b83d220ec0f541418e221b8457f816100424a3442181410ca6052c51e41418dc205041d7816102321ad46798d8d15e6162c059416195ba194458080210e22255c581415f9602057601086771606456c4218afd021a057475f8fe1040e00a422c83de82bb194c7f08a3c828305043298651147a052c56e414181a22c0209ad0a701ee1242095c5db264e0eac22f80d9018e035c563407980f21232040cd8301024d8c5064119822604ac4158b8702322e0c8f480368233046458b8ac10c720ac2095c11915822e14415812a823300dc56090c9170e046409a8b8302be008448f920522b62e143138b88826b044c8648b8700422b048f49021170a07cc362871e82332b04089891f02322e0c56f90a2823343245c38021023a2b0408981df114a2daa089c0370232198408c8e0902ba2b044158b8716be18f409a8141170a1b1437188430f2a0b9c16681190402080c08986bd123e13520aecac110562e1c5af863d026a044c0a08b850d8a1b8c421879505da057415d90a3022605044c7868d239d057631e86c50dc6210c3ca8a5f24f20b34424877b047a0904108806f0eba27c20a0c82b170e2d7c31e81350dd2210c3ca8ac10232176470481f302261b7417382cd1fba258c1f8411390562e1c5af863d026a046458b86c70dc6210c3ca8112826b04d44158b86826b046435e8b5f123e14e44f881ed09f22dac7048f9b026a3c8c76e850f024a37d41e3827f1c9a297c0f2865523de18f45ca8b88826b04640f685791e7a04d43708b8502562b0209ac1191c1207cc27c86bd123e008436f81492282187447a907d25ee2b0416690d905ce0abc3ce83ff109a28545c24119923e2e0c09a8119170e025c0ae89f1028237dc7dd86bf0b02006c01582db218a05248a0881d065a391c10d830d272105065c18119170e05045af415f908607f479f415d82322e1c5af85391706050604b8637026a2b040a08a5f02970d4489f8036828349c43d38b89108619dc37186c51709046609a8b832192046209acb5f17062dac5608135162e04f61d986510c7607f465c8f0a826b04d45c38b5f17062dac1d98651158218ec0fe85f910521e741768121064a27c209acb6b15821c645c1412b970e18cc58b812b2362297a095cb87162e085c36386331c062e8c9474119962e2b041258b85025604641638f5882630d441638f9723f104ae58b86cd042e4b940fe874b170e04c43d0812b05e504c63ca8f0a82572d7c31a8b17042e0d4c56092e503fa0464116832713e201bc8ae823e82332b0452f89311e15044e560810f8cc24872085cc9d081a325a031c57700c60a82054d261054d016e0fe8a26808b016c02280a900b7275402d89d30232))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1c704825d1a3625448d041e790861ff4043808b03ce088c04e811904520d44388892d1ce224647e28914845322e470488930ffa1e543c280870116021404481f304e60b9c37c86550d36243c2a6932708b22462111c84303ce02740d3c8430f523f1c05d8761010e02140448573034e0cd419981d5059a07be1a9929d008907a604e816a83cf1ea4043808903ce22d48e188b883cf1ea47e38795021e23920dfc14d021a224c7e3888a837715bc46541918d6e44720c3c1cd1989053641588df032222bc0a68085011206ec1a689291f8e1eb43b6866d030d06ee0dd814d0e0615f44ba41bb8d7e25d20c8c14d05ee25d20c3c09d13410536415814d11d226e20a6c187029a20ac46f8983010e022c73885890ffe200c40090b10f6221a47e389290082242436593670e120d4c32c8b111d6e22ba0c3c82b11be26442b9819113721bc404380850d7206ec45781bf0df621643b4878b0fca25d40d48187207906fe45786550ca6257403389a08377186c4ba4191810e02140a6882b11be36d44948fc70f5a1ebc3b687e30ece15cc0d48975023a369c0c386bf0af2423c4574187875e022c04280890cda26840df83d512b9053641589908273191404b412983f2025c0108f830ca6164c2b98140824b0dac5d640cf80a64944067845920ed03f6448827f224a00c2016c02d041502e61cd9250812714bc657852a804b20ac0128009182d02468bf828e804b009479b8fef124a00b474c835110d63a0c15783ad058e3ce43218682805b00bc2f48090804b0d4435f870312a60efc1e784f9187a3fbc1a885790a1a0094013802c804b0d4404990fd04ae008c018814302ea4a1401240938416079c048c2570091023615f838c8033014c00c8128809715f4288402d841626ea004c0b905b60b74004802d0096024c01883a3228204a2025c0b90d5e0b6c16e8009005a13e432680910062012c1cd908d0251012e05c82dd0d5e002427c86bf009617f436f81388097012c05c86af0c9a024401682db05ba00c436f800905b2049440e8ec70c8e199c7a3808d1acd012e05c82dd001204a4016c00900a200b2004c3511f8a002405c80fd0d5e13e41d290671e6e0f4475f9106801303f400480551e6d002607e8009009e3cda024c64921321932004c4f901fa0e9405c8029001205347978351051a0a3c79b9141002e0b6436f84f907a20124025886d0a5a053c17e89430825002605c82d901fa005c16e82db0d5e1b7c1a885791a1a219c6d385a724760024164828e829b1b7c27c9311215503f605c82db05ba0d4407e89bb0062053427e8f2f1ace0b1c79640fd81721abc83c80fc829b0efc79b40fd81720b6c16e80fd21b2082a07ec0b905b613fa07dd2e116d102e647a82c70bb617a41a88f390c821a0a025cbaf00022b545b18553176900b60258d66804b10cc4c4401981f6053436f89890862141465880b9025a1afc286802d029a1b7c4c4801905ba00ac012402d8a0a053416e86df1159009676a832119c21a1a00cc505029a00b400c802500564bdc5a4838506e503ee05c8505005a0064012831b1a6648c435f8581104e188205cc02d004a00ac72680fd21422f1405c8019004a00ac07d40fd8032009401580fd030e29ac7a785fb03dd061e0a68025005600640ac82dd26564a7207ec32301f902e6016801901720c2207ec2dd029a00b400c802b004a393436f8989265a0ff405c40fb8d7a0f1418040f5832203d46b98e791336264a07ac8910cc635cc33e889106f6189c07d80f50d1103ee11091871cfd03d60c38891044607a407e80fb0db21af4114836f24023a9c190851b029a17f430181bb0bba351c79b80f484531abc2fe42239122189c6b981870b621d942014193832611220c8c89106f6198c2418d7310f5023e4ce92ab011d061e4488674801f1b7c35e83fd0322061c2ec92a5001a06e4007846905f60bfc18280c911e614bc44e914484371bc401a420d848e077a082c20d0209083e1f1804f051d083614d812d08064ca427c8d9a820b04140964209a29e011c61f420192e60e320f8c6f91bf9041627c88ce817b1bec0ee879d0209029e86a8118811b02349e380bd014d0676167831f1175023e0468ded011e3be40ce8f3a83df17f435e92f70dbe1c6c1cf803083cb130485e41df905604d64fb81df13e604d407186650c6627d209ac1f1000207bc4258819108607944f581df13e604d44fc86f113ee1ad404e811910ba24dc2c489c113de186c4f641f183be27cc74c89ec83df04d44fc915b13ed07960f289ec83d72af417641e583be07b44f941df826a27e44fb81e5008a49c44e0835113da1afc8be88a513d504d64fb804503be27cc0fe813483d335cc331859e826b07947c189c106a21b5c4398ca113d604d4493870283cb18ac31b89f5223200020f0c0210dc9077e0ef81ed13d9077e38886bd0dae46849018e790ec646f20edc2cd11e90766858810e82bf175c78581fd0c5e3642000c15f008a000450281db02f61c440108041140e27a433092e082bf000419489e3140a076c0bd85db1c124f041258f7f048a280a000c1db02f6176c35e806103b24f048d090c9008a278c12582251406057c10b89c3260e000401a865513f611dc23e91d70d11076e41581db138601144748a07140a18e493841db808a23a450381db140a) (ReplayFast.packedGroup 6 0x27409891ed0d7a254c0e282f91575071648e850100f323a44a98d390d7a0d4438181b3217601e4321856680f3073403c837e837b0d4435e80291ace1c0c24486028373195401a41a3902a246a0acc1ff034503368e291f70c0100e62ff809d1f5608ac01c40c99f32349468c40718afe46d200fc00d1086008435a881b172a1bcc073400f8a6600da006c0210dd2456c006800f0192007c03884c720a50326004801f838e0032007c903001b1c4401086e922b6003c0648009001a007c0e28a23000214dc5db400d8192003c01086e903c21b148ad8405001a307c29b8a2d178226d456f40c9801e002401086e903c21b148ad80c90a6603340068aa30252308a066c17b025229ca064cc1b02522a6200fc9970a66252a006c4f90d7e30dc1fe8cb1037206f4006814f003e033446485b4803f13e47e98fd71d424afa007c0210dd2078436286c122b61b84949929117fe052400783fd196206e48e8801f0d46140418a91450192056403a91ff25e210fc2718fb083cf3fbc01441c79e4a027431441c586460b1470441bf8d7e41f496090b50a250126024917880270124009418b80921c820c4c189037e2a6c9098028831300840c481c5037e062c133805f005106260e281bf11d201840108ad70312210c0f39233038e3afc01484590ade2b320e2cacb02a63ee40c4884308ae3cfa0dfc1bf03e600840e281c70042079c0c5c8e9245a062a0f3c0091469074651a823925c2295a0e3cf830ca62b4a0e2c1bf02a6115c0f988e90042062c4218f3f159506fe2f58e691d7e1994406820704f6123c12982770d0a460434a8e3b1b6e166c35191ad038a0e320dec21d1db106ee6128c1910ca2e2a0d3c6f110e23f0413a41a38ca617ca0b5c70511d2039a0a6c811011104e6482916e821f199c07141018dca210c3ca90d516e5039e073882b1829039e57d81011526039c09c8c0e81cf039c5d88e9917d904065f680e7004a2ec2073c0e71056305431e86e910861e540808c0f15f607f486a810d170104064158c150c7a039c37488430f2a040470481f3243a2bea080ce091056305407381f3021e287c57d810118261b1409091f4821f20ac60a863d01ce1ba4421879515f607cc86a8b81168a0c8c2984101968a17644158c150c7a039c37488430f2a38240f98afb21aa2e049298bec81cf20ac60a863d0a662fb46048f2f1d8e2bec08e83af01ce025c66d80091525039e04e8c0e812b3e7c010841c80f702448d9406385960e3a02dcc2500c63062025c095144e01ec0258a2100b6283c2b880e703be0114328824681cf011407389cb00b6283c04a8a27009628842b886b906d2010451789e70de248dc07440e780b6283c04a8a270ca201ec0258a210ae20114080820c812b176c04a80c101c319940708fa911324b5c02090ec812b012c510805b0bb601ec022816b021e28bc04a8351058e458c14581df048605348174095808a1bc450785711396039c32a8095006a091c4f39253026905ae03d805b008a02b408081df21aa1e4c8988551029b060c50e861b142d043e30286670e22043c4f3407b83e6382403d405b808a053402d8661029b053409a9259142d05360a689cb008a43543cc87930f3a20443fd816b037a116475f80c11ebe019c513416b8dea0cac02289cb0096288435c8a1d0ad6071c3488a170df6194c51381830bb6152c7948445264d05361a8913f142d04061e480410182279c194810080973c94025408b8ca63d7c0608e690cca090c138868480f7289c0fe8044809702745138a0f009628742bb807b0182194402281fd011220a43ce90d5026a0d34020891113ce0ca4637838900b101ee328809d008a39a48d2800103fa0ecc31d8753026a09640208911040e0ca4637404b813a289c5078651008a150c025804103be07f486a8799102202247f680c08097240c51786f1013a01144f386cb059e022c060804b09da353403d404b941e289c00085f109ee012c50b410f86524e1c02c408b93ce283c04e8a27008a469409e8000811318bc904408795c6026c521408588ee1f8468940838ae607442c685c28093020c024814d010e02240428097021a0624388808a810b01240a68085021d020e041814d03e605ac04b81a3134e071c01441a382d60534024915b049618cc0d1416b809205340c4808503fa238c33b81a6810b053402481890042020c4d386770375020e7048049029a020c0428049029a027485481a30bb205ac4ca903f12924a6c0c28671001e3dfa0b5c14d031205aa0ddc6e50d8a068a0d3d205034505ae0a6810fa152092c0d1408b91c640bc49640858c4e42a40d140499086012404587a9021e1afc30d8579010a244411440858f521e140428089037e194c0fc8272821f1ea44b581e7021a0532045c843029a022c1118041012e25aa045c8430f521ff408781f30f2a021c045816b00821c4411481bb0ebe069c48c892d1ce204620b5c14d012e23f490e88d4821f1ea40a6816b044608a404b8711021d08a646a8fc71241043e0a6810f0377053401087a90f0a02140448351037e19b432988e303762e52111c7a903cf24547e388c682d70534086834d029a25ac087d13f005101260f38729108602740b5834d0f2a012489f88c7021e23c2024c5db0d7a24440438085011202b498383ab044601242aa8d928447)) (q (ReplayFast.packedGroup 6 0x1bfc341838d0e260ae40c3405380a6023c03e80010216105c214806909ce3262029c07d0002042c02980e8811f006c344869f00fa1a8c00880010216105c047852d00a710b4029408f80ae1afc35d92ab0a4231540b68c8c80fb30e400d86bd0d7e01f40478c89192a0e6c91780f8811f023c000406980021af435f83dd00d101f664d800108323292008c69f0d46149c00880ff01d201f427380010d7a1afc1ee80d280fb03fc008800100fa034e06f80d280fb0044074801b0d7a1bfc35f83dd090a0e6c699922f04064f3403e8c4918ae068463340f9847608d463d40118d3e1a8c293801b01fe0044645823b194d004607480ff002231ac07f801b04763192008c431003600449d4823b190d004600d8011191208ec65240118b76059c00887370ee203e2097c01b0a0d03fe34f86a301fe14aa085c01b0d06199461d86bd0d76041a07fc0e901fe30e400d8c2f0dfe1aec35f805718560424958906f18520a3c616826d27c60664276800081ff30c40b693c481f306d44b240e980361a2203ec0010d7e003c9d140538dfa1bfc00080df00fa014c02b870680fb1af435f84310e4501a6034807d0215037e2168423192d034e64a808f884a329203ec07d070e30d203ec40b083230ca013c0d7018e137200dc02700fa1a7c069814f0292006c37e86a10d761afc0c28625080214842e6808f0cf9034e03e802700361a7c352831d070a4e4203ec02704220aec35e86bb0d7e01f4191830501a631ac62e80df0096011400688490ef608f40fe8a1281bf1bf437f815b02aa30ec8dd870681a7009c03e830506461af435d802100960b1c103871d18c6316c0ad8155185a46ec626407d804e324401082c70d7a1aec10380de804f092c00dc6a120f2006c01380f90d3e1a8c73081d30a4e35ec33e402f8e3a313200dc07d00361a7c37f86a307160734295401b804e0b1c03e802f0d7a081c00d86fd0d3e1a9437f86bb0d4646ec1c283210a5614b46278e1103a6450c7f98433092618a438e816118ea31da03ec6ff0d76051c0a78329222100be34f86a30b4214aa013c6bd058e081c00d802701fe1af435f8a24804f1af410386bb0e3a30b4636823318f5006e01782a90d3e1a8c66e80f90036009c03e9097044a052486d8dd1024900be8d182a9058e1af434f86bf0d46089411082ef003600ac01780d3060a14ac2969329080a03a40978165278a00cc6318c5b02ae3132074c6bf01a60c1444040d38d7e314c709812e80c31e541669278800320ac074817b01a6025c0988009093a034c07488e902f601840008021260204b422b8e5a8263034c07488e902f60184086800d10861e5401081308003043400688430f2a00840c48001064647b4098ca9b03a101860068845108600840bd86b50ca61e9c03080eb041e2b245658acd013e17b2074c0d30d6a0184098800d108621143ca81a7013a088c98b82291bba03a43948b588453098408780d3001a210c3ca93171c12346c04e8229013e0cc45ad422981a60034421879524f21a6c98b85db04522d94089844f16b908a6069800d10861e5493c869b0bb608a49298bab089e2e82114d253006d088e04e8261001a210c3fe86b500c2050449b8ac90e52382404e8141021e2b5c9938ab9088a11642d28acc834f088c08780d30262003442187950042176c0d38a691c1207cc92981d0834f034c098800d10861e542ed88910d7a49342ff81f305ce0b3438d4131834e04c4111c079146904c60698e0903e6069c2f5810f02621fe403c824b03f1069e069810f034e17ac0988acb03b3176c2ff81f30ff2092c94a41a78bd6043c098809d0bb61ad40308e0903e617f433783af1bba069c0ec87f901d2092c66541a795ae069c56440d384460104111822901a625145d486bf07962212114ca7101a605ec56a8b250ca6057c12580c081a72c9411180d3175e018404e8bb50ad601e45388ad5006a19545ce92591751088e1118a71045201e42a44229844629c40048ba884472d8c1148b250a92043c04e8bb501a6088c5d7422995aa034c5d78229013a03d45da8bc303ee4c5c0c180658f263104032902e84532b540698baf02f6194c0ff84a8844721945e140d395aa088c5388061045202745da857304562c9416780d3013e2e7432a907f023a0cdc5d440d384562c94114809d176a15cc1118a710d7201840698b9d0caa1e5c167927914e1034e1158b250452034c3c988bb243a04746d98ba881a72d8c1158b252262034c3768bc2845708a404e8bb50ae61ae41118a7101ea07dc1158b63048e19540338b9c8457088c5388061013e253c4978b9c8453088c538817b03fe194c0308ba909f615e441185f7045215cc2ba878716c62ed45ce90d509ce1e64408808a845301041118a7102f607fc0308b250a92027c5ce8575243a1e740c842238c362ea210ed12f216e3e0c856410f8cce058c48b810e816f081c05b420f8de6256a106c0770651073e2ab81ce840748bc10741f98c6618f453741e9a34211dc98341e1801a3bc20e7c0a70281071e5e38684838b43545bd407983d224148f6924d00f20d4404e86bd1c12080c2ed87032342073c2c1935916620c0a0d9cd6f1acd05763c18d66826305745534079858e0d4448286bd21761c0c4a981b30262397465484ef123a142410c836d00f104c635e83512176) (q (ReplayFast.packedGroup 6 0x1dfc770407f8002014c03180710b02025c5a380738c7a0fd2038c0370016003c474809717f60d4459c80712176006a038ce45108241145d3406380160d44381801503e60bdc02980970dc22ce44aa87f880a7000400580971562018c4748b090c7a01c4314857f1222014c5614071812e0bdc575406391d22c2431e915b108241140a0853300c60b1c2e3801b0c362baa031c8e9161218f4314805315864964575405391f22c148ad88430f5223fc0298eda805f025c3e8800c8037006c03f802f00e6018c006884511d2039c6ad86f100e22a340758bcd010a210c3ca9317006e496408c407f810a01c40398063005e23a4073809d008201fc00688430f2a0d2c98b8b7c810b01c400d802f00e6018c00688e901ce1bc44228d5b028228ec0758f2515b501c60478071010a002c08a4085805e01c403980631ad200a2038c07300c623a4073802f004202540388099005207cc65080fa80e30254038808f010a16144bf8be88133484c0474095811e01e41638af5235201cc03188e9005e41cc56d8651003d01c60398063011e01c401481f311d2039c361802f00420bdc080408f803600bc039800900750216039806311d2039c017802111ed01fe5478dd714b9006e042802f008216dc039806311d201fc0148a291bde007c095801a80ff023c042807f005e0104039806311d2039c01082b30b0201f404c834b012a2df204cc07300c623a4073802f0042297404ad0c7232501f6448807c811f021403f802f008201cc03188e901ce1b0c010810103ee2a02042c07f005e0104039806311d2039c3618021001204040f981bd03fa2fa203fc02f0b6e01cc031807f15ea04a451d800915cd01fe0398063119a00bc020800d11d2039c37888451ab601e451d80eb15b60acc573807d8636176c27c858102f239aa039d0c9005d018e031807305ee2faa039c07d181a2be40398b7f05a23e84031835100fe012c054865117a244fc5f5407f80c61274017407d80f2018a039c06305ca00ba031c02f008226140178b7f00fa303407a809d24c2301c073807301822a4457c85db03ee4c5c12387990f2613843bd90451e1a0acc0008e1b0c1e18d4025806305760b0c165931b04222e5c412867d09060e9c25f40638bb602744cc806306a6049438786591d65018e4c785db0646000403180cd149a0e9c6f980851ded01f603980c115222be432981ff21aa05343cc4073805e010431140538cb202ba017c82b005e014c5f540598c760002029c02f00a6025c5f4402f80a600bc02c8097168201fc601807304960fba039c8e901ce1fe48ad807d03e6210c0148d770f524964121807280ff00bc02c8053012e2d0403f87f903e63c94014407f92d2092c0008631181501f654788e901ce1b0c55987f922b63aac421801b04d21ea492c80739db62df202cc053005e20ac5a18c0d00b2002c1a88c0d130a3c2c3ce82f724c21c0c1e5913f1f4206445e8405990562d0c54881ff00b248743cc88110eda01cc4b4800080e707fc09e8bd109ce022a02cc82b15222d0c930865302d601ca029c02f1056014c5a1807900fa01fc0b1925907aa258c0738b7f01821b2c1aa8cfd227e180c4628059070207cc423819d03363c2203fc82b17d501f6415809d24c22d0c03c8a9109c2058c039d1150069014e017882b1ab623a40738073005207cc03c809d00fa014c3fc8eb51d32092c00086310a663012029c09d167e293c0298b2a80fb002c04e80790052160c4888099025501ce0178f0d0bb619bc0ec8b34805f20ac57c809715ea356c556802f15cd01a68d0847d260d015e31e8000805f02740a08079147623a4073802f15b6014e0298e990001014e37884c500e621c2017c8e901ce49644b18abf11f22bda00dcbcf0a46194c53b401180f2438a005c05300221bfc097802f0d7a081c0238cdf0d46006c0488fa30d3e14ac008812f0dfe00bc35e8207008e337c0f19197003602447d180f31c2e002c03e869f0d4a25cc19080de805f00bc02b8ca5003601a4644823718ed01a602b802f8d7e01fc096801b0dfe023c14780690d7a1aec017408f80fe453c008407f825e004400d86fd0dfe05c46268c51046e1c1a03ec01100361bfc03f907b00f901fe7a5801080fb00443c18011025e01f40b8806900fe023c06580690d7a1aec38e408f80363134628826d000901fe35d86bf151101f6034812f0022006c35e86ff0d761afc03f8d83051e3e7c03e802e80d31afc474865900d2161404780d3204e4074034809501be0c8c09740df802201dc00d86ff1e2e0802069c09500d204bc008801b0dfe1aec4ce8021041a080204ac08f00d2161447486590d7a015c04a8d1d0cca1c5a04ac08f00ae3292047c12f00221bf437f808f000202540b887070d7a1afc31b86310cca2fda04ac0110dfa01fc0408028811f01a409786fd0dfe01f462b8095011e1c1c0e580110d7626740109393041a19ea047c095025e01f462b86a3011e32c49c9409580d2004400d86ff00ee023c4ce8200811f04bc03e86fd0dfe1c1a034c0110d3e1a8c03490f701d101f600886bf02e204b2034c069000201f435f800f193e31a401b407d8d7e0004007812f00221a7c3518d2f00fa05bc295407d8d7a1aec35f8ca5012a315a034c6fd0b99014e00d86828023014c07484ed09e20044257801b0dfa) (ReplayFast.packedGroup 6 0x18a4144805f1e1e007a00ac0b103fa04342f580970c5202c4789800d10861ea451c85ed0036060c00a8e690bc2090c0ed8334802b025c00a85eb0c52043451c85ed00363fbc058800d1096206442187951fe600042f59141239a29d407a81ce816304342f580970c52081c0068843104200840588a3301f61ab42ea85f5075e28e42c5810b1aa503ee08680b1146617ac04b8629040e005401080ff127203ec085c01b22923b1207fc0b1147103ee086888d0566025c6af83d70f6902c608685eb012e18a400688430f2a008486a8f3f03920ebc08e8d5f14b5005604b800d10861e5447485eb002a043453280b121aa291200ac129012e008400688430f4e194c3c2882111d217ac10380b10c5200544c085f909ce2c341d78493252e39a2079c44501d7157c00d401f8042087400f40e99ab22822066c6f1029502de4e28028814723a468b801e810323a45fd8bf70c6623e43fc8b77031a310a035c0a30035016e5fc805b0036186c0358a9c80b72c1c074805b1716012c09080b705a223a461286f10ade41fa035c261160e081c34080e900b62e2c025812122a242c4035857d016e1ae44748c250de220bc075813717ba0004066806f01023302074c05b171603cc00d818301d22a74035897f0ab215f48a98f2500022f741ad809b1b4603ec2108da481f74dd42608cb7135503ce0748a9d00d64dd42608b070d72016c4748c250de2249430683af08ee21c45ee40e980d6016c5c58b0705a223a461289a306a20f9c1918b4f1e5e0d5408e88db05d2060c3c98ef3003502de0358bf905ee01ac7928a7a80d7016c5c58b07183201ac02580b70aa6006c30d8bf8816f2c1c035804b00b62e2c8ac812122e203fc53d406b80d62d3c474805b0376006c2808b8b184a0d543658b0717f215e419b811d01f501ae035832301d2041c8f680b681d303a44d18bf90af2037a074c3230dbe016c5c5801b1ca2060c5fc84f9001206fc3408eba80d701ac0a480f307fa3d5407440f380d60c8c0a481ad01d3268c5fc84f9228230f423a88f480d723a402d8b8b160e30945a786cb06aa06ec00d806b0182085c0ce811d066e2fe2035c05b171623a46128b4f06aa2c1c1688501244e1cac658405b821623a461286f1003603a40258b070ade016c60c811517f201ac012800900022d3c0d180f480b703a40258b070242006c2b788e9184a1bc402d92a100822d3a074c34d11d2046c079807f01d2160a08dc34d00fe15f45fc411582424a849358b4f24e649b2085c87517f103360258fef000223bc03782f70d02081c6848329019a3c3c00d40cd8082150c5c59149030633a2035d25914f5016e5138bf90afa016c035808f171501ae00d81210df245440c1806a80b72fe42db8a270242016c0668b8b22a21e4c77985af169d03362bb80cd013e29ea080c57f011d03fe168812105d21e6c3b38c190aa6063c00d817f0a5103ee46d915102fe1e4c397856081f31bc413540f381e6309493186f1153a217c92c8b07169e29ec01a40f3803600245a780f3037503d629a83a081e70d444d183cb00fd03a692c8bf881730034008404f83fa000431d83b30bd6013c000863b03fa0ecc7b4905f036603a2027c4611ed20f749188ce50172185402783372552064a074c1fd000218ec2f58207000233d47bb40e7844e10ec000400b8016071a06fc00b14fd0366005811a81a7002c6db40cf8016412a066c00b1109032e0058d6c818b002c97b40bf80164a9a057c00b11e502a60058dd48133002c97340958016475a047c00b12210216005907c80ff002c381407380161aca038c5a92542390200bc00d10861e540388323002e01cc03f81f3008e449c86a80c50186256404281df0a6e0462042c94f004a45ea03fc1e700e701fc5ed8073064601c40f991d5010a0d8c6f24085801a210c3ca81ea80ff01cc191914f00fe011c10591d51ac2078c8a9894f0da101fe0398323229e1b8403f8041026901fe03f802880e70c8c038800d10861e5486a915103e600a43a6807280ff14dc01b8015226e093a039c1fd125501c60068843104201c4191804480e3054c29b914f028225a48d2809d15d62bb47af8a390412359a00bc017017e442a031d0ed0ce6440c10f8205018a4032021c57b0035004602980790496002c02991a10022176c000910703d21a240218069027d004602980631c1200448d0805280c7014c0318e090016058c04e85db23424c1c33780f1015645ec87c857907062444878930880c701e4029405781b22962029c05300c613ec46480570af63c8c70383c3019d018e029800100c63a2c007406380a6025c02b88e900c601c404f8b77131a2fea038c58500c6014c04b805711d2027c0388bbf16ee084c5fd40718dc22552031c0971671014e00088e9012e014c0318bfb001e00dc00d85891e2a079468e40639e4a015a029c0571e4a015c2c0805300023c8c08e801b012e23a492c80630a66046460d899f0306236a031d259023a025c4748ccf16a2228c58c40578c52014c04b800100c601c401481f300e614cc5a380570ff101ce01481f311d2025c0398eb516a101ce01481f3012e39144218795243a2d1c5978b39098a186c78a801a80e323a404b806300a60004038858100fe01cc5a8407f800201fc0318071010a186c00d40858a66391442090451e2a)))) (q (q (ReplayFast.packedGroup 6 0x22c2013c00317c900860018b56803f000c600401780062dba00ac00314c5003e0018b78801b000c587400b8006290a002c3531c6d000e00780150006003402980251672002c1a8886b01020012006c00306a221ac0028015001a002436f88430f2a009c00b8029016e07cc7a7880d05da253400f807501961404016401780060d444358017001a212c40c800911d20d4400a8441019e006c5fd92c9006e0e845094017804e003442187950006002401082ef06a20524809802f003e005c23084051cb60eec74e8f3b10ae040c0d8874f00664054219847f204a0a8c81840338f86005401f83bc805f000c4358005002a047407d915105d20b3451f8b76804f000c004800b004e4064699830927aa0282013c0030012009c01781490dc2008400a9213220205d43c183ba805f00040108015025a25346df8e5a804f002c001800906a200a41ee880d0142004e3c18fab00f500160018015000a003c009401f829205d2009c00915d500462c4806a800b0054002800f11d22c22007c079000500160018079000a00a49db8003001600545828ab111f206345614005800601e400a800e800700540018005040e00a4009800f801e0042009c005040e00a4001801511ae00344258819002600044508b09004e006c78784590af6027c3ee850101a245ac2c287450a66007c08b90b903dd009e00a8003000a235c005801311422c24000800d109620641038029004e034429983a115d628240224027802a000c00288d7040e00a402f8aea8027000c00a8005040e00a4007cfef15d50016704800f0026010400790e5000a000c087800b013a0784420904501a2009c03e8af0804f4c9c22c801b1dc219641fd4013a1ca004c051800f0bb6224401392530255009e00790e50bb6224491d80a88027003c2ed88911e1a17f43aa80f122f602bc87c400f8006176c0058231000a043c04e81e11086034435a804701e24c1c8bd80ab11da0d4c32c885b156e2c345728a45042e00ea002c0030016005435a80210c662c145208e090bb6043c02391a103e62c340178ae08007002c00a8003040e001400781f7004e207c0094027802a1b84096894d05da38943ce8329109a0032009c00f03ee00144748003002a002c0f087f910861e54176811d01622ce2007c0050006005454240058006081c014800b002a3fbc02980b910861e54002800f14c2454486a8121141200ca007c20724b200a2002c003040e00a47f780b910861e54029801503ee4c5c93c82ed059a496409080e913e5000e009800f03ee176c087809d0006011c00688430f2a0b9c02e869b059a019c47a801b089e0712001c013112200a409590e51a36000c74c923b1cd60042001c02912022244009812b264e116c90f810f001e07dc2ed80270022000c05580e306a643c432c866b23be01243c990450e1605d480e846d0009012690e90d51629009e00680af00c2210a009c8910e52011c0088ca9004e4c1c6e180aa801f003c01481f311d2176c4488013009200442fe8ca9004e0f4c98380ab22f60d4c6e188ed0cb201b43c990450e162a2a036d21d21aa291a024c00d0082210c3ca90d514b5004e007802900163a640fc8072801f011c02082b300fa23a40238041155200344228f0d0002027404b8461002a1ad4059882f0e4a195c059800f001a212c40c88490faa210c3ca800b006e047c543889b1516296c261801f01064b840fd835703ea004c02483eb099201b421740a39f024682039c1f30016043c0f088430f2a0b9c16685db1d3223d4008403b88c202b449b809b1889002e00580a32232014a005c03b058e01cc75f803b0cca0d44005403b80760b64311407381463f84314403b814e17846d680af0dba01cc27b80bb1e4a1b8401d40bb8bc2006c474800d014600542278bfa814f178405780bf0dba01cc05385e30cf200a489d8ebf21260ea2053c6290147178407040a191ba000204bc021008d01ae3ee801a80bb029c05d40479e1a0042017c3af0199005604b8129012e00bc014801506a200344218795005e17ac0f980470ca2017406980a280bb0034421879503e6008402383610dc2225c01d4047805e2b6408690d516cd00be00a8351002a033c017880f01fd00be0678015012e17ac08d8f4f025e006c0cb802f04fa09dc3bb8047012e17ac07a811b1c2e01ac00a800d108600840f9810b0f2a07c440687fd0dc201749918ebf0012111408a405d8216000404b802101ea00344218deb075e3cfc08e883c805f042c0008015012e17ac07a811b1e9e0034421802103e63cfc6f583af025e1e5486a80cf022614cc0f8880d076a0ec442588190ffa1184734919505ce1a6c16a82d3014203540619187238a03243db805d005e17040c585870fb611340cd854c814339a440691951c2e04c479c828b22ce02841d3413180023eac1608483044d04be1a782d9013e09648fe41298012005208dc01506a20b1c6b3807f090e1a2207dc3cd042a116407d813b20ed045601d82e70d360b342a6854702fe3bd40e2410b89c647e400a40ff8af63a7c22040fb84ae125207ac097002a484c05d8351001a210482282c7038644fc00d80f5003e171c1a988a7064608b207ac8e915e102c619191ca80d70dec36c898a803f0034420904500422d5486690cf0cb201aa00ac09711d217ac00a86530252) (ReplayFast.packedGroup 6 0x132005c00900021c04286800b0022180405286af0d4e177c2ec801502463934082401580020d149a482ae8023002c084850d0e02000402885fd0d5e4e546fa400b80121874005400d800213e436d8e5f013200f2005c50d0bf9002674c9119105623a405880011fde00940398003015e018400480210de2011c7528070801302bc00185d71fde01cc474800d0c5e292a002c0af2105000600280010dbe002427c91f3010a0812002c00107b64682000c82b00121b7c27c81bf0002028427c80050dbe002c0208e33016e1bac05c8fa5022e031419080d50c2e0362005c36306da02e2002c0010b020024002844726ee3cda002c009015e00042c0800900e6000c05086f30afa15a4002800b0b523a9402340058006001490b803f0232014c6e080110646012a008c1d502420174859921a800b01cc0c18d8f048e021a000cf2300023b3c19280188003005c03080051e4600647638017034a012c04788e900f601840048003023a13e400a9233104600443ac8813028205cc0ea800102d10056030811d001602a400a8d9922e201cc02b8059016a3b2405191da800b023c474807b00063c8c00484f91d9e20740a49141024e0c8c2c2839b000a208c0148090800b23a403d86d300be0034002803a802f023c474807b00063c8c7678019172602c42eb83af00123fbc039806100b5004603080030ca623a4369801d008a003407c8011002d0116474807b00e900760018653028204640ff8076802f23a403d80030ca61b4c00b800d008a15c400e8faf1d0a1f8c2c2858901e611ba00bc8e900f6000c32981ff104615c400b80778ea6188c083403b80fa214c82288370e1a00ec3648623016100860af8020806300c412e8d3f0c9a12dc6a4406d813e023a02ecebd00a606aa02cc0b50181014e00a809b002d00ae65b882b00da32dc02c882b00ba018408e84e9019a033c029817500ee0324041834d01a2007c37880cb09b60d94046802a819732dc08e805910560174066805302ea01dc06480830b3a032a068c6d70b46378c74480da819348ac02c405380b248ac415801301a6172402c80d102de0324029408381a6027c65b882b019e00bc019800f0306020c05e884706aa0202069d15300b10346066805909d232dc415805d023a05dc0be875b0f6604447b78f1b036d033e02c84e9023a0c8c42f817702fa1bac3ad8d96819b04740668323028a05da066ccb700b220ac066800f0dea13a403080830055033602c882b196e13a4024885f01ca00bc15d8013006600b405e8eb70f1234f2065c0db069a0d9494c80ee80a7072c0a9811d0b6e14840a18f6f110e32f40cf8d9d00a61fdc4d940c989d204748a18f21088e05d42e8852101cd020e2638059996e0324415809d0026000c057802d040e194c02c8f2507ba020c2fc8f5d10520c8c3ce802f243a00ca064ccb7105601b205ec033014f07dc01640478d6e02f2013c045008e009c3788158805700cc017802d0372012200dc0b500863fac00d80eb005649ba03cc0c91122176c07885fd078236ec2ff8079260e45ec0538ca901b9032603c85db0bfa03c42ff9307040a02d470e80c38142023a060c09701d5014e20280528003107c00040bf8a86160a05dc5430b6902e62a18194816f150c0cb401b8aca006a05ac4590035029e22d801a814716ac00d40a18af2006a04fc5770035025e280801a80fb004c0058655008a194c00188e9001a2cb4034808f003600fc009800b0ca619540018045013a0acc0a08865007601f401940118b0a0042048c0df21890206474801e80eb208c001406180ce018403a8ccd014501d60308f0f0ade006a033c07500c23c3c04040618122019c03080b307aa02d2048c06100ce027c00180610166019c37c8097014e3fbc000863b03fa448c3a9406f8766000202dc0af03b901361ae8000807b02141714023802602ba00ec4c50001004e1a8801301a6006c02a804d000201e400182c723f224748d4920b09be13cc04183dd071a008c31f86430cca02c4316872c8027004c0268079007a24140c68351058e47b49848dff06461712009c04d00260d441638079003a1a2402d8d67101a01fc23c8ebf0141016e1a8848700fd007602a804d06a20b1c03c8203003a30fc6b7868880270d4403c801302b900f602a804d00020d4402592ab007a01b4096806f19a1015600483510ebe0b1c3448351120a0b1c03c805b01ee359c0488c3f10f2203402a82af0651016e163804d06a2254c474805b24b24c2202dcff721e244fc27a404d92a63f84654804d04a602dc06b8905024a1df402d8d6706a201fc16391f9090e075a02dc13900b502de48289b680b7009403c8fe106a201fc2b481f3058e01347ac80b104b2000c03d85d70c5e403c3288048809b32a41a8807f120a0b1c03c828b050e086402684811e9e1dd2001c00300b5021e00180868117000c045404b8006012a058c003018102be001871c815b000c8a340a980062942053c0032491028e0019172812f000c7b34083800641aa040c00321dd01ee0018b9080eb000c9064073800629ea036c0031f3d01ae00186f680cf000c93040618006491a02fc00311c10176001897680a7000c29f404980062f22023c00314f901160018ae2807f000c562403b80062ad2019c00315dd00be0018b3a805b000c54440298006)) (q (ReplayFast.packedGroup 4 0xe4417a832902a60932003c00700020024039808f017e01e2004c00100c200144748041005e00b410d801e800f00140008041005e001c1a6807f00861bcc03080350059001e1a6807f000200b43298069000500160198001800220ac004800712aa20ac0098007040e20ac0038013015e002c2608f61000a160404a8688801700144158581001a001c0018e071e460ebc23b811d11d2004c92c8ebf016200442eb831100f90016415800700aa23a4005800300120184002806f004d001603088e90006001437980c300f50046415807b00c2001c0028002801b20ac0038f7500aa02ba005c007105601540394007a342001c79180091dc63cbc9ac83db01420004415800b001a17ec01c81750012001c797935907b63c8c050800110563b8c005800d0bf61c040a1814700223524448803101fa4c9a008d3590bf60f6c063908503c60702006c8e91f5217fc4d285df0cb618748af9085028e02ea005c00b1f524d8c19493891e81002e2fd80390096004c1948701198e346c8888150800f20ac704800700262c4a003c09d11d238240058ecf0bf607b40288009000213e404780630072001c34493091c924aa406390f102da04cc05591db0125001e415800903da002c7678e09011e17ec01c80510002018c1e3800d012a02c44d280070cfe) (q (ReplayFast.packedGroup 3 0x19c019800303e6408c47480070012004c00240038066004c0538003002600140598007048e003a001c09d004600cc003809d0006004c016802b24361e64408808901621db48d2808b009e139c024400980f61bec3ce8008800f004c00386550059001e0248013000e000c329802c800f004c0028007000a003c040800500fa027401b80bd0306019400440078bb6001a004d0d5001d001e04b801a800b001c080800700820014000834d00da012404e88e9000200b40008009059e00ba004c00303fe00ac2db806100020bac00f802f015a1e643c9879b0d961db43cf876710fa34f40d581a9057606bc076806b0302) (ReplayFast.packedGroup 0 0x82b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34751 : (runProg 6 (evenMask 217) (s34751,get4 s34751 0) p34751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h42 h64 h78 h80 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7789 u116 116),(R u1 Z4 1)⟩,⟨Z897,Z4843,Z897,Z897⟩,⟨(R u107 Z1808 107),(R Z5788 u42 42),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2611 u118 118),(R Z7058 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z192 u84 84),Z4022,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1114,(R Z5269 u42 42),Z1114,Z1114⟩,⟨Z1959,(R Z6411 u28 28),Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7232,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨Z1373,(R Z5401 u90 90),Z1373,Z1373⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6789 u80 80) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7405 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4631,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1633 96),Z5565,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2391 126),Z6900,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,Z7582,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7825 u116 116),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z4887,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R Z2660 u116 116),(R (R Z7078 u80 80) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z289,Z4226,Z289,Z289⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z6682 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z7294 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4399,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨(R u107 Z2233 107),Z6832,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R Z7454 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z663 14),Z4687,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1695 65),(R Z5664 u42 42),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2434 107),Z6927,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R Z7616 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5203 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6042 u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u117 Z2758 117),(R (R Z7133 u28 28) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4270 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R Z5333 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨Z3018,Z7314,Z3018,Z3018⟩⟩,⟨⟨Z522,Z4495,Z522,Z522⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨(R Z2268 u42 42),(R Z6861 u116 116),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4770,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨(R Z2475 u64 64),(R Z6949 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3632,(R (R Z7683 u108 108) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z1924,Z6245,Z1924,Z1924⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7178 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4308 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5368 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,⟨Z3071,(R Z7349 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4558 u42 42),Z557,Z557⟩,⟨Z1579,Z5526,Z1579,Z1579⟩,⟨(R Z2344 u125 125),Z6884,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,(R (R Z7529 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R Z4798 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,(R Z7743 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,Z7800,(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z4849 u42 42),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z5822,Z1820,Z1820⟩,⟨Z2620,Z7062,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5275 u42 42),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1968,(R Z6518 u108 108),Z1968,Z1968⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7251 u28 28),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4363,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R Z5407 u90 90),Z1377,Z1377⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),(R Z7414 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z625,Z4650,Z625,Z625⟩,⟨(R (R u96 Z1654 96) u128 128),Z5571,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2404,Z6911,Z2404,Z2404⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R Z7832 u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z4893,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1836,Z5954,Z1836,Z1836⟩,⟨Z2665,Z7092,Z2665,Z2665⟩⟩,⟨⟨Z296,Z4234,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5316 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7299 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4415,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5454 u42 42),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6839 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3328,(R Z7468 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4692,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1703 65),(R Z5670 u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2439 107),(R Z6933 u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3591,(R Z7621 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5210,Z1044,Z1044⟩,⟨Z1876,(R Z6086 u108 108),Z1876,Z1876⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7154 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4276 u42 42) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5352 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2048,Z6740,Z2048,Z2048⟩,⟨(R u57 Z3029 57),Z7321,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4511,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1498 u125 125),Z5489,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,(R Z6867 u116 116),Z2318,Z2318⟩,⟨Z3388,Z7495,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),Z4778,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R Z5715 u42 42),Z1749,Z1749⟩,⟨Z2482,Z6959,Z2482,Z2482⟩,⟨Z3642,Z7699,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1083,(R Z5248 u42 42),Z1083,Z1083⟩,⟨Z1934,(R Z6338 u80 80),Z1934,Z1934⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7184 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5375 u42 42) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2071,Z6765,Z2071,Z2071⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7358 u28 28) u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4566 u42 42),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1583 96),Z5534,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2348,Z6888,Z2348,Z2348⟩,⟨Z3458,(R Z7544 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),Z4814,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5762 u42 42),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7020 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3690,(R (R Z7752 u28 28) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z7810 u116 116),(R u1 Z16 1)⟩,⟨Z917,(R Z4861 u42 42),Z917,Z917⟩,⟨Z1824,Z5830,Z1824,Z1824⟩,⟨Z2637,(R Z7069 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R Z1975 u118 118),(R (R Z6562 u28 28) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),(R Z7263 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5419,Z1385,Z1385⟩,⟨(R Z2185 u108 108),(R Z6808 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3254,(R Z7437 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R Z646 u78 78),Z4667,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5586,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2423 u43 43),Z6919,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R (R Z7838 u108 108) u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z977 20),(R Z5193 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1845,(R Z5990 u28 28),Z1845,Z1845⟩,⟨Z2674,Z7101,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),Z4248,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5321 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6719,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R (R Z7303 u80 80) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4474 u42 42),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5459,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6843 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R (R Z7475 u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4706,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,Z5686,Z1715,Z1715⟩,⟨(R u107 Z2444 107),(R Z6938 u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3596,Z7637,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5216,Z1051,Z1051⟩,⟨Z1899,Z6126,Z1899,Z1899⟩,⟨(R u62 Z2789 62),(R Z7161 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4288 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5357 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u56 56),(R Z6744 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7330 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z540,Z4526,Z540,Z540⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5498,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2325,Z6871,Z2325,Z2325⟩,⟨Z3425,Z7506,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z762 14),(R Z4787 u90 90),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1753,Z5730,Z1753,Z1753⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6969 u116 116),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3649,(R Z7721 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3992,Z163,Z163⟩,⟨(R Z1098 u30 30),Z5256,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1946,Z6366,Z1946,Z1946⟩,⟨(R u120 Z2858 120),(R Z7196 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4331 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5381 u42 42) u90 90),Z1358,Z1358⟩,⟨(R u120 Z2075 120),Z6772,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7375 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z586,(R Z4571 u42 42),Z586,Z586⟩,⟨(R u96 Z1588 96),Z5541,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 Z2362 62),Z6892,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7555 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),Z4819,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),(R Z5769 u42 42),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2581,(R Z7038 u80 80),Z2581,Z2581⟩,⟨Z3696,(R (R Z7757 u28 28) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7819 u108 108),(R u65 Z21 65)⟩,⟨Z943,(R Z4867 u42 42),Z943,Z943⟩,⟨Z1828,Z5841,Z1828,Z1828⟩,⟨Z2656,(R Z7074 u80 80),Z2656,Z2656⟩⟩,⟨⟨Z266,Z4212,Z266,Z266⟩,⟨(R u7 Z1139 7),Z5297,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6634,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7281 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4391,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z6816 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7446 u28 28) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z651,Z4674,Z651,Z651⟩,⟨(R u1 Z1672 1),Z5657,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z6923,Z2430,Z2430⟩,⟨Z3568,(R Z7610 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7851 u108 108) u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z986 20),(R (R Z5198 u42 42) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6014 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u20 Z2681 20),Z7122,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4259 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5328 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z6729 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7309,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4487,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1481,(R Z5467 u42 42),Z1481,Z1481⟩,⟨Z2262,Z6850,Z2262,Z2262⟩,⟨Z3359,(R (R Z7481 u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4731,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2459,(R (R Z6942 u80 80) u108 108),Z2459,Z2459⟩,⟨Z3611,Z7654,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),Z5224,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),(R Z6162 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,(R Z7167 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4294 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R (R Z5363 u42 42) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2059 120),(R Z6749 u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3057 121),(R Z7339 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z550,Z4535,Z550,Z550⟩,⟨Z1571,Z5521,Z1571,Z1571⟩,⟨Z2334,(R Z6876 u116 116),Z2334,Z2334⟩,⟨Z3433,Z7516,Z3433,Z3433⟩⟩,⟨⟨(R Z783 u32 32),(R Z4792 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1757,Z5737,Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z6993 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z7737 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4010 u42 42),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨Z1952,Z6390,Z1952,Z1952⟩,⟨(R u117 Z2863 117),Z7209,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4344,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,(R Z5395 u90 90),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6781 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R (R Z7393 u108 108) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4586 u42 42),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1592,(R Z5549 u42 42),Z1592,Z1592⟩,⟨(R u126 Z2380 126),Z6896,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u20 Z877 20),Z4825,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 Z1796 107),(R Z5777 u42 42),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2586,(R Z7051 u116 116),Z2586,Z2586⟩,⟨Z3732,(R Z7780 u116 116),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R (R Z7792 u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z909,Z4844,Z909,Z909⟩,⟨Z1814,Z5817,Z1814,Z1814⟩,⟨(R (R Z2612 u116 116) u118 118),Z7059,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨Z1116,(R Z5270 u42 42),Z1116,Z1116⟩,⟨Z1961,(R Z6434 u108 108),Z1961,Z1961⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7236 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4351,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R Z5402 u90 90),Z1374,Z1374⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6791 u80 80) u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7410 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4643,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1634 96),Z5566,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2396 u78 78),Z6901,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3525,(R Z7586 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7827 u108 108),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4888,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,⟨(R Z2661 u116 116),(R (R Z7080 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,Z4230,Z292,Z292⟩,⟨(R u7 Z1148 7),Z5306,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z6690 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z7295 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z457 14),Z4400,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u96 Z1426 96),Z5449,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2234 107),Z6833,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,(R Z7455 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z674 14),Z4688,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u65 Z1698 65),(R Z5665 u42 42),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,(R Z6928 u108 108),Z2435,Z2435⟩,⟨Z3575,Z7618,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5206 u90 90),Z1023,Z1023⟩,⟨(R (R Z1870 u108 108) u116 116),Z6047,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u117 Z2761 117),(R (R Z7135 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4272 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5334 u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2035,Z6735,Z2035,Z2035⟩,⟨(R u57 Z3019 57),(R Z7316 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4506,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1495 u125 125),Z5486,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z6863,Z2295,Z2295⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5707,Z1743,Z1743⟩,⟨(R Z2477 u64 64),Z6950,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3633,(R Z7691 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨Z1925,(R Z6294 u80 80),Z1925,Z1925⟩,⟨(R Z2850 u56 56),Z7179,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4311 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5371 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u120 Z2068 120),(R Z6760 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3092 u64 64),(R Z7353 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z559,(R Z4560 u42 42),Z559,Z559⟩,⟨(R u96 Z1580 96),Z5530,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2345 u125 125),Z6885,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z4801,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5746,Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z7003,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R (R Z7744 u28 28) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R Z7801 u116 116),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4852,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,Z5823,Z1821,Z1821⟩,⟨Z2623,Z7063,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5276 u42 42),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1971 u118 118),Z6522,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2936 57),(R Z7252 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4364,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5410 u90 90),Z1379,Z1379⟩,⟨Z2171,Z6797,Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R Z7416 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5575,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2409,(R Z6915 u116 116),Z2409,Z2409⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7833 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4896,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1837,Z5958,Z1837,Z1837⟩,⟨Z2668,Z7094,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u78 78),Z4235,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5317 u42 42) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z6714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7300 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4416,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,Z5456,Z1447,Z1447⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6840 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3333,(R Z7469 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4702,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1704 65),(R Z5671 u42 42),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2440 107),(R Z6934 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),Z5211,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,(R Z6094 u116 116),Z1893,Z1893⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7156 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5353 u42 42) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2052,Z6741,Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R Z7322 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4512,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),Z5492,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,Z6868,Z2319,Z2319⟩,⟨Z3390,(R Z7499 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z4782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5716 u42 42),Z1750,Z1750⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6961 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3644,Z7712,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3934 u42 42),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1086,Z5251,Z1086,Z1086⟩,⟨Z1937,(R (R Z6342 u80 80) u116 116),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7186 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4324,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R Z5376 u42 42) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u120 Z2072 120),Z6766,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7359 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z574,(R Z4567 u42 42),Z574,Z574⟩,⟨(R u96 Z1584 96),Z5535,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2351 62),Z6889,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),Z4815,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R Z5766 u42 42),Z1768,Z1768⟩,⟨Z2560,(R Z7025 u116 116),Z2560,Z2560⟩,⟨Z3691,(R Z7753 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7812 u108 108),(R u1 Z18 1)⟩,⟨(R u20 Z919 20),(R Z4862 u42 42),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1825,Z5831,Z1825,Z1825⟩,⟨Z2651,(R Z7070 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4199,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5291,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u118 118),Z6602,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7276 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4382 u42 42),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z5420,Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z6811,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3257,(R Z7438 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R Z647 u78 78),Z4670,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1659,(R Z5653 u42 42),Z1659,Z1659⟩,⟨(R Z2426 u43 43),Z6920,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3563,(R (R Z7595 u28 28) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7839 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z980 20),(R Z5194 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R u20 Z2675 20),(R Z7105 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4252,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5322 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6724,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7305 u80 80) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4484,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),Z5463,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2259,(R (R Z6844 u28 28) u108 108),Z2259,Z2259⟩,⟨Z3352,(R Z7476 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z4707,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨(R u107 Z2446 107),(R Z6939 u80 80),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3608,(R Z7646 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z5220,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z6130 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2790 62),Z7162,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4290 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5358 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2056 u56 56),Z6745,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3048 121),Z7332,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4530,Z546,Z546⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2326,(R Z6872 u116 116),Z2326,Z2326⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z769 14),(R Z4788 u90 90),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1754,Z5731,Z1754,Z1754⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6976,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3651,(R Z7725 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z180,Z3996,Z180,Z180⟩,⟨(R Z1101 u30 30),Z5257,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1949,Z6367,Z1949,Z1949⟩,⟨(R u120 Z2859 120),(R (R Z7198 u80 80) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4332 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5390 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u120 Z2076 120),Z6773,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7381 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4582 u42 42),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u96 Z1589 96),(R Z5543 u42 42),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6893,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3475,Z7558,Z3475,Z3475⟩⟩,⟨⟨Z864,Z4820,Z864,Z864⟩,⟨(R Z1790 u43 43),(R Z5772 u42 42),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2582,(R Z7043 u28 28),Z2582,Z2582⟩,⟨Z3725,(R (R Z7761 u28 28) u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7821 u116 116),(R u65 Z22 65)⟩,⟨Z958,Z4877,Z958,Z958⟩,⟨Z1829,Z5842,Z1829,Z1829⟩,⟨Z2657,(R Z7075 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u14 Z267 14),(R Z4213 u42 42),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z6638 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7285 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4392,Z436,Z436⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7447 u28 28) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z4675,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1689 65),Z5658,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2431,Z6924,Z2431,Z2431⟩,⟨Z3569,Z7612,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z989 20),(R Z5200 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1866 u108 108),(R Z6022 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u20 Z2682 20),(R Z7126 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5329 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6731,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4490,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1484,(R Z5471 u42 42),Z1484,Z1484⟩,⟨(R (R Z2264 u42 42) u43 43),Z6856,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3372,(R (R (R Z7484 u80 80) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4732,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u42 42),Z5696,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2461,(R (R Z6944 u80 80) u116 116),Z2461,Z2461⟩,⟨Z3612,(R Z7671 u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5225 u42 42),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z6178,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2842,(R (R Z7168 u108 108) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),(R Z4295 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5365 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,(R Z6754 u28 28),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7341 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z551,Z4546,Z551,Z551⟩,⟨Z1572,(R Z5522 u42 42),Z1572,Z1572⟩,⟨Z2336,(R Z6878 u108 108),Z2336,Z2336⟩,⟨Z3446,(R Z7520 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4793 u90 90),Z811,Z811⟩,⟨Z1758,Z5738,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6995 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3665,(R (R Z7739 u28 28) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z189,(R Z4012 u42 42),Z189,Z189⟩,⟨Z1107,Z5263,Z1107,Z1107⟩,⟨Z1954,(R Z6394 u116 116),Z1954,Z1954⟩,⟨(R u117 Z2864 117),Z7212,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4346,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,(R Z5396 u90 90),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7399 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4588 u42 42),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1597,(R Z5550 u42 42),Z1597,Z1597⟩,⟨(R u126 Z2382 126),(R Z6897 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z7572,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z878 20),Z4838,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1797,(R Z5778 u42 42),Z1797,Z1797⟩,⟨Z2596,Z7054,Z2596,Z2596⟩,⟨Z3733,Z7782,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,Z7798,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4847,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5818,Z1818,Z1818⟩,⟨Z2613,Z7060,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4031,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5271 u42 42),Z1119,Z1119⟩,⟨Z1963,(R Z6442 u116 116),Z1963,Z1963⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7242,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4352,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5403 u90 90),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6793,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,(R Z7411 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u96 Z1637 96),Z5567,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2401,Z6903,Z2401,Z2401⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R (R Z7828 u108 108) u116 116),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z4889,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨(R Z2663 u116 116),(R Z7085 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),Z4231,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),Z5312,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z470,Z4403,Z470,Z470⟩,⟨Z1430,Z5452,Z1430,Z1430⟩,⟨(R u107 Z2235 107),(R Z6835 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3325,(R (R Z7459 u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4690,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5666 u42 42),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,(R Z6930 u116 116),Z2437,Z2437⟩,⟨Z3579,(R Z7619 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z5207 u90 90),Z1025,Z1025⟩,⟨Z1871,Z6051,Z1871,Z1871⟩,⟨(R u117 Z2764 117),Z7139,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4274 u42 42) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1222 96),(R Z5338 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2041,Z6737,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7318 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,Z4508,Z525,Z525⟩,⟨(R Z1496 u125 125),Z5487,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4773,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5710 u42 42),Z1744,Z1744⟩,⟨(R Z2478 u64 64),Z6953,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3635,(R (R Z7695 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5234,Z1079,Z1079⟩,⟨Z1928,(R Z6306 u80 80),Z1928,Z1928⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7181,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4315,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1296,(R Z5372 u90 90),Z1296,Z1296⟩,⟨Z2069,(R Z6762 u116 116),Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7355 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z561,(R Z4562 u42 42),Z561,Z561⟩,⟨(R u96 Z1581 96),Z5531,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2346 u125 125),(R Z6886 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,Z7536,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),(R Z4803 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5752,Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z7007 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7749 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3755,(R Z7806 u116 116),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z4853,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5826,Z1822,Z1822⟩,⟨Z2632,(R Z7064 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),Z5285,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1973 u118 118),(R Z6542 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2938 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5411 u90 90),Z1381,Z1381⟩,⟨Z2180,(R Z6804 u116 116),Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R Z7417 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z641,Z4655,Z641,Z641⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5576,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2411,(R Z6917 u80 80),Z2411,Z2411⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R Z7835 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z4897,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨Z2669,Z7096,Z2669,Z2669⟩⟩,⟨⟨(R Z298 u78 78),Z4236,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5319 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z7301 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4419,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6841 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3339,(R (R Z7472 u80 80) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z705,Z4703,Z705,Z705⟩,⟨Z1706,Z5681,Z1706,Z1706⟩,⟨Z2441,(R (R Z6936 u28 28) u80 80),Z2441,Z2441⟩,⟨Z3594,(R (R Z7628 u108 108) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1047 u53 53),(R Z5212 u42 42),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1894 u53 53),Z6114,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7158,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4284 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨(R Z2053 u56 56),Z6742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z7325,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4516 u42 42),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5494,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2320,Z6869,Z2320,Z2320⟩,⟨Z3422,(R Z7502 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4783,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,Z5725,Z1751,Z1751⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6964,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3966,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1088,Z5252,Z1088,Z1088⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨(R u120 Z2856 120),(R (R Z7192 u28 28) u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4326,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5377 u42 42) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u120 Z2073 120),(R Z6769 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7360 u28 28) u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z575,(R Z4568 u42 42),Z575,Z575⟩,⟨(R u96 Z1585 96),Z5536,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2356 62),Z6890,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z7549,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z853 65),(R Z4816 u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z5767 u42 42),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2573,(R (R Z7032 u108 108) u116 116),Z2573,Z2573⟩,⟨Z3692,(R Z7754 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7813 u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z4863 u42 42),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1826,Z5837,Z1826,Z1826⟩,⟨Z2652,(R (R Z7072 u28 28) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6614 u108 108),Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z7278,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4383 u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R Z5421 u42 42),Z1387,Z1387⟩,⟨Z2187,Z6812,Z2187,Z2187⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7442 u80 80) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4671,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1663 1),Z5655,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u43 43),Z6921,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R (R Z7844 u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z5196 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨(R u20 Z2676 20),Z7112,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4255 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5325 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7307,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,Z4485,Z493,Z493⟩,⟨(R Z1472 u30 30),(R Z5465 u42 42),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2260,(R (R Z6846 u28 28) u116 116),Z2260,Z2260⟩,⟨Z3353,(R (R Z7477 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z4708,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1728,Z5691,Z1728,Z1728⟩,⟨Z2451,(R Z6940 u80 80),Z2451,Z2451⟩,⟨Z3609,(R (R Z7648 u28 28) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5221,Z1054,Z1054⟩,⟨Z1902,Z6142,Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z7163 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4291 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5361 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,(R Z6746 u116 116),Z2057,Z2057⟩,⟨(R u121 Z3055 121),(R Z7333 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z547,Z4532,Z547,Z547⟩,⟨Z1566,Z5502,Z1566,Z1566⟩,⟨Z2330,Z6873,Z2330,Z2330⟩,⟨Z3428,Z7513,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4789 u42 42) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨Z2507,Z6986,Z2507,Z2507⟩,⟨Z3656,(R (R Z7728 u108 108) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z182,Z4002,Z182,Z182⟩,⟨(R Z1102 u30 30),(R Z5258 u42 42),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,⟨(R u120 Z2860 120),(R (R Z7200 u80 80) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4340,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5391 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,(R Z6775 u108 108),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7384 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4583 u42 42),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1590,(R Z5544 u42 42),Z1590,Z1590⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6894,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3501,(R Z7559 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z866 20),Z4821,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1791 u43 43),(R Z5773 u42 42),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2584,Z7047,Z2584,Z2584⟩,⟨Z3727,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7823 u108 108),(R u65 Z23 65)⟩,⟨Z961,Z4881,Z961,Z961⟩,⟨Z1830,Z5845,Z1830,Z1830⟩,⟨Z2658,(R Z7076 u80 80),Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z4216 u42 42),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z6646 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R (R Z7288 u108 108) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨Z1391,(R Z5444 u42 42),Z1391,Z1391⟩,⟨(R u107 Z2230 107),(R Z6825 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3263 u125 125),(R (R (R Z7449 u28 28) u80 80) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u14 Z654 14),Z4676,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2432 107),Z6925,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,Z7613,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5201 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1867 u116 116),Z6030,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u20 Z2686 20),(R Z7131 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4266 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5330 u42 42) u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2023 71),Z6732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7311,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4492,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1485,(R Z5472 u42 42),Z1485,Z1485⟩,⟨(R (R Z2266 u42 42) u43 43),Z6858,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3373,(R (R Z7488 u80 80) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z4768 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1738 u42 42),Z5697,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2463,Z6946,Z2463,Z2463⟩,⟨Z3613,(R Z7674 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z5227,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z6226 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2843,(R Z7173 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4306 u90 90),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5366 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2062 120),Z6756,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3059 121),Z7346,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,Z4547,Z553,Z553⟩,⟨(R Z1574 u32 32),Z5524,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2339,(R (R Z6879 u108 108) u116 116),Z2339,Z2339⟩,⟨Z3449,(R Z7523 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R Z4794 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨(R u121 Z2541 121),(R Z6996 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4020,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨Z1955,Z6398,Z1955,Z1955⟩,⟨(R u117 Z2865 117),(R Z7217 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4347,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z5397 u90 90),Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R Z6786 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R (R Z7401 u28 28) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4624,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1598,Z5560,Z1598,Z1598⟩,⟨(R u126 Z2386 126),Z6898,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z879 20),(R Z4839 u42 42),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u107 Z1799 107),(R Z5781 u42 42),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7055,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3735,(R Z7783 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R Z7799 u108 108),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4848,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,⟨Z2619,Z7061,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5272 u42 42),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1965,Z6502,Z1965,Z1965⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7246 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5406 u90 90),Z1376,Z1376⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R (R Z7413 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R u96 Z1643 96),Z5570,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2403,(R Z6907 u28 28),Z2403,Z2403⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7830 u116 116),(R u65 Z29 65)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨Z1835,Z5868,Z1835,Z1835⟩,⟨(R Z2664 u116 116),Z7086,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z295 u78 78),Z4232,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5315 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z6702 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7298 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,Z4404,Z481,Z481⟩,⟨(R u96 Z1439 96),Z5453,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6837 u116 116),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3326,(R Z7461 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4691,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5667 u42 42),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2438 107),(R Z6932 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,Z7620,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5208,Z1028,Z1028⟩,⟨Z1873,Z6074,Z1873,Z1873⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7143 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4275 u42 42) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5339 u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2045,(R Z6738 u28 28),Z2045,Z2045⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4510,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1497 u125 125),Z5488,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2316,(R Z6865 u108 108),Z2316,Z2316⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4774 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5711 u42 42),Z1746,Z1746⟩,⟨(R Z2480 u64 64),Z6958,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3641,Z7698,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z1931,(R (R Z6334 u80 80) u108 108),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7182,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4316,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5374 u42 42) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u120 Z2070 120),(R Z6764 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7356 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z564,(R Z4564 u42 42),Z564,Z564⟩,⟨(R u96 Z1582 96),(R Z5532 u42 42),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2347 u125 125),Z6887,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7537 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),Z4811,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5761 u42 42),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7017,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3689,(R (R Z7750 u28 28) u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7808 u108 108),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4857,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z5827,Z1823,Z1823⟩,⟨Z2635,(R Z7068 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4194,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),Z5286,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z6554 u28 28) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2939 57),Z7259,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4379,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5417 u90 90),Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z6807,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7428 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5579,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2415,Z6918,Z2415,Z2415⟩,⟨Z3546,(R (R Z7593 u28 28) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R Z7837 u108 108),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),Z4903,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1843,Z5986,Z1843,Z1843⟩,⟨(R u20 Z2670 20),(R Z7097 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4247,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5320 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z6716 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z7302 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4470,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1469 u30 30),Z5458,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6842 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3341,(R Z7474 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),Z4704,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨Z2443,(R Z6937 u80 80),Z2443,Z2443⟩,⟨Z3595,Z7636,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),Z5214,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),Z6118,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7160,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4286 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u56 56),Z6743,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3046 121),Z7326,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4524,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,(R Z6870 u108 108),Z2323,Z2323⟩,⟨Z3424,Z7503,Z3424,Z3424⟩⟩,⟨⟨(R Z754 u80 80),(R Z4785 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1752,Z5726,Z1752,Z1752⟩,⟨(R (R Z2504 u80 80) u128 128),Z6965,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3647,(R Z7716 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3988 u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1945,(R Z6362 u28 28),Z1945,Z1945⟩,⟨(R u120 Z2857 120),(R Z7195 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4328,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5380 u42 42) u90 90),Z1341,Z1341⟩,⟨Z2074,Z6770,Z2074,Z2074⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7364,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z580,(R Z4570 u42 42),Z580,Z580⟩,⟨(R u96 Z1586 96),Z5540,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6891 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3471,(R Z7550 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),Z4818,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5768 u42 42),Z1788,Z1788⟩,⟨Z2576,Z7037,Z2576,Z2576⟩,⟨Z3694,(R (R Z7755 u28 28) u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7815 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z4866 u42 42),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1827,Z5838,Z1827,Z1827⟩,⟨Z2655,(R Z7073 u80 80),Z2655,Z2655⟩⟩,⟨⟨Z263,Z4206,Z263,Z263⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z6622 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z7279 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4384 u42 42),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R Z6814 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7444 u28 28) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4672,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1666 1),Z5656,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2428 107),(R Z6922 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,Z7599,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z7848 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R Z5197 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨Z2680,(R Z7116 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R Z4256 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5326 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z6727 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7308,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,Z4486,Z514,Z514⟩,⟨Z1475,(R Z5466 u42 42),Z1475,Z1475⟩,⟨Z2261,(R Z6847 u28 28),Z2261,Z2261⟩,⟨Z3355,(R Z7478 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4730,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u42 42),Z5692,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2454,(R Z6941 u80 80),Z2454,Z2454⟩,⟨Z3610,(R (R Z7650 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u117 Z1056 117),Z5223,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z6154 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7165 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4292 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5362 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z6748,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7337,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z548,Z4534,Z548,Z548⟩,⟨Z1568,Z5508,Z1568,Z1568⟩,⟨Z2332,(R Z6874 u108 108),Z2332,Z2332⟩,⟨Z3430,Z7515,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z773 14),(R Z4791 u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R u57 Z2509 57),(R Z6992 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7735 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨Z1951,(R Z6386 u108 108),Z1951,Z1951⟩,⟨(R u117 Z2862 117),Z7203,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4342,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5392 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,(R Z6777 u116 116),Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z7386 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4584 u42 42),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1591,(R Z5545 u42 42),Z1591,Z1591⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,(R (R Z7562 u108 108) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z875 20),Z4824,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1793 107),(R Z5774 u42 42),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2585,(R Z7049 u108 108),Z2585,Z2585⟩,⟨Z3729,(R (R Z7768 u28 28) u116 116),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7824,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4882,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z5846,Z1831,Z1831⟩,⟨Z2659,(R Z7077 u80 80),Z2659,Z2659⟩⟩,⟨⟨Z286,Z4224,Z286,Z286⟩,⟨(R u7 Z1145 7),Z5302,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z6674 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z7293 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z446 14),Z4396,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨(R u107 Z2232 107),(R Z6829 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z657 14),Z4686,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1694 65),Z5662,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2433 107),Z6926,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3572,(R Z7614 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5202 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6038,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u117 Z2757 117),(R Z7132 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4268 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1210 96),(R Z5332 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2024,(R Z6733 u80 80),Z2024,Z2024⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7313,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,Z5481,Z1487,Z1487⟩,⟨(R Z2267 u43 43),(R Z6859 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5700,Z1740,Z1740⟩,⟨Z2472,Z6947,Z2472,Z2472⟩,⟨Z3620,(R Z7680 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5228,Z1070,Z1070⟩,⟨Z1919,(R Z6234 u80 80),Z1919,Z1919⟩,⟨(R (R Z2848 u53 53) u56 56),Z7174,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4307 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5367 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2064 120),Z6758,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7347,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z555,Z4548,Z555,Z555⟩,⟨(R Z1577 u32 32),Z5525,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2342 u125 125),(R Z6883 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,(R Z7525 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R Z4797 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5742,Z1760,Z1760⟩,⟨(R u121 Z2542 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R Z7742 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4021,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1113,Z5267,Z1113,Z1113⟩,⟨Z1957,(R Z6410 u28 28),Z1957,Z1957⟩,⟨(R u120 Z2914 120),Z7221,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z386 u80 80),Z4348,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1372,(R Z5398 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z6787 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R Z7402 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨Z1605,Z5564,Z1605,Z1605⟩,⟨(R u126 Z2388 126),(R Z6899 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7581,Z3521,Z3521⟩⟩,⟨⟨Z882,Z4842,Z882,Z882⟩,⟨(R u107 Z1805 107),(R Z5782 u42 42),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7056,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3737,(R Z7785 u116 116),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34751 ok34751)
