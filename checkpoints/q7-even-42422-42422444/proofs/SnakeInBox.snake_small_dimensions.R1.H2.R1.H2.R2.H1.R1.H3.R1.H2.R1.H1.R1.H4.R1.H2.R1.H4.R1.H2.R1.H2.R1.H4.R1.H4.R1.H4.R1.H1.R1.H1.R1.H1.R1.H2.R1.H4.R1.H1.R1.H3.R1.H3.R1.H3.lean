import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31686 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 3691372583) (lf 119852807651352) (lf 3691372583) (lf 3691372583)) (node (lf 119311039013063) (lf 9371900858127027437632) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693613) (lf 828750302432985110) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 109960223064108) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 119852807651372) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972619) (lf 9372063008604333998182) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 7305793446681575456800) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 1026920779927552054) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 1144014369366392884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577716375) (lf 828750301493461000) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 114361021104176) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853200020) (lf 981896874993221643) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 91268860657676) (lf 14967070879) (lf 14967070879)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 162730942447652) (lf 918836583665713176) (lf 162730942447652) (lf 162730942447652)) (node (lf 13893214411) (lf 9371864833728054919240) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 8781505945485701529622) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187975) (lf 136347495268363) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 918836583665713196) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027399313) (lf 1103475377529241626) (lf 14027399313) (lf 14027399313)) (node (lf 206716307144792) (lf 7010528450110397169700) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12282224791) (lf 1026922976333217803) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 918844280247222324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120901657) (lf 96766150443016) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 108864402407486) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1035944469373550603) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 102258473893899) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 981894675969933336) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 8412670172889455689804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974899) (lf 6494019610548032061466) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 112159246352436) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 954873077803057196) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133264076821) (lf 16443113520) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105565) (lf 8191246171619522560036) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 981890281211904064) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1117009263874179124) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 7969885227341442498568) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260711) (lf 118761215164496) (lf 3260711) (lf 3260711))) (node (node (lf 12953329823) (lf 1144034161448697946) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 8412634134196832010298) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426180) (lf 8191075026037589147668) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539291))) (node (node (node (lf 1677860873) (lf 125353386082328) (lf 1677860873) (lf 1677860873)) (node (lf 7449468967) (lf 1026940568519524376) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9371927890719907987540) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 139646432870411) (lf 14027071633) (lf 14027071633)) (node (lf 16644513974) (lf 1026940568519524396) (lf 16644513974) (lf 16644513974)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 104464745218086) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684894363) (lf 1026930672914726919) (lf 12684894363) (lf 12684894363)) (node (lf 141300197744825) (lf 8412553067204515938358) (lf 141300197744825) (lf 141300197744825)) (node (lf 761933) (lf 828747003226963980) (lf 761933) (lf 761933)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 102258474057752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 7527172407557188288576) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 855785094202769428) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 139646432870424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 9371927879724791709760) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493358686254) (lf 90170020102166) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 42334217674757) (lf 112159514787884) (lf 42334217674757) (lf 42334217674757)) (node (lf 3557187619) (lf 139646432870444) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 114359947362336) (lf 2040055) (lf 2040055))) (node (node (lf 14295408787) (lf 1144014369970962486) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 954865381221548084) (lf 12953559227) (lf 12953559227)) (node (lf 1108004269683425430) (lf 828752500516749320) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1035940073541779532) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530023070) (lf 7453250294686092181516) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 116557292929035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1035930175722176536) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 9150539933640156676168) (lf 14698504387) (lf 14698504387)) (node (lf 17248690353) (lf 108861718052886) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302667) (lf 100064618266676) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 1035930175722176556) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 1103472079396962336) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284664) (lf 7305703376888051138596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346069) (lf 1116994971229945914) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 1035937872303685684) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885001) (lf 936849886690279432) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 108864805060676) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1144030862645379156) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 8412580091001303466042) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024067) (lf 130851279847436) (lf 6913024067) (lf 6913024067)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 109960223064088) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 1144024264971190296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 7674611231267590848538) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 119855827861556) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1117002666804314156) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 2007224) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1810621) (lf 114360215797796) (lf 1810621) (lf 1810621))) (node (node (lf 10404368998033136959498) (lf 1116998268757737483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371810785588751483038) (lf 1117012562409111604) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245066907) (lf 111059801817096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522857) (lf 130856782774366) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8412670162993851039802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382180388) (lf 7010501419716539875348) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408225))) (node (node (node (lf 79174032212100) (lf 136347495104523) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 1035953265466703896) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 9150621005030519259220) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 8191093047033168429088) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1117018059967332396) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564352151) (lf 828743704423596040) (lf 14564352151) (lf 14564352151)) (node (lf 1153061708849987774) (lf 118758396592166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14832328853) (lf 1035937874518523976) (lf 14832328853) (lf 14832328853)) (node (lf 106115557171361) (lf 7822284278442500816950) (lf 106115557171361) (lf 106115557171361)) (node (lf 1810651) (lf 8191048000041778364428) (lf 1810651) (lf 1810651)) (lf 3522871)) (node (node (lf 6778363941) (lf 116553870049304) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 7305766418486741418004) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 918834384642424856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 9150620994035402981440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958095) (lf 855785094336987158) (lf 1958095) (lf 1958095))) (node (node (lf 13758505101) (lf 119852807585799) (lf 13758505101) (lf 13758505101)) (node (lf 3959840787) (lf 918834384642424876) (lf 3959840787) (lf 3959840787)) (node (lf 5436416017) (lf 1103478675124649996) (lf 5436416017) (lf 5436416017)) (node (lf 17114783927) (lf 7010510435711887654948) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238247673875) (lf 900822189384204346) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244535) (lf 1144016568389681204) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 7969732104954111623176) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 13154844740) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117004867103031372) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8412697182392592056374) (lf 14161600707) (lf 14161600707)) (node (lf 6376005665) (lf 8781415867995595816972) (lf 6376005665) (lf 6376005665)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 9060057112) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 954868679756480536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162635) (lf 9150566955237920948296) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753461969072) (lf 6272613645666841002010) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433735) (lf 102258474123275) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 918839882200645676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 134702523777060) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 909828290805055524) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 1144016568389681163) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117039) (lf 981896874993221684) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909905947) (lf 7305766411889671651336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424537) (lf 122058944790596) (lf 3424537) (lf 3424537))) (node (node (lf 14966841503) (lf 1035947770123173978) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 7527172404258653405242) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7969669061156398088212) (lf 15369789603) (lf 15369789603)) (lf 3473749))) (node (node (node (lf 188423) (lf 112155286503435) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1035940071326973976) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301381) (lf 8486529206778466173004) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 855785094605422618) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 125351036878859) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1026932871938015276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 16443293766) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 8781650068370359042084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 918844280247222283) (lf 12550627475) (lf 12550627475)) (node (lf 35738356162593) (lf 1144039658134208564) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867162) (lf 130851011411976) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391789)) (node (node (lf 11476967587) (lf 1117019159478976523) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 6494001592850987663380) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539297))) (node (node (node (lf 109960827576454) (lf 3490021387) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 1144040757645852696) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 91270202834976) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1144050653250650156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577667271) (lf 81372987424776) (lf 16577667271) (lf 16577667271)) (node (lf 2105599) (lf 936849888971980842) (lf 2105599) (lf 2105599))) (node (node (lf 12684894357) (lf 1117002667811340360) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695649) (lf 9150449851752004452406) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 15302172834) (lf 136347495268376) (lf 15302172834) (lf 15302172834)) (node (lf 44535120453641) (lf 8043699256020504772672) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878251) (lf 8191246162823429537812) (lf 16040878251) (lf 16040878251)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 1116992771199516696) (lf 3288653861) (lf 3288653861)) (node (lf 50033081294923) (lf 8043699260418551283784) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718415) (lf 972878684648833046) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 125353386082348) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 1116992771199516716) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 16442884116) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 8191102056431446442020) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856673923078) (lf 954865384912748602) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576148527) (lf 981890277923356724) (lf 34638576148527) (lf 34638576148527)) (node (lf 48933972287513) (lf 7305658325498614562824) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 13960151120) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 981901276328181844) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 9371972910223507357750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585318752055656480) (lf 972878683977744396) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3490121))) (node (node (node (lf 10000343173) (lf 9328558104) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 1116998268757737496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162629) (lf 9371972920119112007752) (lf 59928820162629) (lf 59928820162629)) (node (lf 958515) (lf 7231862351899992031258) (lf 958515) (lf 958515))) (node (node (lf 1695919) (lf 105562444922932) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 1035933474257109036) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 1103478677137915946) (lf 14698569923) (lf 14698569923)) (node (lf 958573) (lf 8191210142822503530532) (lf 958573) (lf 958573))) (node (node (lf 10330320810210796666888) (lf 918839882200645643) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 140200551866551) (lf 1144026463994478644) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608357357895706) (lf 7674728314962298044424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277083) (lf 118760544075846) (lf 3277083) (lf 3277083))) (node (node (lf 2214797329) (lf 1117012563684425818) (lf 2214797329) (lf 2214797329)) (node (lf 125908377215173) (lf 8486403096093294919738) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859779) (lf 7453178241490100633620) (lf 1859779) (lf 1859779)) (lf 3391835))) (node (node (node (lf 1237127) (lf 119852807421959) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 1026937269984591896) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769924) (lf 9371981929517390020684) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023651) (lf 107762474844186) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 136348502523956) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184567) (lf 1026937269984591916) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307415701) (lf 7231754255613330292744) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358953151) (lf 96768163708966) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120409073868947) (lf 954873081494143048) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 7379535399074901999670) (lf 106115691421881) (lf 106115691421881)) (node (lf 761947) (lf 5903651734897633214476) (lf 761947) (lf 761947)) (lf 3391797)) (node (node (lf 12013854883) (lf 1144040758518464614) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 9371972912422530613306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 8191102047635353419796) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 352267) (lf 102258474057739) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 105557411659820) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 9372063002007264231514) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 972878685319921696) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 981884780365135883) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 981884780365135924) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967005335) (lf 82472499068936) (lf 14967005335) (lf 14967005335)) (node (lf 2105537) (lf 855785096081817648) (lf 2105537) (lf 2105537))) (node (node (lf 12684796045) (lf 1144024265844047944) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933595480224) (lf 8412616117599299239990) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523603999) (lf 7010501415318493364236) (lf 8523603999) (lf 8523603999)) (lf 3277119)) (node (node (lf 15302172804) (lf 105557411659800) (lf 15302172804) (lf 15302172804)) (node (lf 48933703852041) (lf 8043735284817523802176) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973761194) (lf 118757188632596) (lf 15973761194) (lf 15973761194)) (lf 3375481))))) (node (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 6912663591) (lf 125351036878872) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614601) (lf 8412697187890150195264) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 109955994976267) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 125351036878892) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 134700510175258) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 864793387331960884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568621060294) (lf 7305631303900850290696) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3318163) (lf 118759067680816) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853200012) (lf 981896878281670732) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5570617411) (lf 8412634131997808754742) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612319) (lf 6494019602851450667020) (lf 140202699612319) (lf 140202699612319)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 162730271342600) (lf 954865381221548056) (lf 162730271342600) (lf 162730271342600)) (node (lf 13758980291) (lf 8043735289215570313288) (lf 13758980291) (lf 13758980291)) (node (lf 17248936145) (lf 7305793441184017317910) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302673) (lf 136348770959404) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 954865381221548076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 941365585509941392) (lf 1103478676064174106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775325369) (lf 7453250307880231714852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819742003734659206) (lf 1026922978950807610) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 954873077803057204) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426767385) (lf 855785093397463048) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227925) (lf 114361960628286) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 1117009264881107028) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 7527136375461634375738) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 108861046964236) (lf 6913040483) (lf 6913040483)) (lf 3440973))) (node (node (node (lf 13221601413) (lf 102263909990424) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1026930672914726936) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8486457149184428113996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 828755800259641370) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 112155286732811) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 981894675969933356) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 134704134553680) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105533) (lf 108862657576996) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 1026926274868150283) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084410014100092207262) (lf 1144030862041055284) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610379350171) (lf 8191246156226359771144) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 122059750096976) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 1035953267681312868) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311429) (lf 9150503897146556252218) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382426148) (lf 87970862596116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277151))) (node (node (node (lf 4899151881) (lf 126452897726488) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 1035947767908483096) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 8486529211176512684116) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7010501426313609642016) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 837769595309211702) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 1117012562409111596) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003002018649834291348) (lf 6051198663690790535176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773386943) (lf 107763280150566) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832378011) (lf 1026930675263766600) (lf 14832378011) (lf 14832378011)) (node (lf 106115691323553) (lf 8486340043499488362550) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820749) (lf 7305604284502109274124) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 1351717) (lf 105557411594264) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 909828289731313684) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 837769590141796376) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 8486529200181396406336) (lf 119311039013001) (lf 119311039013001)) (node (lf 1648386740299874350) (lf 7010510428015306260502) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9887652990688889487364) (lf 116557292929068) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187603) (lf 837769590141796396) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1103490769484300296) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 118757993938976) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 1144014369366392843) (lf 14295408773) (lf 14295408773)) (node (lf 1548475) (lf 981886979388424244) (lf 1548475) (lf 1548475)) (node (lf 1108007568620961942) (lf 7010501413119470108680) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3547567) (lf 12752191550) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1035940071326973963) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 6376104025) (lf 7969759128750899150860) (lf 6376104025) (lf 6376104025)) (lf 3547567))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1116994970222805016) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 9371900862525073948744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181819088) (lf 114359276273686) (lf 17181819088) (lf 17181819088))) (node (node (lf 1433739) (lf 100059182432267) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 1116994970222805036) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 1103478676466827296) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812229816) (lf 96768029491236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143619768329) (lf 1116994970222805003) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 1117002666804314164) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026697) (lf 972878683709308936) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 111063828348996) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1144030862041055243) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 8486367067296275890234) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 6051207677487115059220) (lf 15504023779) (lf 15504023779)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 109955994812427) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292748) (lf 954875276826345496) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 8486484170782192386124) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7969759136447480545306) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 119852807651339) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1144024264971190316) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 16443228222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753864720572) (lf 8781587017975575740452) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10404369013426299748362) (lf 1144019867529101376) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9371810785588483047582) (lf 1144034160575987764) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245001371) (lf 114358336749576) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 3422871587) (lf 1117018061242564708) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 9150539925943575281722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7453223277486374420500) (lf 125909316706469) (lf 125909316706469)) (lf 3440993))) (node (node (node (lf 900799099506311300) (lf 136348770959384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 1117018059967332376) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 9371981933915436531796) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 90170691190816) (lf 958565) (lf 958565))) (node (node (lf 5570224147) (lf 900819990092513334) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 1144039658134208556) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967054535) (lf 7010429355525432049672) (lf 14967054535) (lf 14967054535)) (node (lf 1153061708313116862) (lf 122056931524646) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12684845197) (lf 1035937872303685643) (lf 12684845197) (lf 12684845197)) (node (lf 106115557105825) (lf 8043645207327418089526) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832804045) (lf 8781343810401557757964) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 6778429477) (lf 119852807585816) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 9150485886046581620800) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 7969849205141493235732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 954863182198259736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819656) (lf 9371981922920320254016) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1958063) (lf 882806692101259286) (lf 1958063) (lf 1958063))) (node (node (lf 13758472325) (lf 119852807585803) (lf 13758472325) (lf 13758472325)) (node (lf 12550856883) (lf 981884780365135916) (lf 12550856883) (lf 12550856883)) (node (lf 12396576851988690042896) (lf 1103472078591655956) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 7305658340891777351716) (lf 2023655) (lf 2023655))) (node (node (lf 30238650343447) (lf 918836583665713163) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956091) (lf 900825483422728244) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901717) (lf 90169080578056) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 936857586492899398) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1144026463994478603) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9150566945342316298294) (lf 15235342531) (lf 15235342531)) (node (lf 6241853473) (lf 7453277316283856453644) (lf 6241853473) (lf 6241853473)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 2952986635) (lf 2483200005) (lf 2483200005)) (node (lf 11745452195) (lf 981890277923356696) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 9371927884122838220872) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181573296) (lf 6272631660065350516762) (lf 17181573296) (lf 17181573296))) (node (node (lf 1695879) (lf 102263909990452) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 954868679756480556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 16443015204) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 12349374500) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233365) (lf 1144016569262653498) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117023) (lf 1026932871938015284) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909840411) (lf 104462731952136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 130855037943876) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 1035947767908483083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 7822320309438543102010) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892579) (lf 8191029990041315360788) (lf 1892579) (lf 1892579)) (lf 3490133))) (node (node (node (lf 319495) (lf 112159514787864) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1117004865827602456) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 9150611993433217990732) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 909828290133966874) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 125353654517812) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 1117004865827602476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 16443441240) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 130852890460196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111123) (lf 918844284475113544) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 1117019159478976564) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457325)) (node (node (lf 12013838499) (lf 1117019160754192486) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 9371927876426256826426) (lf 56630151028807) (lf 56630151028807)) (node (lf 134155788124324) (lf 828753600833699860) (lf 134155788124324) (lf 134155788124324)) (lf 3375461))) (node (node (node (lf 1138699) (lf 9328558124) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1144050653250650136) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9371972930014716657754) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 828755800662294560) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 954863182198259723) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 900819985864507444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564253847) (lf 828744803935240200) (lf 14564253847) (lf 14564253847)) (node (lf 17249067201) (lf 999900283755282474) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832378005) (lf 1117002668079775816) (lf 14832378005) (lf 14832378005)) (node (lf 141300197630113) (lf 7527172402059630149686) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376087631) (lf 6125057699778824273932) (lf 6376087631) (lf 6376087631)) (lf 3506491)) (node (node (lf 125355399856260) (lf 139646432804888) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 8412634137495366893632) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040681643) (lf 108861583835156) (lf 16040681643) (lf 16040681643)) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 1144014369366392856) (lf 2617548809) (lf 2617548809)) (node (lf 50032947060803) (lf 8412634141893413404744) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718383) (lf 12349259798) (lf 17114718383) (lf 17114718383))) (node (node (lf 647179) (lf 125351036813323) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 1144014369366392876) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 1103472078725873686) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988264583256) (lf 91270471270436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 981886982408585274) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 1026926274868150324) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426865689) (lf 91268592222216) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 14497022040) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 1585318752055590944) (lf 999900281742016524) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 100064618266648) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1144019866924613656) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9371981927318366765128) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 7453223280784909303834) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 109960223064116) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 1116998268757737516) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 1103486374122078256) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 8781505953182282924068) (lf 893021) (lf 893021))) (node (node (lf 10330573015638421454868) (lf 954868679756480523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200551866543) (lf 981901273039798324) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584816600607743361050) (lf 107761266884616) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293467) (lf 122059079008326) (lf 3293467) (lf 3293467))) (node (node (lf 4362346521) (lf 1144034160575987719) (lf 4362346521) (lf 4362346521)) (node (lf 117111478853765) (lf 9150485882748046737466) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859747) (lf 6051252713483388846100) (lf 1859747) (lf 1859747)) (lf 3440987))) (node (node (node (lf 1368199) (lf 119855827861528) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1035944469373550616) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 9372062994310682837068) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 108861986488346) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 136347495333899) (lf 11879456905) (lf 11879456905)) (node (lf 12886417590) (lf 1035944469373550636) (lf 12886417590) (lf 12886417590)) (node (lf 9003002018649834406084) (lf 7305541231908302716936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358887647) (lf 855785095410728998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8043618172539877081226) (lf 981894678989979720) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421857) (lf 7527109351664846848054) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241869909) (lf 6051225687487578062860) (lf 6241869909) (lf 6241869909)) (lf 3424565)) (node (node (lf 15235080355) (lf 1144050653854679160) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 9150620990736868098106) (lf 13490512067) (lf 13490512067)) (node (lf 13208400242012121219110) (lf 91269397528596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533))) (node (node (node (lf 614411) (lf 102263909990444) (lf 614411) (lf 614411)) (node (lf 4362477613) (lf 109955995041836) (lf 4362477613) (lf 4362477613)) (node (lf 14966989007) (lf 9150621013826612281444) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 999900283084193824) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1026920777309929524) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161600663) (lf 7305604282303086018568) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 12349472816) (lf 3195139) (lf 3195139))) (node (node (lf 14832279693) (lf 954875276826345483) (lf 14832279693) (lf 14832279693)) (node (lf 9445602263833815416992) (lf 8486403093894271664182) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913288357382577569822) (lf 7453223273088327909388) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309887)) (node (node (lf 1368103) (lf 109955995041816) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 8412670166292385923136) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15973564586) (lf 122055723565076) (lf 15973564586) (lf 15973564586)) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 30239724199971) (lf 126450682724376) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013061) (lf 8486484164185122619456) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 87970996813846) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 109960491499564) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 126450682724396) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 1103463281693196296) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 7969885240535582031904) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801122309) (lf 1116992772206690358) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844155546) (lf 900822184887795764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999917878626533526) (lf 8191075019440519381000) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 990895282450497676) (lf 1026932871938015243) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6644359235) (lf 9371864823832450269238) (lf 6644359235) (lf 6644359235)) (node (lf 17114587343) (lf 828755799320117260) (lf 17114587343) (lf 17114587343)) (lf 3440961))) (node (node (node (lf 1597587) (lf 9059893259) (lf 1597587) (lf 1597587)) (node (lf 162730942447624) (lf 981886979388424216) (lf 162730942447624) (lf 162730942447624)) (node (lf 14698520779) (lf 8412670170690432434248) (lf 14698520779) (lf 14698520779)) (node (lf 17248936113) (lf 107762206408726) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433745) (lf 139646432804875) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 981886979388424236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 101165405528090) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 828759099465662500) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619768341) (lf 1035930177937129530) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251522628260181950494) (lf 981894675969933364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14564368585) (lf 882806691161735176) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 118760007204926) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1117009263874179083) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 7822284280641524072506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806339) (lf 111060070252556) (lf 6778806339) (lf 6778806339)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 105562176487448) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1035937872303685656) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 9150539935839179931724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007699) (lf 7010528444612839030810) (lf 1007699) (lf 1007699))) (node (node (lf 2214731785) (lf 116557292929076) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 1026930672914726956) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 134704671424600) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007261) (lf 8191264186018032074788) (lf 2007261) (lf 2007261))) (node (node (lf 50031738707987) (lf 1035933476472012864) (lf 50031738707987) (lf 50031738707987)) (node (lf 9371810785588751548590) (lf 1026940568519524404) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 121510733373595) (lf 108860778528776) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408169) (lf 122060286967896) (lf 3408169) (lf 3408169))) (node (node (lf 105563922088080) (lf 1035953265466703883) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377182341) (lf 9371864826031473524794) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604253569890156580) (lf 6125057704176870785044) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 126450682494987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 1117012562409111576) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 7305649331493499338784) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 837769590141796363) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 1144034160575987756) (lf 16644571321) (lf 16644571321)) (node (lf 14967054547) (lf 6124985639985762959368) (lf 14967054547) (lf 14967054547)) (node (lf 1153061708850118878) (lf 108862791794726) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10403094669) (lf 1026930672914726923) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 9150422830154240180278) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832853205) (lf 7453178237092054122508) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 3557072931) (lf 109955994976280) (lf 3557072931) (lf 3557072931)) (node (lf 8486430125394151096454) (lf 8043681241621995257920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 972878684514615316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260783)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 864791188308672536) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 9150611986836148224064) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958119) (lf 91269531746326) (lf 1958119) (lf 1958119))) (node (node (lf 9887797105876965343236) (lf 116553870049291) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 864791188308672556) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 16442785800) (lf 5436465225) (lf 5436465225)) (node (lf 17114783975) (lf 6272640672762163413028) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558232961156) (lf 864793387331960843) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581245) (lf 1026922976333217844) (lf 1581245) (lf 1581245)) (node (lf 1108007568218308758) (lf 7231862342004387381256) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 6376103969) (lf 8191120057635816423436) (lf 6376103969) (lf 6376103969)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 136348770959367) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270563) (lf 1144016568389681176) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 8412697192288196706376) (lf 1679437) (lf 1679437)) (node (lf 17181819056) (lf 118757322850326) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695883) (lf 100064886702132) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1144016568389681196) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 134702523744288) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410180837560) (lf 855785095276511268) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48930482233367) (lf 1116994971498381370) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117051) (lf 1144024264971190324) (lf 140200686117051) (lf 140200686117051)) (node (lf 136354006204616) (lf 12349145096) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 114362363281476) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1026940570868416602) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 9150449853951027707962) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 828744804740546580) (lf 1876195) (lf 1876195)) (lf 3391829))) (node (node (node (lf 1105927) (lf 109960491499544) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 981896874993221656) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849541) (lf 9150566957436944203852) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 93468823470106) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 119856096297012) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 954875276826345516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 13154295876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 118758262374436) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1144019866924613643) (lf 12550660251) (lf 12550660251)) (node (lf 9371806279240076607646) (lf 1035953265466703924) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 118756383326216) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 3422904355) (lf 1144039658134208523) (lf 3422904355) (lf 3422904355)) (node (lf 8412670170696942895236) (lf 9371900854828492554298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788370116) (lf 90169885884436) (lf 134155788370116) (lf 134155788370116)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 139647037456408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1144039658134208536) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 8781388857392947822624) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 1117019159478976556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577716441) (lf 7305577260705321746440) (lf 16577716441) (lf 16577716441)) (node (lf 1148553160883421374) (lf 130853024677926) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14832328845) (lf 1035937874786959432) (lf 14832328845) (lf 14832328845)) (node (lf 106115288670369) (lf 8412580088802280210486) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810645) (lf 6272613637970259607564) (lf 1810645) (lf 1810645)) (lf 3391803)) (node (node (lf 55528894341157) (lf 125351036813336) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9371846814931498893376) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 107762072190996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 981884780365135896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211803272) (lf 9372062987713613070400) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114718439) (lf 891813891356016662) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 119856096297004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 1026920777309929516) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 1103478675661520916) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 7453232293481722200100) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 954865384644313146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 918839882200645684) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973385241) (lf 828753600028393480) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 13289062470) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 981901276059746388) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9371927874227233570870) (lf 14161633475) (lf 14161633475)) (node (lf 5973352481) (lf 855785093665898508) (lf 5973352481) (lf 5973352481)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 9328492568) (lf 4630683653) (lf 4630683653)) (node (lf 12550791339) (lf 1026926274868150296) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 8486529204579442917448) (lf 59928551710789) (lf 59928551710789)) (node (lf 974965) (lf 6493992588950267789338) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 105562176487476) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 981890277923356716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1103478676869480486) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 7453340379872779288612) (lf 1007725) (lf 1007725))) (node (node (lf 48929945329673) (lf 900825487650652224) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309487) (lf 1035940071326974004) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584825608357357961290) (lf 7305793433487435923464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195163) (lf 114362497499206) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 1117012563415990362) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8043681238323460374586) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 82473304375316) (lf 15504007363) (lf 15504007363)) (lf 3539285))) (node (node (node (lf 581639) (lf 116557292929048) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 1144026463994478616) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 9371972922318135263308) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 12349292570) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 126452897726516) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1144026463994478636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 16443490398) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902398014) (lf 828759099599880230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698373275) (lf 954873081225707592) (lf 14698373275) (lf 14698373275)) (node (lf 175926223028256) (lf 1144040757645852724) (lf 175926223028256) (lf 175926223028256)) (node (lf 990912328639266970) (lf 81373255860236) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 15235063971) (lf 1144040758250029158) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 8486529196882861523002) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 7010510426915794632724) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 106507) (lf 100059182366731) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 100059182432300) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 855785095008075808) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 918834384642424884) (lf 105016045559963) (lf 105016045559963)) (node (lf 16577667223) (lf 7305586267904576503816) (lf 16577667223) (lf 16577667223)) (node (lf 2105593) (lf 12349423658) (lf 2105593) (lf 2105593))) (node (node (lf 12684894349) (lf 1144024265575612488) (lf 12684894349) (lf 12684894349)) (node (lf 9445602264933595545776) (lf 7822320307239519846454) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523604059) (lf 6272631652368769122316) (lf 8523604059) (lf 8523604059)) (lf 3522875)) (node (node (lf 125355399856260) (lf 100059182432280) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 8486421113790339317824) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 111060607123476) (lf 15235375275) (lf 15235375275)) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 864793387331960856) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 8486421118188385828936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 7305766419586253045782) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590002182) (lf 125353654517804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 864793387331960876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 134702523662358) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161204) (lf 8781397866791225835556) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671546515) (lf 981886979388424203) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672815) (lf 1116998268757737524) (lf 69823216672815) (lf 69823216672815)) (node (lf 8120901705) (lf 828759097586614280) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 14899675230) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1026937272601968724) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 9371981917422762115126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585318751787155488) (lf 12349177868) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 100064886702104) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 918844280247222296) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 9372062992111659581512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 6272640667264605274138) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 109955995041803) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1144019866924613676) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1103489672657010736) (lf 1744981) (lf 1744981)) (node (lf 1711434936395595868) (lf 107763145932836) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10330573015638421454856) (lf 954868683447631936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140200551866527) (lf 1026937269984591924) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825607806998102042) (lf 7453376393276635529224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244321) (lf 114362765934666) (lf 3244321) (lf 3244321))) (node (node (lf 4362346513) (lf 1144034161180262490) (lf 4362346513) (lf 4362346513)) (node (lf 125907571875973) (lf 9371846811632964010042) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 828750302298767380) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 1630343) (lf 119852807421963) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1117009263874179096) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 8412697198885266473044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 114359544709146) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 136348770959412) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 1117009263874179116) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003002018649834406036) (lf 7453115184498247565320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304358887615) (lf 972878685722574886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797013) (lf 981894675969933323) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 7822257256844736544822) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 6125012663782550487052) (lf 6241869901) (lf 6241869901)) (lf 3473717)) (node (node (lf 12013887651) (lf 1144050653250650123) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 9371981919621785370682) (lf 13893181639) (lf 13893181639)) (node (lf 13208400238163494748198) (lf 7453250299084138692628) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539301))) (node (node (node (lf 1155211) (lf 105562176487468) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 112155286732844) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 9371981942711529554020) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 12349341728) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1026920779659116598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1035927976698888244) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577716423) (lf 7453178234893030866952) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 107763951239216) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 954875280517398604) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4765294659) (lf 9150485880549023481910) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 90169349013516) (lf 14967070927) (lf 14967070927)) (lf 3326271)) (node (node (lf 3154436131) (lf 112155286732824) (lf 3154436131) (lf 3154436131)) (node (lf 114912455614661) (lf 8486457142587358347328) (lf 114912455614661) (lf 114912455614661)) (node (lf 15168258218) (lf 130851816718356) (lf 15168258218) (lf 15168258218)) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 136347495333912) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 9150566950839874437184) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 6272631657866327261206) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217707533) (lf 112155286667275) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959857203) (lf 136347495333932) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 1103469878763061256) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 108862389141536) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 1116992771199516683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846779546229620890) (lf 918836583665713204) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108007568621060246) (lf 87970057289736) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853150860) (lf 1026932874555457612) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13356277955) (lf 8043735279319965663286) (lf 13356277955) (lf 13356277955)) (node (lf 17114587295) (lf 7010528436916257636364) (lf 17114587295) (lf 17114587295)) (lf 3506497))) (node (node (node (lf 1597603) (lf 100064618266635) (lf 1597603) (lf 1597603)) (node (lf 162730942431240) (lf 1026922976333217816) (lf 162730942431240) (lf 162730942431240)) (node (lf 14698537163) (lf 8486457146985404858440) (lf 14698537163) (lf 14698537163)) (node (lf 16040730801) (lf 7969885235038023893014) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695889) (lf 139647305891884) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 1026922976333217836) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107603027) (lf 1103492969715548186) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284696) (lf 7010555471708161441828) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13745439023113) (lf 1035930175722176523) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 1026930672914726964) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711885013) (lf 891813890416492552) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 7969885260326791331908) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1117009265149542484) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 8043645209526441345082) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806307) (lf 118756651761676) (lf 6778806307) (lf 6778806307)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 105557411430411) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 1117002666804314136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 7453250302382673575962) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 116553870114827) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 1035937872303685676) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 134705074077790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 8781559996377811468324) (lf 2007229) (lf 2007229))) (node (node (lf 10404224882845061103626) (lf 1116998269764829248) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9371810785588751548574) (lf 1035947767908483124) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 122610245066955) (lf 7674755336560062316552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 130856380121176) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 8043735281518988918842) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076771388835266596) (lf 6493992585651732906004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457))) (node (node (node (lf 110510650499205) (lf 136348502523928) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 1144034160575987736) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 7969732118148251156512) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 837769595577647158) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1035953265466703916) (lf 1531963) (lf 1531963)) (node (lf 14564352199) (lf 6493920521460625080328) (lf 14564352199) (lf 14564352199)) (node (lf 1153061708850118846) (lf 114360350015526) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12684845205) (lf 1026930675532202056) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 7379562420672666271798) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853197) (lf 7674539165976971395084) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 3557138469) (lf 112155286667288) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 12349243412) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 900819985864507416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 9371972915721065496640) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2089199) (lf 828759098526138390) (lf 2089199) (lf 2089199))) (node (node (lf 112709673787525) (lf 116557561364524) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959840803) (lf 900819985864507436) (lf 3959840803) (lf 3959840803)) (node (lf 5436448841) (lf 1103466580496564236) (lf 5436448841) (lf 5436448841)) (node (lf 2089207) (lf 828753601907441700) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 900822189115768890) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1116994970222805044) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 7305649318299359805448) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 936856486981271620) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1117004865827602443) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9371900852629469298742) (lf 13624729795) (lf 13624729795)) (node (lf 6376071201) (lf 93467883945996) (lf 6376071201) (lf 6376071201)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 139647037456395) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 900825483422728216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973613744) (lf 122055857782806) (lf 15973613744) (lf 15973613744))) (node (node (lf 1302663) (lf 102263641554996) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 900825483422728236) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 16442982432) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 882806693040783396) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 1144016568994218042) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117047) (lf 954875276826345524) (lf 140200686117047) (lf 140200686117047)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 118760409858116) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9371810782835944980538) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7305586274501646270484) (lf 15369789635) (lf 15369789635)) (lf 3424597))) (node (node (node (lf 73735) (lf 112159246352408) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1026932871938015256) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 7453277323980437848090) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 125353386082356) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 981896874993221676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 16443277380) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 122056797306916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698143899) (lf 918844284206678088) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 1117018059967332404) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 122054918258696) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260715)) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8412697184591615311930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134155788370084) (lf 8781388850795878055956) (lf 134155788370084) (lf 134155788370084)) (lf 3514795))) (node (node (node (lf 109960357789828) (lf 9060122668) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 1117019159478976536) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 828753601639006240) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 918834384642424843) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1144040757645852716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967054487) (lf 8191020976244990836744) (lf 14967054487) (lf 14967054487)) (node (lf 17249067257) (lf 909828291207708714) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805747853) (lf 1117002666804314119) (lf 10805747853) (lf 10805747853)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 828750301761896460) (lf 1810637) (lf 1810637)) (lf 3440955)) (node (node (lf 11074289796) (lf 126450682658840) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852103) (lf 7822338327135587500096) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040878283) (lf 7969885233938512265236) (lf 16040878283) (lf 16040878283)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1026920777309929496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 936849887629803542) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 125351036813319) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 1035927976698888236) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 134702523645972) (lf 14027448525) (lf 14027448525)) (node (lf 2023607) (lf 7674593222366639472676) (lf 2023607) (lf 2023607))) (node (node (lf 10256524826167014998022) (lf 954865381221548043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956063) (lf 954868679756480564) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526426865737) (lf 7010510420318724866056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 13557497930) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 981901273039798283) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150611981338590085174) (lf 15235375299) (lf 15235375299)) (node (lf 1585318752055656528) (lf 909828289194442764) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3457353))) (node (node (node (lf 9463472261) (lf 9060122648) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 1035933474257109016) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 9150611991234194735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 828752501724708890) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 105557411659787) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 1026926274868150316) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 16443031590) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 7674701308757696561188) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233353) (lf 900825483422728203) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911309471) (lf 1117004865827602484) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357961242) (lf 7453367386077380771848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 8191327255104513048646) (lf 3244315) (lf 3244315))) (node (node (lf 4362346527) (lf 1117012562409111563) (lf 4362346527) (lf 4362346527)) (node (lf 112713432342661) (lf 8412616119798322495546) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 1122439) (lf 116557561364504) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 981901273039798296) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 9150621000632472748108) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 7453340374375221149722) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 126450682724363) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 981901273039798316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237781) (lf 6272523563778688778248) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544365527102) (lf 7305703377987562766374) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073901723) (lf 954873077803057163) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 1144050653250650164) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810525) (lf 6272568601973985820684) (lf 1810525) (lf 1810525)) (lf 3375413)) (node (node (lf 11476983971) (lf 1144040757645852683) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9150611983537613340730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 7969741118750436147220) (lf 56631493189671) (lf 56631493189671)) (lf 3424613))) (node (node (node (lf 221195) (lf 100064886702124) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 102258474123308) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 9371981937213971415130) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 891813892027105312) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 981884783385329718) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 954863182198259764) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967005383) (lf 8191029983444245594120) (lf 14967005383) (lf 14967005383)) (node (lf 17249018049) (lf 118758665027626) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832377997) (lf 1144024264971190283) (lf 14832377997) (lf 14832377997)) (node (lf 9445602264933595545760) (lf 8043681236124437119030) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523604047) (lf 828752500785184780) (lf 8523604047) (lf 8523604047)) (lf 3211583)) (node (node (lf 125355399856260) (lf 102258474123288) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 9150503900445091135552) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761226) (lf 114359142055956) (lf 15973761226) (lf 15973761226)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 3288637449) (lf 900822184887795736) (lf 3288637449) (lf 3288637449)) (node (lf 12175202411205714526218) (lf 9150503904843137646664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 104463671476246) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 126450682658827) (lf 1187979) (lf 1187979)) (node (lf 29140480991253) (lf 900822184887795756) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 16442900502) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 828755800930730020) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 981886982677020730) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 1144019866924613684) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973286937) (lf 7305703361494888349704) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 107764890763326) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035944471588290644) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 9372062982216054931510) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585317652275527712) (lf 1071957875780075532) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 102263641554968) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 954873077803057176) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 8043735291414593568844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974931) (lf 7453232287984164061210) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 109960491499572) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 918844280247222316) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 1103490772168654896) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105589) (lf 7453376408669798318116) (lf 2105589) (lf 2105589))) (node (node (lf 10330573015638421438472) (lf 981890277923356683) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200551833775) (lf 1035944469373550644) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610379350227) (lf 7674737322161552801800) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211559) (lf 118760812511306) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808763408) (lf 1144034160575987723) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377247941) (lf 7822338323837052616762) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162520101) (lf 7305631310497920057364) (lf 59930162520101) (lf 59930162520101)) (lf 3490139))) (node (node (node (lf 1677795333) (lf 119856096296984) (lf 1677795333) (lf 1677795333)) (node (lf 4228243495) (lf 1144030862041055256) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 9150566961834990714964) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 118757591285786) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 139647037456436) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 1144030862041055276) (lf 136352328261814) (lf 136352328261814)) (node (lf 9002984002601856041108) (lf 7674476113383164837896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388959) (lf 12349390886) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805797005) (lf 981894679258415176) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 8043618185729653817398) (lf 106115691389089) (lf 106115691389089)) (node (lf 761941) (lf 6272586616372495335436) (lf 761941) (lf 761941)) (lf 3506485)) (node (node (lf 15235113123) (lf 3490021400) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 9372062984415078187066) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526567) (lf 96766955749396) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 1269899) (lf 105557411594251) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 116553870114860) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 9372063007504822370404) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 104464342564896) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1026920777309929483) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1116992771199516724) (lf 102816351084699) (lf 102816351084699)) (node (lf 14966907031) (lf 84671522357256) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 108863462883376) (lf 3252619) (lf 3252619))) (node (node (lf 990879889287708812) (lf 981896878013235276) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5033730115) (lf 9371846809433940754486) (lf 5033730115) (lf 5033730115)) (node (lf 17114587355) (lf 8781388846397831544844) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 3691307043) (lf 116553870114840) (lf 3691307043) (lf 3691307043)) (node (lf 110514274869385) (lf 9150539929242110165056) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 6272586621870053474326) (lf 7315693645) (lf 7315693645)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p31686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc3f547c58f8a1fa23e1c7e70f851bee40486fa8d7b205c35e4811902a1af2406c80d0d791fd640986bc8fdf204435e464f8fea193a380c7ef0c9d002638080088dfb1bf400446fb8df6002281dc05b207540ae337902a9f5302047d44fa18ce23e827ccc0811f3110ae041842a812b01f404a45cf8ce6173a107c05b041d085e02d82168427016c109421180b6084210ac05b042908e604082389ecb02047b244dd8cea13721f2c05d07c9048e02c812280e3015c03845d38ce6174a2e8c6730ba1138e33a84e289bf19d426f44db8cea136a270c67509c101b602b806c8d5319c4354507d8d0e1a9a83dc277204d41e60d0870380b21c0a82fc07720bd41de2dc8028a0eb1d743a9c7ed0ea505fe1b886ca82fb05fc364817ca0e714a47c4423180f206541758231028d1ce601b80d11ef908c639c8230a0e31624837c4b30aa91d3e30786eb8de21baa39cc74f0e711dee3e2877aa0db00ec7ca506b81ca049408a506980fe06ac38b506783d63d8a832c1a10175418e0e781f4a0c30f7c284471d88f618c204ec71d01393dfe01d8f7ea0bf039c0a3505d81c611e405d471781c611ec05d4493813a124c38b505b8f1e1e6e404879aa0b3020413280ba8f53065403b80e9055a1bfa249c8070f52124a390c7210139415e3678324a0ab13642965053869e0a02828c71701391fc640787f10c9d413e36783228ef31f9c3bc47378e521cda804c009013a402437d478d8fee1e323cac77f0f294136020904b83a207ba38cc71901394126135862a837f04ac0df470f8e1e1c52801c05b200540ce3349032a08f09ec1ab504586260d4a821c81d0edb203c3b641bf809e03140c681bf022a1ca439e474f8fce1d3a820c0d5050140fe3fe8784a07b01040c2503b84ce083a81cc69d206f1af43fd880f10191d1e3f687468d3f19a4253851b0ab61a7a384c7090f65400e1339002a06b3e8c2cc50338cf21a72818c81d0f73203c3dc474d8e521d327eec6050c591dae7ee876a8ffb1ffc3fe471f8e3e0272817c52705c91eb640787aca05b19bc14382a29fc70d4c7f1876aa0570a1c1505029851a0c6c1774819903620647f6502788fa02ea812c4890b114076337901ca04701640d682bf02454076143901ca043014c38e8741013a181c104474b845e0274804874a8e1f1fdc387411780a2045a80fc12b037d1bfe02886fea03b0a847e782eea037206c3b55019816e0d32389c66f05423fac34e470d90121c4a36ac70d0da9405e334870d1fd9062e0c5809d011a1c5c4038710a02b00dc01c81848e0b1e5404e87050e411c6e38d809c8f231fdc3c84069807201a2809c08308ee02ea808d0110139403e807809c8e531fdc39450118e521fdc38d500f8e3a1cac08a46ff813a1c6c37f872902351c964038724a00b0144802500d8fce1ce2805c27305a51cd64048734a013202438c500781460a02802c0e90e87027438d86ff0e52045a381c0ed024507e6381874283e307c400881f882b701fc07a815aa007073c107406f80ae01ba800c4d902193ffe02d8273039e08427fec6790da63fee7ab869a9ff3004c7fbc02703dd01ae01e806a8e1b2064386880b90161af27acc07f02b50d1e33c8f58868b0d1c05a83449feb1bc430a86e68ed319d41d9856b09b51c2e38587689f9f3f3c3b541db83b2076c3324fad861a15bc7d6469f898e1ecc34f87098e12200a7f9c6750d953fc6048845e9fdf19ec34d4fed8cf23f4a7dccfb90ed53fae3fd8759901e1d62383c7fd0e0e1e141a94fe984f20d4a7eac2950051166e35e859b1faa2032355c68b0ce21bdc16c86aa9fcf1f34384878706a93f9634b86a78ce21bd43534fe38e1a1e027f0c6810da93f7e0dd83549fbb1c343c083549fb71e043b1c81b0ec53f662cb8fd78f5a3f5640787c89fa71abc36a475b8eb60d5438387849fa320647e7c81b0ead3f362b686ca9f970a8c7c6c6bd1f1a1d6a7e4c48b0c553f1e2b386ca9f8b1bdc7da4fc3850a080c15847f38fe6193a7e0c49f0c611ebe3ff87ae9f7f1a1437347338e121cca7dec7ab0f6f206c3db4fbb8f6e3ee640d87f89f6f037c1404fb58ce21a9a7d9c7ff0eb53ec61bc8faf84fe09f405d4fad838602440c14f6d8ca63db27d5c30d0d953ea613782389f4f159c21284589f4b165c7d1c7fd0ffe1f2a2e6c6730b993e8637786a89f3f1a0418a82b09f3b003c01283c89f37074c0e883069f33074411c4f97865a0c0a7cac05701b601a27bdc38f1ef53e4e1f78d448e571f9c3954f918cd617247c7c6bd0fae3e363ff88109f17074c0ea86648a0b1a4c282805d08fe0f927c4c6890d4d3e1e315863304d63e1624480ba9f07196432f85069f0315d42cd4f7f81b23df602b80688d5b19c43564f7b810611fc215450b8a16196c2824f7581060e247ba4f7988f201741fe838707c93dde02b847908060f92035c05701ba101c0354f75888e11dc2154f738d7a0d4c406880f0f053dc633e85210d3d3dbe32a8f6d861a3dae2b786ca9ed314d47b3c6bd0f6e206c4054f6583ae08e27b1c6690d3a170c7b0c7fb0fab203c3ea4f5f8d6215743018f5d84921af43a987ed10253d6e2ac85369eb31a743698f578ff23d5640d88189ea719a428e86a09ea319a433e869e9e9f12bc25880289e9b19a434f864105413d2e359828d06220bb234dc6690d35) (ReplayFast.packedGroup 6 0x19e403b807b0d361fec3fc87590f723d5489785391fa626cc18788d7205a249c185815506060a0c151512fa25e26843dc91310eb203fc31b89d70ae215d44d985650aa2055446b902d124d44e6361862aa26f15b426d51338aea14e2898c07700f61294256853b136544be24580ff0a2644d44d9912f0f921eb4266839b22663e9c4c5512f81fe144c89a89b3226244ba89ac07700f6441425387bb0f5e131a898c0ff2262249c289863713ae19e4895807700f21db43d684c70c9a0bca898c5690b2206d4289863713ae19e41858155030600fc898869aa2670e6c1d190d1138944c607f863713ae19e441580730ff61fe43d68f55098e3f4c252830f0aaa0c0c0788299085200a2897c51301fe18dc4eb807700f216642b88575136612cc89787fb0eda1eb4263864d223b15a4179911d0aa144be289863713ae44b633c869aa2571fec34d51298df21b2a893c7c90f961eb4892c7fd098e18fc34d51238376167a31bc6f10c6d448608584e0a23f16c42d78028a23b0554493511b82aa44662598550a20b156c88251178c3602ea88ad03f06a918e6287869a8c6f18e431b856f1316180c44f5111861e0d5231cc6370c72249c18586cb0ce63f2231cc6370c723f264e28601113d18e631c89a10c6e1aec03b807b00f2235c44f82870c060bcc4c587730b5a183c3df85f7220a10944d946398c6e1a3c33a86cb0616227c3018601131627141df85ad0c1e174437385f904de3e6231bc07700ea01e431b85570abe268433a86cb0616235c44f8927050e0bcc88887708c6f3f2431b89b30c72249c18586cb0caa05542bf8550a2271af431d869aa2231d4c887c1e7049942762d685ce8c7318e4359807700f2235c405828720360bca31cc66f11ad18de3588fc90d1e01dc03d8639220a14e429d89a10ae218dc33a86e90d960c3c84e910e8c7301dc03c87c10f6e1dd440586390cce0bcc365830b124d443e03b807906160bc44934fc980ee01ec03a856d0ad215bc4d089b31316441430787bd0f4a3f24220510d8c1e1b9a885c28705e5442629586a6a20f40dc34d46e18dc20c0a882c4a70a75440e00781eea2031b2422c50ff8ace155287ec04503e91c963928710a1f719cc0fa50f98b6617da87bc71f0ef60c8287ac57d21e712cc2a750f18d82150c2c4868f0dcd43be3328f8b005216bc0fb50ed83320ab408a417582ea1b2a875c30b060d43a62058070a0ef16ec83b50e781be0712872c56f0129438e34886e486e70e2c1e4436b86e60dac36550e188f20f9286fc10d0ada060a86ec4ab09b5436e83a82489d8b0d8c1404ebf9d8a121475f50d986ce1b2a387c70f0119435e0d78122a1ab189436550d38c421b92810c0db204143462d685cca19f183c2fd50cd86ba0a0285fc34906960c2c85f506580b24192865c5a30b8d43261b180df2179431e05c84a2a18b1bcc37350c38ad61b2a860c2eb032a051a85fc293060d42f61348280a1770cac05d50b98c521b2a85bc26903621c5a7c2c1b11f0942d62d985fca16714943b4c4ab0ed142c61be83d4a0f7184405d41ad835a016483d50af87160f32856c5630d793e1613b8f84a15716b42fe47238e461c52854c0d90389429e14382eca14b10ec04650a38ad61372850c2a10eb21e0c1a9509f822e1cac004509da036202a84dc387079142663618632a12f045c39b8148a12b1f14305509381a60712848c01903dd423e0d181c4a11b3e2c0fb508b890e0e1c1f25089804607ba843c03b1ef9421634786e4a10706b43815081832603a408b507f805e022a839c3b50b9941ae7c785c6a0bb035c2298094a0a31ca408b438d8d7a1e241aa438b871a0e2c33246dd84ee1b741a5502981b2408601c8f7ca03b20443e68596a02f03842514ffd887a3f863d388108e831d04395811a9f271a5c16b4f898d2e0b3a16ac0e704610b36166865d05a93d6e074811a9037065c80246d58d5e1b5240bc2612041062e060818a8a0b1414283423184b608c23d4c25f0f5120563579016868f1abc1a348138ce23e22407c18d20d5203602e905c90131acc80e48078d6640a23ffc04503dd1fde3578ffc8fe71abc7f047ed87f23e4a032c04f00c914f6358853c8a731ac429c45358d6214d22e2c66b0b89171e33585c6828f01dc0a3422f80f208ba0a4c07702910f5e02a83d6811701d4045441f80f6107a1eac05507a90f6602a83d88413014c104411b80a2046a08cc051023104560288114883b01ec20e408d80ea0232152c66f05490a8e33782a2854f19bc15344c98cda1322266c66d0999132e33684ca898f19b426342a18cde0a8234ec6690d391b4635786d085db1acc176453b8d6214ea29bc6b10a6d1fae3588f5a85e71acc17942f18d660bc2177c6b305dd1a8633486a0898b19b426246d38d5e1b4a36bc6af0dad052e03b814a8b9319ac2e445c18cd617022e1c66b0b851fa6338907280d3016403447e78ffe1fca3f0c7ff0fc11d9e3ff87668e631ffc39847d78ffe1f5a3e7c80f10191e8640787a08ea3203c3a846fd8fee1bf2391c7f70e451e2e40390508f131e2c3c447758f161dd23b0c78b0ec11d563c587548e931e2c3a447cd8f9e1f323dfc7cf0f7d1ece3e787b28f4f1f3c3d347998f9e1e623f1c7ed0fc51e963f687a48f2f1fb43cb47d98fda1f62380c81b0e011f7e40d87de8eff)) (q (ReplayFast.packedGroup 6 0xc344c384a71b5615a444a49878a26157c041807d00fe1a6c3fd88030f5a1f344c384c7098a06d407f859f030a15bc4448873887610bc6cb483590ee15b441a866900fa01fc186818501fe3dc443987fb0eb240b26d5c08300fe129425385551129354e33a9128913b020c040889c9a170a8c675c761100a1a6a4c3c07d00fe060c0be856901fe474444a489d8bfe42ac44e49238b8623ee3ec875c91eb0a1415148ad8cfa1a7242bc69320c120f604180810c0242ac491441b8d6619a48db88ad107a37ac81688570ec223d435e8dd70ab223ea20cc4190836402209cc13905c125f6334831b068d234e7c6902a90bf1fec3ac902a90af157c334851310221fbc3d9912490a719a442b88f5206e3dc211ec083010218044c34139a36a02ac04f8083001a020400f86f71efa083c1868e3306da0d7c8e78139116607bc439823d03d242ac469423d810208f209cc30d1c660d7c37b86711f9a04e211ec23d10a60bac7488d0b043a3a9a429cea11c0e0ab474641399c6606d403e801d001a007c03f810d030a155c2b7856903de04e44cc885f112a040c0f38dab1b8a0ab46e44139850a04e4421891902060a8c71a91d282730a1409c902d0542214c08181e71069214e0f3888e82731ac433787610272214c081897d19d6223a429c7610d62214c41a8ceb8c061af209cc75f0f66027c0068f7d010601f409c885710a620d425381e70996372c21b8d5282731d7c3d987330272474c447806303ce25646d5852919d5474e28a91d1894e131a8e7c07d003a003403f88e7107a22b41438deb05461d7c3d991cf021a23d40c285150abe15a426384a711f5473e3388fcc9bd701f403f80ff020606142b688f49baf020c03f8565239533ae6f5812f055a375a09cc13919d60ab46724deb99d604bc6f551cd898e437e1518e358ec21ed2719c07d003a003403f90df02f908f603e808100fe356c719823d1c69472e2568554a3931bcc37451c78fea1f642e04987a156261a8e2c0830102433a8e0c67d2381470e8df82b2a3571d848d551c185661a6c8dfc70b100946de04180810c0246da8dec2871f9546ee2ba8536a373020c03f906ea36f42ac48051b5803a02a409151b38fce207a8d8cfc9098946be3078630a35b1f543e786430b8546ae402869ca35309b40eb8210a34f099c8d051a583ba077c33251a38f721f242cc51a1839e08428cfc0df06da0a02237c46f070217641ec446d80f611b43c5519d84be067438d519b8cfe1b4a8ccc0df232f068c05d519581be464e0d280ba9f3309947cc51919b3a00bc6f3481990321fe27b0cf610d39462602c9188a31f45b405d807f060d4636334918ba06e3d428c4c05d0a15461e219808ca30b01140864147832603a40a3518384d20d0a8c0c70d011945fe3e68810a2db020413780ba82ef09cc107417582ee05d26d9c0f91eb11d0e02887429b6311fc8b64daf9b6236cc2758daea02306348088118a2fb06a417e826f068545ee17e8fa8a2f30c3c1148300a2ef3ecc3c25175864e0a4c1804f5786363d447ab8fd2a2e310bc2cb51639eaa1b428a0c2031db5443e2d185c293a316644e2c7cd104126ce3d7881e93431bdc36548d78d16219637a86a88c6f219431b89d10dea458a44fc4db0cbe1732432c89f136618dc4e889a10a1e156489a88650206235a4d0c5271341262e137834a924f12b426d489f913e15a48b8489f80ee01d403c830b113e235c493828705e61dc43a9910f0c02180c4e2898b084a4274855914122e709c47cc51718c6e27448b7c67122d545b61c783e487a30a9432585c6878f0f1c00983d0a2d71bd4365516981ae02528b3c043089e45961c483c8a2c718dc40989d0a2bf0a143b082a09f931ecc40849d78aea1da62ac85988c73159425684dc8c6f18e43fd86372066275a31cc7690c723f223b4c76d0faa18e44e2876900ee01e48af91630ab215842af89b31316268421284ab21fe13840aa839b124e0bcc32585c0a2c718dc4eb866922c31abc3e7515f8c6e275c33486af0aae1f3a8aec7ad0faa17048adc649098945662b183a3088544c625684e092d70c4c17846398c720e6c86846398ed218e43fd87a10f7225ac4d0855f0a261eb4262864d0eb216b42e781e30542235a4b5c63713ae01dc03d807522b244c489989b30aca13841cd83b9077e25ac4c5848f087d45662ab85590ac226cc4c584ad22af0efc27046398c7225ac31b89d722ab19e428e869aa2a71a5c28651518d2e0b4231cc63713ae19e431c87690c6e275c33c869b0a2626848a7c3b9229b12ac26f514b850a0c54159511d895613723b4d11d0ed2157c4d05149877e17423b4d11d0ed215844c5476991ae21948a489b3095a44742ab80ff0ed21fec3ac902d124e05542128554a293156488e47698c6e275c33c869b0a1e148c3b4896aa28f1dbc7d9902ca28715c42a851418c02271489fc5ad0bed44be1878302a23b44fc4d0851301fe449c07f912f227e26842899141226a26cc2cb857122861fec3b687ad098e193488e51458ace10942a7511d80ee01e488e513d8ad244f28a1c63713ae44fc4d085132259450689a84b3136544fe255912f01fe18dc4eb86790ada235c43285210d361fec40187590f9a40b42cb89270ae215d44d9913d82aa1542897d12f0a42219289dc3b90b9944be07f863713ae) (ReplayFast.packedGroup 6 0xfd478649559e92458c2948954a2c71a2c16c814292ab1bdc7a485eb12aa267402c920907e2015c67c83e91a76016c68d86a30036002c00c916323ee07d41e68d1309b208646788d21024a0db4683516380ae482402d83f11a361bdc24580170016458c90782030a4e04348f888f0a41f016402b8cf900b6346c48182ad0c660d74699520980ba015c0318d44a40f017402b8f3b07e2353a4aacf4911d6016c00b800b0d12149c4aa88bb021a040c6ed88bb00160064101896923ee258c0fa81eb1b99428608184cc9d0b017402c83f11c4e04ac7424fc58d123f1276bc28521413a4e02e805b00ae3464749821f1dad47ee02e80590a11458e454820311a93f1e47d82a09b7b02cc057805d00b236f42c445eb8bd63d2634486a69c5f017402c84ab0a11385e37b87e89b83481c41d4dbd89661422096cd2b025a33ca45ac741116a33a402c805719df049467948b580b21d0402b8d008e831d0409581311b591d066de81271c0117ae2f588b50a5233bc6e08cf70a4e01643a08e170262049c7024e17916a17ac2948cef0a4e370467b8dfb0e82370c02c8db48e8337ec02b8cf119ee015c70b8d0684131d041044e1780b2015c0928cf89bf7005c005810c9b8302cc057858909da19c443286a5241202cc0508fc7094534160938e1699df149c6774cf7815e028418681c499df37ec2f548cf919e33bc093812b1b81233e02c805719ee233c6824dfb80ae005c005810d1a9e33bc0938dfa99df016471748cf824a33ba44cceeb1e7617647a447c7a2c61f1a2f5c8b50bd622646a9883b116a21b42878845062a1fcc41085270f9a233c42a4899816202bc02d8059059a1a2c169814305260d222f5c00b003207bc45a886d0d461a9428791fb241e484442282d9107620dc34082850bd6484c36845eb80ba016c30285eb10c6080c84e88991d35484e909881ca42309e4436805d00b6189c2f588630cfe486c41d921124323f4a908c05b00b2484290dc3150fe648661a992158f12208a907c837241e211416c883b050a1a0402b92150fe6207440f87590ece0a84158821b242f08646905215850a0c3c18d883f06120de40da859d0f92484e3ac82a103ce20c2907c05b00b20d3c16d920f24230c3c18982d7052620fa907c05d00b6483c1a987811eaa3f4c36b867f0c0a17ac431520f84f620c2906c56902aa060249ac849037624d26dac12b026236d2905c05d00b618542f551f1820633c245ac8b50dde48248f89204a413002c00c81ef23f5481e1018862916b1bbc05880a10502481243ec935108a018c02b800b003222d40f7887d03ce344a902c60f0c59480e41b902b107d233e2af859690df233c437889983ce07ac44c52018ad21b2a8ffce35205947f602d805906720a4c16b5091801642428fdc05b00ae352c7738e7784363b2270ac05d00b2015c70a8d27025639da7d0c6851f413a9610e821b1d4947e610d8d4aa3ef017402d91f58b5617a28f9c05b00b20cbc16651f18dee189c7df868506ba3e828f7c5f30bea17928f6c569030d475689b810c8f3b00dc8ea478d8f1a1e728f5c48707c947a637890d2a3cf02dc05381c48c3f187c8f2c5b30bc9478e1c4842aa3c31a4437345498a923d628efc1db041d1e7e20f86090f8a1e7a8eec30b1ed5415e0ce826320ad3d6e0c98f5aa3b70d7c1b48300a3b312d41cb8664a3af09641045097832603a40929096a3ab034403651cf878a01142e851cd8376472688a86a0a37317bc33251b782820bba8bac30922e9233e0f481e7119d45ce3fd87d50b81459618486caa24b185434686e4a16b180c21e50618956402634b86649c1f17fc7074ff5807201ba1e8c3a107a21324324864d0b8e23ec15143d18f621ed43ec876107a13ac632582a49d4318fc32091cc9d3f1a4419791c89c1f0e7c2e04dab834645b26bbc5ad215645cc2fb49a7884a11724c8c5ab0b991e9e2d185ff0b8210f43d387da9267173c2e6804922c911163fa87a50889247e34b8502923315642ba853491cf0eac1de8028915b18040f4827b049d20f618a8354905b020c04090b4847b19bc469422d84063b7a115c5ab028b0f7c2f441438dee1aa209cc7ef1f660a82044ce0f1daa0ab477c4087810e36ac496866911ce21ec41e88ad01121fec3e786af238a24ca044c55f0ab224646eb891e810f08f46d58139134e106c4c88dd71372228c416808300fa01cc0068081003e01fc85589cb11ba07dc0f68e371aee3ac474f8143028a0224043822b045a106220dc56b0835269e11e8dab1d4204e4041807d1bd6020c040849b2156269a746c68d1fe9269e4b989a711460084006801f13960f340f983a11d193a9e37c862c9d4304e411e8dab010602048558991134e228c010800d003e272c1e781f307463a360f48eae9c0f07a42e44dab8272354e37b899d8d121aa2356c5290d5926668bf85988c9f193c43bc7b3098920d603e801d001a01fc0868184847b20d411e88538ada106e1868d52847b106c11e85570abe15648dc8998847b1acc6d588530a2608f2429c0830102214c30090ab133908f60da86690d66020c03e88770f9a167c2458f510ff61f3c301823d1bd715bc22d4dab861a38ca4c3c6030479106e186841a911f183431648778cd21acc40188111ea246da41ac13910ee20d4447489588761332447c88f0cfa))) (q (q (ReplayFast.packedGroup 6 0x1c2638486a0a47f017402c865f0cb2143291ec68f10b615d4436523b8ec20a9a91cc359246f15c48c452358d3a48c67f582a2800f001c3fb522180ae47f474583ef1a95485e1f683f31e5d47f61f983f11e81459610d8ee8a12f18040f682a720ab23ec2e4501184f20874749500584523d2a7f9c81920653d1e2ec88629dff1a147da4d478036002c33a86730799337e00b800b0cea043221bcd47086e337a6fec15505260c0a6efc69123f935062ad91d099d70fc478a479f99d640b2382c4d91bf50fe62b590dc870b190415143838ff61d6447a42af9e6a0fe479c42ab9bbe37f2003c5d904c21c6c3c883d9000e0e141c186ff055e0aac239c69b0e021fe220ec7090d350d661ac921308e617ac1ac83e700ba015c20e8c8b1a4e350429684d724460b92239c5eb06b202cc057805d00b6016402b850f0a3a144477f89a3139e142c9158e2f0b121a5c31c8905083a080c68c441d86b217ac3cf841d0a1e14742888eff1346273c71788d90d2e241415382030eba1d1c111441d86b205fc7a3841d0e0a1764239441d87ce17ac02b8e8b0a5a135c6a88d4b0bd619d4311841d0d953a2e02b8d4c8e0b016c02b8d1a88e7098423986050bd605fc1ac8e8b07ce017402d805900ae013467c8d4d2416063482a8863105634ec0dc837d0e093d1e1ac921c9e771a844334e8b8b3a1f2c3fe8731027e3d4c433479f86b2016c02b879f1d16189c7934f378b56173a745c3e70f3e02cc05084a300ae3a2c3148d2d00ae3cdc2b78c8d0d953cde1b3920c9e3f197c32c85089d1718b474586f91e3d3c9e90b8d1a9e3f17ac1724e8b80b6015c68a82191a391e7e02b817f1a95107618682e487a7168c2e043598f3e05fc2f583591d1610741e98eff8a3a14444d186931c5d10761f380b301420fb41f98f2f1e823d14251842d088e107479f4e8b80b6017490583e70bd6415474583ed1dc63cb4313821d1df93a2e02d805d24163cd477286271d0b087477f43d380ba3cdc82d86931b790d663cf817f06b20f4a666c4a319ee0714228912887a70f9c2f5909707a5181e37c916487a7017466880591c52016c7728f3b0bd6013479c852d09ae388c74380c50256218c43388251fde19ec3fc88031eaa1f342cb855910b615fc4368fed0da2181c80843598f3e05fc1f385eb0166028402d8059009a0fb41f98e8506b23cbc6678ee31e5a333479884a30a5a15ac7118e83018a04ac4318867104a17641e990111e663c7c1a386e310d9388e7138cf722510d661f9879f02fe0f9c2f580b3015e028482a8f4119a6128c22883591d1633dc89481c486b30fcc2f583e71c461e7c82a80b3014205fc7a084a308a6369c05f84471e7e11ac03d845119a6016c7748f4500b20fb4742804d0256218c2ec90111e8e3c9431186e30d9636f434b83589d0b38b482a8e248f3f05fc1f380b30142016c74283ed1bee376c6f684a3088e10b46fa846b07023c9c6fe82610bb21e7a793c05b1bb6377e313821d1bbd3c3e3ac82a6883b0e0423580b3015e175482d85890a5e10741ec4e8580ba37ca740c56b2239389e05780a10389388e6f38e2300ba3c6c1f98f149c470f9c2f5805d0a5a1364701cf1107da3c526f7c3ed1e1d124602e8f1482ff0174248817f1e2936fe03a802b011a1c5438887290f16080408a417fa00a0fd41fc849107ce17ac02e8059244205fc6df8e8520aa388c0958e809b7f17ac05780a119ee07140b983711b5e3fcc7934daf8ce61b2a0bfd221200a0fe424883e70bd6017402c8daf1b7e37bc093817f1c4d37be2489005244201641fc8daf1b7e0f9c2f5805d1bde05fe0bf852c9b5f04c40958dae9b7f017402c8e03024e36fa0bfc675015e028467b817e9e4f017400d800b0a5a0f347935221a00a0fd41fc8491091e0f9c2f5805d10ce213c35087fb10021fe43ea87e31eaa48849188860a2af12ac2b59156a4633ce479483bf0a59488691888632442181430a886d246719e436852318cf6168c2ee821b0b89488602e805b24171a4c2d985eca40f10942fb5011855a097c80850978a3a147c433500580ba124402b8d448e0b1c141ec449187e20fbc246848f09220f9c2f580571a5a353429683f100ae17ac1f383ef1a9a0fa469d905519e2481c90780b3015e028484b86f90de207142c48955024a401284bc5eb240e015c1f783f11a9a0fa469d84d507ce483c82a8cf101ca016c68d8c8d091602cc057862b0d9633dc4aa818d024a4884802825f0b121b8c699500587e2015c2f583e707de35341f48d3b20aa33c49078c8d240e02bc050900512aa33dc296817f838a15b40bf5005831a14bc0729097022e33fc393854b0f3640146a4505b8d1a482a20ed05b083948be1898feca00b0e0420e419383264012916c0af002e47747ac4359816202bc1ac522b8d1e38ba1acc3590695209e02682ad04be209c80852298ff6489e3ac82a0a44b07ac81552238df23eaa391c0af0142071445a4107811a1c8c0835221904a1d0a90fcf0d1a4d487602b8d2ca427015c67852118abe1662907c05900ae33e24aac0571a0d17ae7a492090d4a17ac4aa848b0c66483605880a10501482637a899ca3ef0c2c90649559e9225548fb8529109147de6a989550dee17ac2458671091e18cc42783671ed5381e3008e06916b016402b88b4a3e3156436a4f0d87e2) (ReplayFast.packedGroup 6 0x14b20b9c17302fe049c412811b07da001c04680e501fe0f9c05980a100b6128c86c852d0bd63a0c771819b08e2031410e87431dfa09843138f3282ff001c0468173023605fc09280ff07ce0c8c415852c86470f9c02b86711bea122c191417f800e02340b983e710c214b42f5817f0ae248fa430c0ff105520c62b684e082ff015c29388550b9a21841d08d3a805b156c25384c4800f05fc1f38d4702e6001c01681270647015c6a585411a0d00b604683230a4e00b404683230d46001c0bf839b0a1e017402c88550bd6157c2b8850d094a13143d687c90b3d0c8e1f3808d0a5a001c0bf808d0a1e05cc072805d00b213542678f3b0ff6200c3b687cd0b3a167c2b8819b06461564286872710b61a5c3478735223620ec436814903fb201c41f400787360234287817301fe0f9c09281fd0a5a3cec3fd87d5000e455c4308e071061001e0b98125011a143c0fe8f3b10061f34400879710ce19a41f3852d099e06340bf839b023602cc050805d00b60164251884f0ac2165c2b884710a1a1a5c347886d0d5e0fec0038ee683fb05cc09281b507ce351c1cd808d0a1e00b402e80590036002c35186a50bd615c42c68527247e14341e683c910aa173c25284b3098a48b43da876112aa1b2c0fe86fa92ab078c185920284871fec2ad84a704850dc67fd86d082ff05fc08d83f107ce023401689551a8e006c0058cf706e2321492083c8990b351c7b5437186e2389a3c5d17f0b3d1bf632a86510a1912460c6849086b31bc437242438f5a1312046d237011a1bf40b981270bd6219a046c3e7016602843c584a3085a046c37e83f302e6049c1f880e501fe016c02686a110061f3490b8ee904860d6479f8da708d60e0405f808d0b3a066c6df478ba442046a382c05900ba142c05980af0c7248ac2c446fd82e63a2c094805d00b2142c2b885eb0a3a219a37dc0ff02f91246065874288af1bc436544538f9a1e1a102c65b022b198c16b402d82e603fc01688b500ae046c1f38059040a33cc64e83ed07e2384c08a8d04840b05cc01681272439045605980af01423332016c057005a34b2046c02f00ea03940c6808d01821c5438887290dfa1e2c102811486b3002c82e402d82360f9c05980a100ba0fc401680bf1c063c646ce8453094507f600d800b08ae1242016c11b07e23c6402e8e0307ce02cc050802d1e2e111c251402d823605cc02d8edf043a3bec02c8e1b01ca00b4026807b08d60e040fe872721da3c2c1ac8e7d101e063438282010e350d6605880a11d8907f602c8e1b00b63b7c05880a1009a1bec0ff81fd201e06340cc82811cfa0d8c7854117831a039408b43238336045a08dc05d02363c52121c01b0016111c7ba86390791046e08d83228117090c045411b86b2046a415c56d2001150605980a1094615bc71144639e520fd479a43598162467a191c32300ba3a1a191c3230237046c02e835886470c8c05880a1219a05cc08d8463105603942a0834f241920ae02e80591c51150602e81bf055a3c82248c4d5079111562b3845a86470c8c02e817f1e250c8e08d817307ce02cc05084a30646118c22a85410ade1242382c72901ca203c0ff86fc8a8303fc362818688ab02cc05083e70946017422a8cd1092342e402e8e8488c7017402d8ee487b3039482843238236017436386c909220c8c1acd09120223a4c10d8ea8864702c4050836f0501046e02b805d00b233d40b98d270236340c0c680e5024a045c395872707ce0c8c69f817f8b2205fa191c0b30142128c216870d00ae017402c8cf51a06039402d8d19009a002c00c81b919b6114c2258d351a7a00d41bf807b0012071c68790d103ed0aae03c81c90df506e6017808d8182023208dc05d00ae016467a80e519160f9c05980a11c4e33dc1b8811b1a7e3dac251411b9c4e0d3c02b805d00b233d41af8d310332016c68c836d1a3e094c156811b0e5a1dec19186cd019e06e437f87a900ea33ec0af8cda8373015c02e8c8b016602bc23384631a8634f42c485411c45041e01780c1020d062e32f84e082e7017402b835924720aac3828e251e8e32140b98ced1bf6135c911902e82e7015c69d83e708e2321405980a1094610b402d805900ae01341be8cf119f205cc0cd8d071a3606e431386231a4237ec12984d70d9605e4670816700ea00c40c58cfe8373017402d80572416354402682610bb2218c41583d90f2206e438d52138a5a43662b59001895613827a3c70524393896155870500ba015c6a28df59a760fa46a54df380ba016c66fc6930bd1321602b8017001619d40868c848f3715bc270470587ce1e6c155923906b20174701805d1be615c438285271bf51c1666f805d00b21c126f6c6930a19209e347886c8f371e6c1f682ab00b237b4413812b1c49209e66f8e8302e705cc711479b85560fb41f88f2d00ba016c771821d1dfa189c9058f471e651c1629684d109ae1434911869705bd001e02680c5025620944338827000e21b2155d23907ce02cc050801b00161c1415583c909b21e6c1f884a31bed1e6e1f3801b00160f2426c9212855748e400b800b20020aaa237c78906a50aae921835905561c121b7c36f21b10aae909842d08e2016c6fb8ddb088e37d41c0879b08de0aaa3cdc78f0f36107a921c70500ae0fc4678470580ba1c146f9524189aa1b2a382c7052471)) (q (ReplayFast.packedGroup 6 0x4ce62d585d0a55b1bbc9565337a066489e7b187fb0c96489a99ac6411f8d491692286a0a66720147a8533191f6443a997c60110494cb62b0855918914cae293907ca653149c26d532784ce18b2992c5590ac23132991c2e106ed4c865c98c07062a31e297cc1ed25f14c7e34a85b70cc94c762ac8c70a637018c09f53198ab22d1a98bc56b01260f0422f518b8cd2462c5cc53158cea15ac3035313891e165a988c5590ac22fc2987c64d12314c3637891dca61719a488353098526408a983c565095a136c31c8389260b011c1e5530381fe23d2980c923054d164e18a93010b26162c1aa92150fe54c0618a8f5124e61fe42c68f550fe54bfe2b08c54a5fb15942568049008a138297dcfed225f050489752f98cde457a97bc27b1ee54bd633886f523b94bce33882930d161992978cfb325494bbe32b8606a5db1be43154b878ab22e1a975c55915ad1c1e383869ca5d30c5476b52e78fb2380a972c6010f9d21de43b87da9fe315bc7f852e38ab6158c62452e1841e17b296fc103098d4b3e3b092cea5bb14441d084c4a5b71f5c3c252d980920f3296bc56f0c0d4b5633d928aa5a7129c8d84473850a11ca968c3a322b94b3e32082a0a59b040c75052cb8cde04e2964d0df09994b1e2b187f48fbf1f7c3fc5111836a4442962c601258707b4960c5a30cf63d8a95fc2850d061c027f4c30f1fd14af63578679251541268248632a5771e2482352b98b42078c2e751b18cda46c295bc30b22dd4ad60f69229a4523d4294ec30b02aa4a72959c6af0d794ac624d862aa55f12cc28152ad8d0a1b92955c67b0d394aa606d8280a54f07b4952c28505413b162b4830b1d8948ee91d86bca5471bd431550039e6e482c31787ed20054a8618489a0a53f038c140529d8aa24a6e32a86caa2bf457c35e529986120a4c1938302a52f4a5c15250e58a263a8675090e4a52f1934265529588ee120c318529383d6443a948c75f0ec21ecc35e864509954a3e2ff8824a51b0ce434886e8a51719bc883528985260cdc18052878cf219fc63d52859f1e170a914c28524514a0e3498664a50314742908a42a4ff02dc1a54fa38b323e8c34d527d8d1e1992890c56b0782448293dc6690cd62d3a93cc311239949de37790f0a4eb001c4ba4971800e25c2939c315239949c6334866f11b1114e2298356a4df0094009810ca4db008c7ac526b81fe0a8a934c2850549499e08182a28d3f040c34f526585ca32c2931c64d0541498634083150da5497e31e869aa4bb1bcc372525b8d2617b27e7cfcf214d46f6359866f2379496618990331f72429a92bc7b30fb53fae8168feb20653d9e7b39104872f0e5c1c485cca33b467440f52559fa21b4a1dac3b51321439634d87fb0eb21eb487252538c9a131a928d2290d4144d63579134870b1f3c3f787fb1f660e1434e524f8b56492a7e4cfc90995493610c85daa4971a1c2f252499f660a9a923c7570541491678787faa487129c48c524196322c5c58e8b1f1f77129c48c86791f7548e6014829b246f12dc332522b894e48ac882522d81ea142a915cfbd0989488625b811f22a5487608f84b701f9485e2ba8ff28927033c2494fbb9f761a72907c6510d95343e1ef8d0ea41b144c26649a18ce22682901cfa30d41442e8858fcf2055206640c869aa3fb0c4c5eb441d883a13128ebc3b708bd0e0e1c18f50a3a71ed43b088f4a39b44547a8519d8ffa40ca8ccc6690cda2d028bfc19f0175455e1e1845ea26b1f3c3fd9032a2670c4c40448bb800e22ea892c5110a2630da88dc4cd1c6a0a9a878c6850dd143b682186d2a1cb131c32682a2a1c71abc33c9106a19b40dc35050c58a22144c59550a58a26145450346fb836a1bea847c52123993d5e3408f568117032c04547a7873e1e9a830c053233941460d590f09a07122c68142ab80a60aaa817c55b23a5269e2b389a6a04719d48305011818642927fdc26923313e062ac9132868f19a41a34ee38ab23e02709c5691dc534f62b28e1283b3076469e4ccd835633327dfc3150fe53e5e2b4911a9ee3156c89a480f80a2203a7b2c3091f2d3d1e2ec86369e7719a47b84e098de6382207dc1ab01f53bfe3778efe913b180c44e4f338de24492794c6ef1f7d3bf61368f649dc705542a94ec582aa154433183069d53149486e4e9380ee01e48854e8b8d5e1fd2742c6af0d6226fa741c66f0d661fd2712c1ed0499388e07f82a69c27055467d4e0d839e083a704c32f23c1380e0f48601221d37ee13382149beb07a43008223221e36fe3ea87449a8f008c00781f49a871a3c8624d3f86160c0269ec2b9042534d60e782129a63198c1694d2186be423a68fc48903621b8c2c44d198392475a687c68f096615fc2814d058afe4462681c3f108c51fb634a85ab0bc90abe1578d4b0fda3532157d1fd055d152663483a318ad03ee07d854883e707440f94cfb895a154267bc5b700510dc633c837099eb1be43184ced81f615347ac4cdb8692438c1a14ccd8902152c2c44c9d81ea408a645c5b9084617da642c6930bc92556133821090c317fc2e048258cf6168c8b9869c8a83158421f417f80ba016428988670a1605ce2b885ea8237028400590e4811b15bc0c34007800e0234003920e811b016402d8e0d043642447044007823605fc1f683f1000e3cb404683e702e61504191c6750ce2) (q (ReplayFast.packedGroup 6 0x3b7a26ec56d1e9e00a408484dc9e9b1ed43d9876110063d347a98b2ca94715c48ce5385a946144c9c24f939a3e16240d78f92a8eb51d45e54b5fa4c20c4c2ba8b5ea8ef1b5c8cd857518e951d65e1839d1775090e3509475048651da876c31321da0bc29c0d38117194de69bc8beb0a222ffa9bcc51326f1528e61e851118d92d969308b65293319fc5cd4b65a4c22d943695491a25a52443fb497da93244b43fd87ad005a2dac4be8ba6a94330546098c011812090c7f7549f86260bb276ac3111459347676a8ea51a390e2e14e838aa93b011c086549b862a2d961898b64a9332da44be8ba4a92f15a40a78554a92b15d460354938ece207aa48d0bb0ff60c4c3d68b5d005a2d7aa47c313121d523607880f30cc90b3e17282cea91715a42a74fcfa0560c4c7e75489838a05f2a43c85f206552169dd916f0ad210aaa41c28d2903080c7cf547fa8fe40ac3b088050d3a40cc33d8c12a8ff2e9c5d28fbb175d51f625d8550a8f70c4476b45d78bae1c028ced19d246551e6180814d0db951de9288b42a8eb49445a550bb862a1fda194c329217551ce533851918654c060f69300a8e32b2c29189f2a8df51bc28b851b13c951be560852313d14f46253855b27a151b634985e6a8d7415415050d78a12435c281533783da4cdaa34c0071101519e0aa8554a8cb29942ae8a52a8c70b941665461814a028c1a5545f95da07b45a9545d80c6353a237c27b08dd516e134834aa8b350ac746545786723a32a2ac31506a551361d1944ca8a70b6c35452638ec2498a9e8d3d110154ffe9ff824ea8a34854369544f86160cf40a68302a89b0e8460f544b873e381aa23c3a3288d512619d861b0dcd511e1d08c18a88b06ec2cc5335850a4cd494554438aea50f2a20c6f91f5e0dea99ac50f266a137209cc66b02714cd607f8fca99ef4cd42e145b58d2619942da8cf6a87f0a840a0864d0a6d50ee300943aa85b19aca1652fb894e1fec3fc87b91eaa4bec29b543d8df21fe44018f550f9a3fb42cc830f036a4c8a40cc679103150de1858155286e3e5aa1dc66b03da1fbca1cc7d71f660a9c15080ff0c96500c27054378b02262aa1ac50f223950ce292911c8fcf0a1434087e6881b0f7c20654318ea21e0aa17c57514c94336289855f0cd64332a16c1ed271d50ae37886151e6618b485b862aa8531bc437354278b0a1b92a12c6f123c111ce33e8472a84708a412454218a26145450c541f81fe502aa0ec6f52809506e1ef920aa833024c046541785b63e82a0ac0ff0ada502aa09c55722dd499e1429266a8230c2c9e252f183da4bc2a07c55f0ab23182a06c1410301502e293911c93a327447e9540983d62a22a03c1ed04f60922a02c6890a4e3ed290cc27b2431494e28a81030fde3f2c3d79252a72f157c081923aa347468c9cb54038736171a3e3c7c70b312e1e2af8b86a5d7157c97554019f7e3f4495253ff8eaa1f729fec55f0ab231727decfbd205d4fee2af855918454fe62af8559167537d61018df4a7ef03640c353f59fbe4fce8bb82a2a7e3080c2ed53ef8022008c086413983da04e29f6d3cb272d472e2b6815523954ea608193a8a7d706ec4f653e982aa4d9a9f3c0d900e1495e1d1802d24ae17229f2c181030600fc08653e382064b229f0c5cd27bf01240f753dd8a3e30a29edc0b70945350e1388d42a7b306ec4f553d7896a49f21edc4b507b60e62871c66921c54aee0dd92bb0d794f5637a87e8a7a712d433253d18f6e14da4ccc1bb13314f3e1ce848f0a224f367ec802ca7971eec3d7802ca793034c9e3c0430309437e08190df205d4f162b4916ea7870e6c01653c191ce17329dfc0491fef3fdc1e453bd857a0c024c5c30713160c0a90dc27b24354eee2b7916ea77315842af8b2ea76f1f3c40e86d0a76b1f3c40e86d6a767158489a53b1891615c42cb53a58b564e929d7c103205d3ec61858fb0a75b186424c862a828b1a4c0a253ab84ea083a9d4c2851f954e9e28d92cca74b0f7c64253a38ae21ba29d0c1bb06ad4e4e2af9392a73f15c49cec68f26a93ec60a681631f614e6e3d287b0a73315c47994fa59f4a1a6a9cbc4a70fd5034e0c0818501a602529cac4f90cc94e4e2b08559187d4e462b08c16a71f444c3b082a10c8e190488351bb894e46ea9c6c57515694e2e2bf8f96a7130c2c2b79352a70f14549bb441d8c9a190420e51578ade024c8ab53858a3a30aa9c1c52114bd4e062888b7ca6ff0a1433e82b0a6fb09ec1a950c5a18a2cac2888b40a18b43149bdc51d16454de628e8be2a6ef291c2888a5c9093001c424401580fe00549b0522b8ab648aa9bac29b06014dce2ac8c5ea6e303847f8536f8cf219f433d8b9ca6db14744fd536b837649ca9b4c48109064ab29b3c30b21260c0c0d18180a6cb19a486653638ac21564598536186060c14040829aa6bf01fc0408304a6bb12ac93e429b85320a6c014535b80fe01f40c24fcb8cde3f2a9acc32d06ed424e0c090930309444e4029112a6af0c042f88664a6ab1bcc19686e8a6a719cc22b53518ec2158435e534f8cf2342a7f0cfe121694d3624790b4a697148428e8a48a693070c1bc526b894a19349355347a4321b4a9a2c1e705414d0e2b6932989564ca29a0c67323b949ae93584e0a67f0a4c19c8302a67b0a4c19c8300a677079c952528b8cfa4a2a969c6b125a5) (ReplayFast.packedGroup 6 0x17325adc5ad16b617325d1cd7729f253dc0e894fc96b7546ca86912d100a1e2482e950504864d34a478ec517460f141d887f91eaa16b43398083271a173c82585f90c0a1fdc9308313276654245ad53b38cd2180c9d9538daa2a42729a6c3c5061652cca5e80b3248253dc0da815503052e8e1cd950d2a0a090c762912d0ff61d643fe86690d5e21f4a59934d082e44fc30283710ae2533498887ef0c062c545d1938d20554d363d094cf0f421d64a648b15269a2c4aa67cba317424d362b0934ca9670f141d8830b297a020ca67829b29f205541834ec58b5a173489688010f2e16b41cd83c52966173c9f0904b2a2a17e430283710fee15c476290230c51533e0418237053613747a684d929ad52ce5588aaf091e0fec03189e2a46f1a4c91b54839aee42725b2caed15562a64a4187650e161db44118f4b16ca08a4a7754a180fe02041835495861e4df2a3bc1e71639486636181869f270c4c9be4f458abe15846224243848654342d6951b0b9e173420b8933084a10840f193e10736012482581ef0bf2073c3068f4516ae31b4a0794cf020629ca7a2c605243251dca4a94a10626526c5e8852d1f2615d47a254a1aa3a525658e9495175a539ca59547795562aec18994e0a4330c2c1808307061e0504a3b94a1243253c237dc1410df553c65ff922b180d528656e922b15c549b693682388f17180c24785610f15523e43e8007291e53c2920c87d208e51a27a6c08329fd3a962c48ccd16bf06c41814a8b8d8618b2314c31506262a2a237c31305dd10762af8ab2848718a4a8685ad2a36173c2e684171266078c9f0839b0786111c21281ef209618cc31781cf0d861814306841d061e0c042378f4d04863a94143952a88df0c3c0f1912d0cf21fe47aa92412a422d7a20ec7f7281e5284350824308de1072a95cbd3005a2f32a94c55f0b3d549e11b802902a2060c8889360aa4b157c2b08beeaa47027c0558280883b107456f55178ae252faa84d221201151f60a9947ca01312cc8045157a0e2154a808c0b9202118a6a82950d0b5a54244be8281093e455c31486250b9e412c2fc4629aa0a542482e950d0b5a25f4140849f08be0e6c22d84251f6e401c9a086290b9e078c8818f4d1eb23a940be80ff248918a6a82950920ba54342d6897d0502127c22d9341163e545c33986cb084a18a489686790ff23d5489c86052a462d7a4bec26504d617e2314d5052a1216b44be86250c52173c2fc9157209525f6a82950926822c7c4be8baf884a546a58fc5ad1e6e18347cc85f892fb5414a8493412a1a25f458f8abd0d42079c3fd8759175d25f64be950d2a0a54249a095170b5a548e2e793e1234e548634b82ce92fb5434a829509268216b42e785cd1f320e6c2fc860512f954262d686732a121b2c3128933227d54261859508aa3f099411c551da43251da9edc0a327b5546e2d685cf2a0252f2a8cc27b044d401e05a9006aa13542484e5517a98e42f2a8ad04b29f1544ea7c9511a096543e2d69500a023029c140403180624042a86c6f9061a19cca8286caa7c319840e993e0aa174a6417040f5834e03d409155098b5a24cc6bb550783523d62881c02322053f7633c912d0ff23d547ee86d2aa0b16b42b78569213a53e4a81d04b2a0301242e654ff871200a2a7ec0b9047153ee305877f0ef953e62d685f90bfa1844a7bc3970855537e2898a22a0bb417437c830d0ce63f3482e94df29ea15bc2e980432955537e82e94f50ad215bc02081ef0b62537aa7ac6f9061a36ba1cac3950855537e826804103de009ca6f85fca9e71474a6a54f1a8d24df443e475b8eb60a82a4ccfd30fe65262a77c6050bf114c63b687f10a620bba8ccc66f233151fe1398210890b12141f25241a8fe49028a5c681229553b65ef8311173d4e360f3938ca9d70c4c1aa54e98f7a1d4c12354e79fa240aaa70d4e1068e51dc40e88230eb21ee43c494e5054240ac326891917a153969be8a86a9c34e14a7086a115e22d5c5ef94e3a6fa45dc81554e18ff620143ac878906a65384815827b1559538613d8a88a9bf0254053842aa0bb16b482e85cca9bb053c2a854db86160554811898aa9b30424a6bc15126cd53565ba851316f9247e296891ea38719e48e1912ca9a7183431754d18d2a48843324b71a9362dc2a67cb57223631b2a48c31316b12ebe58f902b175d3a965a1802d16953a3e0f3910a92fb52444be4d1d9a3a34247528e8ea99b12b4a45422183ce0882a65c5130a3a2ecaa64c1e7205511be2378804a98f02940518348a0bb010c82e80d5012a0a0422782652155530e27284ed1f15459e34b9236a0bb417431794c322ce17bc2e7804303de074c0e7879d20460b74a5254c58bfa184c11c54c3808652f62d685fd2096173a910c29529793f569108fd520454176021905c8a232b242888adc89eb13d42748664a8e351c457854c181ca06faa5fc4b3291552a6a3793869a3b52a468e54bd852e00a2a5dc47b094552e613a8210a96f144c2908a3ea96b3bdc79282eb1cbd52ce36886d70cfe2f6c1898c10a96316c42e753dd837615849ee4b71975a0c6c5b854af8a3e29ca9eec48f0b3d4e1e9c393dd26ed52b61898fd320860bc2a55c3c90b5e173a623c55f0ac2311aa54c21f04323452a53c8e7096f1a5c25b82970cc92d7e3698b5f0da152966968efb043a))))) (q (q (q (ReplayFast.packedGroup 6 0x46244c485890ac2249c2b283b9138617fc99a48ed8cb61a5c3478689115e3764003867711da23ac14288fd129e43642b580ff09b6143c685494f915e1a2434b868f1bb223f400388ed11d625d44a7856111021abc00386590c064be42e6896291fb1a3c476868911fa006c00580bd079523f61cd8007077e258c4128601110123b63478697016602bc29290b323121c142c480ff124e0e6c1dc88ed050a48c495548ed91da4a3c47e4de99f1e21826ecc8df115220dc2908f3b117614948599189118215c42b0830d287926b60da897f8abe144c7d148af81661a3c05788af231252542c448af8d1e1a4c34b86890cee13b445789cf0baf2364482828513b6268c938805d00b6005c0058867021a040c4bf85d71f2e26d22ebc1030d5e15d49d784a71bb237c42eb87aa92ff24144ed80b1015e017402d8929069a40b418d87571baa37a47aa85d9233522be276850f0d1e1a4c34b86890cee197405880af00b625fc45488c511be235434d830d135a0d34457831b05c245024d6c55f1f2e23242ba92fa92ff19dc287869b0d121a3c34b830d292a25fc3fd87ad135a26a49d7886c935b1564a21497f8cee143c34d87fb0f5a1d6432c8651132a157c42d8103241a40b41cd891b0b9a4b5c4d683a312fd525618686510ad244a2a45c68f00ba0164259948aa91f1494717548b8afe1432a44d26129263e7aa3ec127024a341a68acd150bb2349aa3bc529231151d61468311056151c6307913ea8cf017402d80590d2a3b6c9f9c66105ad022e017808aa0a311ec8284117824a045a9a6c6f326994f4e3789448a79715a4a33507f818241fa878c6ef21e14efe2b4947c97a71abc5e949278aca249a93dc66f24f5106603d84189a7f0a6469f500f80a2403a40dc07710354b9633592e4a767165c4e28fd2a35b19ac8d653918aba1fba878c6850dca09dc878538d807201b288bc0470791409e0709026a22b445434e46198c32445a9c0c26b23294d66199833101754d3618493589bcb4fcca754d2b9bca34ac0938e18a69715d43f952d3807a01ba2f6c5f91dfa17b293ac07d0106117292ac07f01061552920c11f0a1212142835167823e0b4a8b2d22122cd44ce03f807d013e02a4a4451078122116a00ac30b00fe020405480ab217e005287ac5af07621732783c5691e0d4376a5585d2a0f3156c969505d86262c127f0c6610cb20b427eac31314153c1ea45855521ea06ac05d4f058abe4e4277cc47709453b6e34a85e89c4f0a6c7134e75a9e64e02728c3bf21a1389e2b694d90051384614b8f5899df53b460a4bc58be618ba5d1c5ad1265234e014815126c11bee9ed85888ba31a5c9e945059d9a45946a643f3a796490a05ec0bd058f264479b85ab00924eca121c31324aa40aa0c9c2c70cc905c6309897d0c6102f612180bd269652bc61e40bd817a090c2879505032602f4a868cef20ba541412193870a1e05c40c9c3bf21b902f66778243017a51c49a588d2817b33bca8682430a1e541482e8ba3017a249c9bc90c502e212cc28886af0b5a17440f18d772266105ca3a8fe082e34de486290330ff620143b687890df6532a05ecba30d5e33bca8682430a1e541433985ad178a375c256863907620f14172806f017a059c0b885550aa236c42b8819312e24d34a84834529363c146918e75026e0fcc52341938b5a173c8258e270bf102f65e283c51746090c287863900de543417283b1095a375c2d686af19de541482e8673297a36c42138fd512e24d3428281830aa2405c0d281c52a12029405e80df298e41e410a949b1ca23be47828d231db63c1c708807708ca04bc12981928a0b12b46eb850f0a093f565d1950d178a0f14a8294bd084e36c4121850f076212b46eb85ad20ba14140c19119202e15c42c081c501be18bc713c6052339141666691890a0a3f5407a4ba3974633be12185ad19de17341df938519de5414121950d20ba0f0c1df83af297a4e1c9bc830b206620143c48e27030606d41aa9241061e4d82713d033100a1e24041830b0a1e33348c4829b2a4e0c04a4a94a899df5414a86905d1c4e05546774e278b5a0c2c0c181851c4e17447cd87fe9c4f011ca5e83970792389ca594cefaa1a54142d685cd178a0f14a5994bd016653da3a0c7411a0233bc6744feb850e11ba37dcfeb050e53ac37d846e974716b45d185cea1df0c4c5ad4bc58b5a4efc2e74b5b83ce538a3cbc23b06a5090e2d685cd16b6543412192752a0a0e6c1df83c529664e343cb8bc511a72d5c62d8bdf0cde079c30185610d66234a5e2c797095a375c2d692750ce6173c0f1910327c243bc33b869b0ff61d648838b3920562f12883c6690c0615849c791070d662c423cbcaf115aa2b2c350848f10021e5c1fd806313e54e3612183bf27192f4e35886b317a52d6e1218b5b13223cdc2d583c52767412c76246359eaa18d47e94ec58c1a17e25b2c23b214d2d6e12185ad1d8a16b42e68b5b04865434a82951b0d5e25c4a59934d078a0ec41cd85ad0ce6105c041938d095a2d943578fe106264ecc0f3913386263f3c899902b045205043ab85f90aa23d5430285710dad4ece5958b3729ca123c2b087830f4242d27f0cbbb161e2f0c247866f0c0615847f04b65aa122d929c6c3c527194d3658e8bad15762fdca3b866f2056180c9a84b5b8b5a090c5ad8ec5877e) (ReplayFast.packedGroup 6 0x4796346861523c9500e6d890e108b50a760138025053945262528649280620c20c5c56b077e062c8a454e38d765252a28c02902b24d82855c081010642aaa10c57f21094dde189945129d54d6e18988e329d5476e33981f0a35709dc2fc4c87990e2d02832c4210bed3dfe2439064990f0e8c59b41cb8cae1b1ca508086838f071c0e582a08ccf19f48d592a48983194ca8643dd8c960a82099c3dd0a4204ca25fc155253104ce09a813301fe145426086c50d8e12fc0c344c18cea19c45a0867318ca07ac26086730cea19c45a08c6503d607c464444c19efe32ca25fc739190d0f76a10867101fe143c9ad867514ba130c25f84c1140e4ddc3398a6b03d6219c328865529c629bc2d185c50fa61f743b0902b1456199ca7783dd0a06476c1729504a3b7194c8ed950d890212242fb51db8386195ca8280bb046a476a1eec6570ce20f7466482e523b6070c11a80baaa0b19cc0f88cb0a84319c433a9421214a27faa10d4210a26143c33a81eb2a1a541452d550d8cea4b0430089e8aa0b538c28e8a3ea84319cc33a8e4d8a262962333c7b70ce219cc53585a30d7e199c72691f70282299435887eb23764afc2b88a73251a508281bd037255553fe30094aaa9fb16148f454f7a24a3192a79d125184953c604080830bf947ee35f862b209247ec32886551f0e02ec2438502a9df194432a81a50342141aa76ca0703da29aa9adc0ff0d8a1b1c9ad51fb8ca219548fd54e5894218caa71c6510ca60f7c2f286550a06122428481af0d7e185ca7194e4a9cf29bc0818b52a9cb016407f86c50d8e4d6c05d54e3894218cc06d8412a9c31a5416b54db83d6521a9f8c68327e1536630786ef2546385431654d7a28237ec31654cf8b6618742fc54bd86221acc7b954b3882e43e2a57d48d005152ae0f68cf6a937457489553e9a7d24472a4ac1eb19ed510e30e8e08a87b15ac1df84daa2cb4594014538189124e02709c4251c2546fe34785870dd13c9e18d867d131246fc8194ed98912120487c4b5f83562d7a755c4b30729262610189889d373a6c7938d129d373a6c10e821b1d553a6e74d821f1db14cde33c8601266d48ce33a85650d95385695690b71e511e362ba9232883f15b470a43a586fe107c3c683a4a86f2a9c0f58a76a7d3011c26d53a386360a341764ec58b663b1299ac60d21f1409e0408271204d393636386c50301304e03c80771c992dbe6098bab06362dba97ccf4b06223f8a94aceb31df6086476f483da42a20f2938c01300d938660f381e9169d29d653a8afb03ce2a5253ac1eb03d229d209bc9cb114607b446e412d825a04dc0958e18858b085410882c503b548f67c590fca4630c340c151a5a34a08e2913d1a51f510f5e1c0846b07ad0196015806485df0a341774d5f80f201dc6af50358b9640d21c5c027004a0e2a874c0dd21d109b601d85cd03e9075e0eb826d041d4836706803b014a3df28dbc039021946ce631851318f5466e23a84690b2d0ad60288053056943fe21290fea28309d410a50d98aca341267bd0d90c7a33da86cd2270d3911ce3378472a06b01240fb4fd1a3663f4a7a6c48108553b76290851313d139ee56e851513e139be2b5845e8bcf16cc2f34e159e9e136a6f8d2950c2217da67dc4290a9d273e0248f4c938f15fca5f436583b6084a0efc23903be17da1adc36506b61b2a392c1b90e4a203a4a5c5ad0bf1251e7f4863091c7271c3c1487d8c1e17e2422c56519f5209e18793a28e0b1f342b885988baf198c18141fd8d1207f42eb85210e0a211434781fd0bae14842878697231215c4436883b0e470c547f945d78e0a1c8c2eb81bb10cd1b867e8902c8baf1c14391865d016602bc34789db0bae15c42c48697286e24144948fbf242a53aa33bc65d0cb6055489e830b0dc107f638281fd0e4619dc2f580b1015e175c27686970d1e24144ed834b062a0b74784467783fa15c434485d78cee1a5c349868f231225c44e785250bad1c8e344894683fb1c1400b800b0d32209c2b881fd108a21f434b91890a4a0b7c086872283fb209c0fe923d0d2e19dc34d88050f121a6438280af0142016c02b81bb038a0d5c16f8d01043a39ba0fec5690cee1a6c3fd876d104e15c432d85510282238c0dd894b0cb61a3c89e81fd10d9238e41386770d3620143c48355061e15c43a7865b0ae244f433b869b100a1e241aa88e324e60c4449748e38cb615c489e869712120c4c4714969851a46da4a2c5610f9d24d60678356904f1a5c41387051be2001c05080af038a1a6402d801700160b7c70a88b5021a1a4c73d81bb126a251429289691db939ee73d84ed1cf137c64138705108a206418a894b8d2e20ea413c6990e0a1a5c16f894b0e46209a4a5c68f0016005c08680ff0cee1c1434d87fb0eb2196432e80af11be252ca6d8df09c4315a49f44e1d82aa382e18583029297252c43689bd0d3606ec2ac90349be340b44974dd9882e17da4e3c76d138503ae07580e5098d270e14382ee93130a3415849698bb20dc24a7c141100d23f61f68f2c91db15b47d548af80ba016c02c8e211c16176470e47058d1222bc47688d90d121a5c48282850d1e276c35780b3015e25c429290b323121c144c6858901fe158449383b9138e17fc7e548ed915e1a2434786930d2e196c05980af1bb2001c47689d5120625a435785252166)) (q (ReplayFast.packedGroup 6 0x3ed423d953712b61aa407881af06ce0da427783f10946035c16d86f51f6a13bc272953701990fc630986c908f6127c22981b103560fc42fe866105ae0b6a229c58922ae02ea1b4c0210dea1a24354847b12b654dc1b4862c86cf1bd434486a90042114c1b3862c88a71bd47da86a90c261834272867105890d9e071836704ce0a021b4c0e306ce52ec803858920b210942fd41af81c20da40d281c4819b05f466681af01990fc6225817c81e31bd434486a900423ed4364941d2a6e19c418684e509de0c2c0b3817908a60fc423190d1247a03c40868011091a199410b82b9234a17e43138e9a891b11ec330848c81e319c4a0e86890dea3ed423183f102f2059c185802109de139418686c908f654dc01180f1291a12362d9848d09460294a63821105ad123687f845d0b1217bc803862c88c7011ca4e8025291a16b41e6445381ba4e321f8c6f50d121aa418682da87df0c54a4842af8c06093210bc97d03b3184c31640218dea008440941bf8d5e1acc5de41898bfe2afa064cc170bfe1f3a010c02121a2143c06486f50c561834302863304f241242b895370ce21a2429384e509de1aa40ec8d1f058a062437a86a90c6654dc0df940f14924eec13c836705ea2fb20dfc6f50d5218ac30686050c6606fc37a862b0c1a181431993fb042e2914520867f094e1b4440e87b91232105c88093ba842f1bd43548279042e1b4433f868116f6458c17a8be8842f207441087ad0f9a16640dd821717ca4ebc589421786ce4eea0dfcc27147e19fc9fd86d110421f342cc81bb27760d9c5f141898312309c6158c250cfe1b4440e87d51c062b020c4d393031206fc61083a3187106fe10b83a3037e28f210bcc2d183630d433f86d1103a20843dc87cd22e2490a0dfd4470746307433f86d1103a1eb49d78b20831306240df82af042e1b420ecc5270042434428780c90dea18ac30686050ae254dc7d38f0503b225b44bc895912ce254c33f83a30bfe1b448ae881c83b3032429380211f4e3c142c086f50c661a24354953f09de1394868850f0c5618343088279209215c44ad95370ce202ec7d780d5058a076416d81f1278a1b2483785ef0852542402580ff08a60fbc5f18aaf17c22f9c1f88b1288a728fc4f28a3d148627ec1f8c1e70746446a1f7cf0505eb06ec229859883b333342a1916f035e0b6c066d3f3019906be17a94c6819b19c433292f3052a5312010c6f50c561844824863312b654dc01080cd0356149c05d80d5199a162422a953c819b1bd431590490c660e6c28780c90c1a181413c85712a6e033434490251a3e06bc29381d90312085c15786d1103a20840df87590f9a4fec2cc81bb17c6458c5ba8ac126762c8a157cc2b1866503c01687b50f5a1d843e4859903762fb48b18b7f15964cec5964217842e30ac619940f187600b434187ad16fe1f248b1859903762fb210bc67f0d02309c6178b7b005a458c16b82930f6a2fa4a9a8bb8837f20743d6802d27f613340818b248313291451f8a49148219fc36889b30059033637a862b2a7619c426a85670a7e0f1c344909d0b5a4f8433240c98dea18cc1f79541019a062437a8463019206fc1f88cf883131bd43198463019213bc15740cd92b61bd43158611209218cc23180c9055e0fbc0109195037e0fc468395370ce203346998f85036209fc06a94610a4e338415482170092011c84e8cf1078e10b439240cd8dea18ac3068463019206fc1f883ef0c660abc82480cd055a346c0c48d2c819b1bd423180c9037e0fc469686f50c6618ac306846301920abc4ad861120920fbc0109195037e0fc4683818d019a119402a95370ce2062468d825f0f5233fc0d5852701760354670821700ea011c38d8cf10e52203a0dfc95b0dea18ac30890490c66183423180c9055e0fbc01091951a963a242468f871f0a06bc0d58f231c56397471480e920a606fa714c2a9055a535c773448d8dea18cc315860d08c603241578f190c2241241f795370ce2028c06a85270312085c77380491ced0fbe37a84630192550c1f58f2d07da352a1f5c3f107d234ea157c2af01b601b401e83ef1e5a0fac7a043ef87d20fbc797446389d613f47da40c992b61bd43158611209218ccaa182af1a8a118c306953701923c542938021017603546a2867103123b9410b804904363b0a10bc217078e0f341c484550b110086006802121565412064cf352a86351423182af0dea18ac30690490c6606bc0d881a5035638a472d8f150312032477241898ce2076426782c4819303240c48f211d0e04ac074807704be0ab4246900eaa871bd4a9f8632aa83036c01e806caa7f036c038553daa360f1aa9dd06f084a17bc293953992660f1a10bc21703de427210bd4c3213907668d3909d03b2085c008802707990766338868b0d5208440ec8011215d256ea9b81fd0bd615c402e8059000e25d42ba850d0966256aa9bd1c502e7183ca6c817325594a0e2559282aa6b1e2482255338ea6092a7dccf511f723d2aa98c56b286954be6f0866129e1260e2b08559130520f641e8fbeaa5b0ee4754552b8de24ac28abc0ad0152020c03f91569bc30c24a5040158042003400a4127824e37826f2c2871bc9549e16d92089bab049c6ea551d85265282a8ac6f50c59543605580a9010e0d0aa82c527079921963438864a9df020403f83090609) (q (ReplayFast.packedGroup 6 0x413e131904e9a63196c6984f13a43e3c4aa82c2730429526e2b083a30a26526aa81c6690a26540a985c6690fde4c2c3eb863d1c1d497e28e93130f921f2c3ea87fd24be383aa81c4a7232b204483c87bf232a14d2a6ed4eb207e4f42a6cc7d50cd2158470785ff0c861f3aa62c5970a6a122c20b85e6a9771d9c1584d398de634e24c4c683131152c610891a72961493e37c827f29c93aa62b68ea88d0f1a1c92791f51e6e09d470654b7840608928b9d30b0d36190c8b95233861a1be491953b389164ecaa06ce0325b6411a981c1bb0a2a48428e8c20b03c114de25391d10a6e4bf607f940ca5a3158c968513587be1a4c2558502a22f19a489a4f8f8cd6168c2ff8f8f1c1d435e81f94eaa11b0efc4c8502fa5fa42327c4c6930a113c1e7c481229d9f3c1c213896d01753aae30e90f8910b19ac3368c24910319c43448eab0cc91d2e2d6907301791bfe2b584da89a301e43a544938a1203b486b42d194f6124c1688a8f0ce203fc34489e5205a1d7c3d984d1155e1bdc7da8527061a2b0481792011585134618884d08927124c54f44d1850a4fd2249c6f510261bd426887570ec61d7c3d986ff061219c407f850f23ba2afc24985d3158a1b2c76a855715820e8c26646ff94f60b445478285155e3fd416d8fa101e22b2c0fd8f9e89af08dc0f044d194f60b449818a8e8927011c26c8f9d02190b468b18aaf09262b2c168868b055229ec07f888313ca1bd42e78fb5158a143c0f582a70ebe1d6439987b30f9a1e0c2688ac10376157c7ef9211027604fc1ab859f04aa0c5c23380eb00c21bfa268d163155e03fc26892f30376379454f4493910a2204a6c42d18d161bd41688fb488d311a424942d18a1e29ec07f82d109ae2b142e9839b09b22b041858a9f205a1d7c3d9855f0999135e53d865f01fe07ac153875d0fb216cc563910f0bfe0084a9b8abf1d9e2b2c8a2857515850b4626b8ac505a216cc56344d7a2de174c2d784d72776445a168ca7b01fe07ac153875d0fb2443c2ff93bb157d076e16882d304e6076a355c5270d5534e669c86e8a92315c417a4fdb9fb60ac281cc669207151ae1968d3926a9511e18d8aaa84471d14111543d83d64fcaa14c57f257b12cc8a248158cde1abc3e78815257a1e0c2c78354a3933fcc2c5858d23914fce33787f50d7a1f643b093f2a7ff18040f687d50eb24fce1ee85c2827b3ddc32f90fe80a30144027813ca7830c4c871912d103220142c693c0a7a3148489653c18f1253aa9cbc66f272d217e42f912ca4a7157c3379252a71b3ebc37c8e78a70f41dc2fe53138ac24c4a9b9c661052e0a549e05271850e51aa932d3590df6186291ec67b0e2534e6379837706ea4e043734d379a7210cc69b5219808e49bc1e651fd96420e8c59150af808642ba8fcc5ad23df540c2e74e098c1e38228f4c1bb174146fe188831b17d9465e23b842aa32b10bc21a901ca327060c01f8180a07b011481e51718fde190c2e051438c1e44ee34794288f8f15d43e351018c0617fc570507b804e08e41388c8a9a5707ac69582a6a0eb1094867506f85fa03ea776c03b00dd3bae9ff85c29d631f543ac8eb10b853b4e0f582870e2539c6a87909c9cd73bb4769821b1aa1341e6838e6b1d9e16447644d07a0de341c10d8e710b223baa683cd070b22353a837d1f91dcd41b65a28a811c062d1a829d3351d8a3dec8f74f638c2641ea3cdc3c10f3538463218f629a5723ec2e24cf3810612048c9413583563d62097c2931c2104a669581291b5a04d46794129825e04a46744b71a97217e2096c12d16e1407e255943ca01f41d41504fd58cb244ea7e6c60512953e367c6933a9f0f201c18d81412286206236cc31526f901ae035906d0c650d8616083610db20d2a7bfc0290b7608dc7bbc4250bf93c8e1d688309dcb157c9b94edd8ada024c1e0845c9dab0c2c761c6751f993a1e358866d27a139ee13b91969437035402080950ade488c820436786ce286c18a831b143939e61868378901f1b0490c418d831a203a73bc0a5041d076e0ed8210807b00f47be400381ba000a739c0dd00e109ae241826b0e6d396e6d890e1072617da714c09d0f8615ea2f1c5e10bc619920c9c6e50cb217da07bc29701ee064a700c3e92161082613a8f7e8007100c9388f768003000400182088e6f015c06d80ba84b701e412d871a828f3d6c39b81469bf74df48bb93448e3b1bc405d86190e3a47a268fd3870a3a52da680c5911ce533be4f68c978c06293a610c6010bfe2b525f0c5ff13cd2e7628a8bca96df47f46064b6396de2f741888b9c95372e64607831117b12a365468b6d06362ea2546c31506262d8251dcb6f062a0c4c5b146298c522a3454e831b157918a63148a9b06222ab250dc3671daa28ea1b3c36714352dc673c8d01025e3802506cb7119dd26ce7a88b9892db1604392480f818a407a3dacedd1cf51ea691091508e4b15a4a6e46fb8de246fa2f3c56f08b112362468cc48a871834315453f8ce6418a272c6bf0c55128e3389264891b04cc64b447b85ca4542231c67105ba33221f8c68706d318342f340f19d663b7c10d8d2c819b37ec0eb8ec4804354dc01080cd01e10d9e7ea8a0c85ef4f840f841afa1d23a6a078c47b278a4eec37d40cd861a1bd43448fb509ca0da43098671019a17c48d282f70cc9033601086f50d12) (ReplayFast.packedGroup 6 0x17402b802d0736103a2bdc82f08ce15c402e8059009a26f42bd84b30f86143404e869300c2033ca5b89d4816315c402e80590aea02c418d891b10c712cc093c1fd0a1902c62ba8571016202bc1ad82a9069a0b3429081f500ba016c02b87f70c0a049c48d9119247e057492d8925040622bc6ea8d16824f0b3429085751ea21fe43b18571016202bc1ad82a9069a19f40fa8057051a0acc437812702ba48fc88c886290df0aa417042cd814207d4166836d1346219c00b800b021a424446c810319c90b361ad80a103ea016c02c805710de2414166836321223472437c92913b602c405782a906360d34785435b83ea0d6c4d189b100330284433855f0a2a1bcc0da868f291626d400c836310de1ba200cc0a1061a016c02b800b003243ec68e49b186b6268c2af80a103ea219c28a86f3036a0d7c347948b0dd226d4437c5710b321da63e487ad275e23621adc0a103ea0d6c1b680a10de60c3402d80570016006487d8e9a8e0b0284379868f29161ba44ca85710ed10d6e05086f3036a017402c91f30e0a215447885211ea2200c3e6868f291626542ac85990ae21434374865506b51c16289855f01421bcc0da805b00ae07f48488d1d06c61a843748705100507d6050830d015e005c00581f527ca043417088b510ce215441d817f10de21b4a45934d1eb1218e02e805b1e4e337c4d84319851a080418c82b0907f017402c850d1f2e1a4c41f8f2710c521be7a887fb0f720284186805d00b206040a091bb10b647dc259883f1e4e3d5c43185711bd907d60058017021a0aa4050830d069e016402b800b00321be46d781f510de1b2c6498ca91912530464d4ce580b6015cab78dd119ca08646734dd18436087c6e850fba1f61b2aab7c05b00ae3714671821d1b8d55b619782d6a263159489840a18032002c02d8057014202c414081ef1d3555ae02c8057024a04c467c5569828238126fec30b1bf9559e1878e1caacb14bc21554a7837616723cbc3110f2e3d2a9c8c1e32139416e358939091ab416c46a549b8d7a190c2e3546b8bfe526a6f4c5ff0b4637a2717c5251c5d14de2ad85369a63017402d80591a62454a9e3d2070cbe45129d8c6630bbe4ae611b8306a523011c9e342ff8cca0bfc8d2526586120cb49af946a9a074d6469c48fd87d6352c47e8f3484e317dc2fe827123490fae68183eb1a893f2624b849f08a5227e94882a30c8e19347e4452b877214ac7da86c1113d45fea6b82031a35446e35d911a8b6316c40e785ce8e2f1a3c9e986f1227618ac31686e5067a1c5a8b2d26526b244ea3f8c2870eb240ac95c87f09cef144c53f47ed80fe45fa288c5130a2114fe2ba8c7084eb3cdc1e6426d80ae00ec0e7853f04ea01b473b809f014a46843f685e104da0e1c8b247ed807609d403680a5234218343f64d6580ea01ec6b245478a8e12041ca4f1f8d2e142478f86631a454836335866d18c9461e03c807500f63622831cf4f09c1348e2e891648bbf12ec25c802884db00ec0fa85ab04d909d601d8f7d014a468413a81cf1a46177c1364d239a461fb6906803b1efa02943f691a09a4700ec7be80a5234209d40e785e104d91fb60e787ed03e909d601d81cf04ea07d21ffc02f230d09d613a803b013e3df213ac3ff04ea38340e7803b0a7e015c47394b90bbe12da1ffc03b0a7e073c02b83ff1a46084405581f50b96529a1ffc1cf1a6a0ffc01d81f50b963212691cd230076418a691c7ed07fe264212cc6af0d662f7a117c1c904b208ba093c1271a45314660e8c4307423142861cfa727624512805c67521853e0e8058f829cef39dc03654af80ae00e4a57556383da08f2a04c1e9281155863578f8eaabf1454636498b868a0a6c4c5555d8cbe17daaadc6e727021ba28f6c17d23da056a902c6f124093bae300827b03d23baaaacd55918a6180c57455598c0217fc569533183d64cc491255578906478a707c5a31c1d55560a088e2a79f15d49e755538cfe15d47e94fdb9fb60d52aa8c6b10d662c2aaa7c60f25595536293901eaa97105c99a476b86221dac702531b8a3e4c6a958c60d25610e163348384aa930fbc5de55478cf62d1aaa2d221005216ec811530b8bfe4c2a81fc313207d209e3e487830376209c7ef47098e124b7254dc5751535209e413859891c7238c1aa55439c02309aa7ec50f223a347aa6ec30f22855266241842aa07f0d5481f9032a017121478f47a98156488434b900b0f5147fe8ff8d409c0b0c441774dc39b8651f470250d7a1ae44b2717c1fd1c5d1b86370922ea85719fc1214a9b86262062546ca8d153550863079420a5a317fc968504f833a413a9a4c1bb29b94b762af92dca50719d4941510d861a4d223f3c6af0fcd3806a158e8c88cb119470050358de24432135c08304d507560ea903480cb02fc032514f8a4a453a6afc68f29f9069e03a8d5e82b7069c0ad45318d6614c27d8c6f91f61193e336864e9d4b120475248d38616234a7f6cfed29314e3e337938ea19b1ac486651138cd2444a948c66d2521495e2ff92568fcf19bc3f34e258c023892a15d05b2855350e1988d42a79f157c9e7417f8a1e05fa9d6c6f1275946ee2ad91baa63f0a5498f55418dea4ac294ec569253954f6334866f169154ee6d884e70bc651b2a9ac30b2a3d543e0228029230a07dc1d8841ea43f010c1c4844f0795)))) (q (q (ReplayFast.packedGroup 6 0x16b40fe82370402234a047c0070b5a10942fe8237011e177c1e190d0811f001c21285ad0bfa08dc87f808f02b20be41e183af28a10b3605086af0d6230cc2b480a10d5e1ac461984b30d5e028402f86b11866055435780a1037e16b43588c33126615520dfc6af01421ac4619897900be06fc25682cd02b20eb41e08112859b1abc050805f0d6230cc0aa86af01421ac461981bf0aca12b42aa93070a1e1abc05081bf18721adc35a8acb165a50b42938c3c840321140d88565095a155433a8607046a0bec2fa90090695056600390ff02ae451421285671f4e127c7e48f63046a17ea047c00721fe05648a2842505fa4e1c2fd8f85093e023c22a41bf81421abc3588c33096602843578c2b0d6230cc02f9411227a30f49c28571037e2cb20ffc007061605548e5842926c107f61e291cf09c107d62449070837f1abc35880a11866017c31d81bf01fe26b48fb41bf8d6e3a820bfc30b240104a63789420824f30a4a268c368237001c2ef8cfb005104564fd81ed1485044e00383cb21fe05647bf41118cca02ce0039076814302849c5805e81630e8c5f140afa9ba0d4a050c0070d62183c4af871700bd02262dc8f4c80c308a47e6405f837e1acc02f8ba10de61ac4a108bb480bf1acc58286b300c22eec32380890eb20a840f386b10d662ed42b481bf0dde19c402f86ca81131acc0df806117761bbc35b87830f92022428780a10ae2165c245860f128e3ca2050c6b3037e0184aa78bba81131acc0308bbb1dfe06fa030c6b10d662ed40df86b70c8e18ec35a8089176612b450f85212226342c34d878901fe1fec41887a1073615fc03040898d661adc9d38a1e80c31ac43598bb5095a06fc35b86b5299a451420b8bb1087a122c378860f128e1d3a02fc30b153d01767f3859e80b71ac47b44059875a1bfa02bcd3719b1001e00385eb0ae251dc4ad8006809b38d493440198df218ca00bc5ff20b5002e37c900a800f002c4b88017000e002c00c88eb1e761fec3ac9469267622ea00cc00700161a5c026890f0032028445d80570de619d447680a080af001c005897529b602f44b1401b82061e7a00cc6970142017402d80590a5a46242848dbd0cc655b200bc8490017002c00d81fd0032155c1708867291e015c42a885b02fe15bc427801710da15d433c8fbb21c610c47d240179c120282005c01b03fa006405080af002e002c170948f021a013402b8f5900be236446280611d3e15c404481b512fe19ec46a4089823605f2030c8c9016602bc05888de80bf07f400d82e100ae01340058017291e043400c8557016602bc02f8915134626542908061011226a4058c5890aea0454467408981423a7c2b8832f0a42519c4cf867b2ad63e8a030c28701421e7c9a7867b1352267c197946680bf145408190e5125247fc4da40578ad20062026c0a100b60164149832705ad006e0fe80190d8a155c36080b300b6016402b804d0036005c00580b1291e043445a816302ea15bc2b4842b024e022448288d9134626344da810319d2374c6d68de300c2017c10081ff0222044c20c40898166006c215800b002e523c08688b5036a04a446288a91182022446441298166006c215805900ae002c00b948f021a04a428788b5036a01740fa8f510ff6200c3ac87ad0f9a4cec2cc85710a1a129496f888a83eb016402b81290a1e22d40da88f111ee040c8938de31b6e14cc2cc40b183fa006436285570d921b0405080b30036523c41b885510ce144c2b78569109e10ac42d86b1094e02c41bb830f024e20ec7a884730ff216843b1937f1be63702093c0a1016602bc8f985891a6102c642d80a1016602bc0da8175011220ec08a91f30b1102262898f510ff6200c3d687cd005a21cc2cf40199c5e02840fa81b5016200640448ddf065a4e7447889050ae225fc33d8e8d1205022605081b5016602bc04485710b12055494c88f1120a0d7c4844089836a3e5c08a88f1120a242447b86790aea25fa00cc089016202840fa81b50032219c42a886d0cfa4e7c4bf4019811202c40fa81b50142006433e8f3b0a42200c3e6812712fe15c47cb939d137a1a7c46f4127814226a41968704803302840da89a313b6157c28a86f3065a1a3ca4580190dd226d4a8585710282468a044c0b103ea06d416680891346157c28a81271f2e26d43b489d6824f1a0436680a1016602bc2b8858913a2055418792ef1c1502260fa81b501620b341f38f3b0a421fe44018f550f9a049c34086cd014206d405980af00b6016402685710b1225fc2cc8fd30b3a0dc40aa88290ac20c3c18e831f2a1611a470580890cae0daa093c1f5036a02c416685211e76200c3e689d70ff61eb402e80591f2e26542af8127094a131c08188c8859b1a04433885512fe15c42ba8f9710b502c60fa81b506b60b34058885510da0d7c2b88575063220ec42d84b3107d0d7e33c897e81630b341ad80b1135224549e887fb0eb223141439345111502c6166835b03ea06d402e805901620d7c33c897f0ae215d418c886311ed0456050805d00b6016408a435f8abe14840da890906321664893810311bd0c66050805d00b601642b881159a621a5c8a9835f022902c62af82cd0a420d6c0fa81b50cfa3d444bf87fb10021fe440187ad0e8e1d8c3e6859f016224bc14683190f86103c2bd47c3822606748e0440f8916) (ReplayFast.packedGroup 6 0x2caa18cc0a124f624a418c495386161b2a494c6f10ada1a3c255892900be2abca1d8b129253017c49443198de2017c5f38b790d2224a2044c3190111251e9408c36926703f43cd80288ddb1a3430e86ec886f079c0f48b2686c71bcc1b188f080af015c21b842f08763372436c01104710cbe197950d10d924be21291ca92531f3c41349258736425a48dcb59153e4ad4582491582820c3c47149118ab22c92460c5611641032659581ed1591028605080c9079b0cb4a7783cd0a2309fc1c443cd865a53bc379910d0713357c46040c98192143c77f83cd184a30a45919495079a30943008ac081931bc405083890ce247741e68be307121a1461286f1110a3c140648827147d0e2644283cd184a30a405085110ff60e24064c05f1e0a0322288cf511fde2dd4a2b8c26879b54dc05083cd218a0e242884007800e4ec2487c00720c51fb600387ec9213001c78f4905800e340a481c00724c923ee0038d2291ef001caa248f1800e556a3d4c0070f5123ae003898a91cf001c76748df800e34e246cc0072a1d2356003938691a7001c9b948cf800e33ca2dac0070b692326003938c918b001c7b148c1800e459245fc007202522ee00389ce916b001c73d471d800e1c72457c00729a122a6003911e88a7001c229488b800e48e243bc0071c29107e003841e90e7001c813486f800e4dd2436c00726b11866003861890cf001c9c04863800e234a430c0071c4d216e00395088653001c19444dd800e137242ac0072441213e00394408537001c14d4849800e4d8241fc0071f6120ee00388e6906f001c6d5482f800e4162414c00722d91f0e003918e8f3f001c7fd4769800e42da38bc00720d11bfe0038fae8177001c05d4029800e00a235bc0071e9d144628991250142221402f855f183e17fc3f78fb30d1e40d419c8511254e39d21e6c0a1079a0e2461b80a1183e049c2ff9079271630c21e6c0a10d6e0e26003868f27a6357c378830b23ba15bc32b86532942513c05d849f01223fc422d8389079a40d443e82fd25211ade05088851e0a1c5c185938b0312017c3f787fd1ea23fbc35b85710dfe0ce499f8e8d02823a1c61746ff95e62dcc37f8b768e2f306c593938b185a1bfc382c60315891bfe02f928b25aa540c2b886b78de23ccc9468b7a8d3f16e49eb45ed874628f22f5c2871bf62b122efc60f084a41d490381df0cb209bc81a41898c0206222cec60f0de21d3c372865b0cb21a442a8917d10f915ee30786f10e9e1b941878691239a2de2050c1290141131e1868569134110d62bf8e9e88634b9454f435f8ac60e8ca35863d0c7e21dc430431da5a244aa050c0a106be0d6c18e431f83d6168c14292bf248d0c7618e8bb3184a001c4ac9459184e2c8c1e58ac0863b0d7c442805f086a131c18e8ac3164a180418f431d8ab610c418e828721be2792218c00700be22fc53d94590c0210c459444c78d0a2f9c5628b2716b611ce1879034886b001c02f8911176e2ed454f94590ab618045dc84318fde10663eb8e028797489447d8e0286bf0d7c5d98c2515824fec300805f2ac62c8a1afc00706be028437883cb1abe144c4b99165093e09fc319440fa9962eea1e5c05f079630b45618b250c0207b49cb8a40879702841af888507860f2c61b8ac916560c760f686010ab60c721e5c4a700be103c1e5860114f6382454784730b7e48a21e5c55b094e017c40887ef20f21efc3e687fd07363fbc1e5928b298a15c47998e9f16f5103e00386f10ade0c3436586511eda259c307887d206a1b942fb8d430666120405d926d1f590f0e5db8bbb153e1804a4a8b0486bf0d7c5d98c2518522b045918959050e07b491e954286bf0d7c6168c31164a2b0c30081ed27f6144c9c7435f86be0f0c2ad840f0c022b2453d93a713c9103e2ad805f219a2cacab18ac887972ca49cc94c487872f9c5628b2722860e561878b5a86d716cc2f6435f976e2ed45dd855b153e1804a65942d16090d6e186856f13410c7e0f693fb04790c7602f823c863309bc0ef8159244d0286a9b80a0837f0a0406a81828113433c044887c814322140df8c1718322ec405082f98c2a1a342d993351ef617b2050c05f183e306c2538c1d01422dcc4a982018de2183c90282010c55028633d85a3051a02820dfc2cd037d07f62d993351db23dec0fe842a859b001c8e28d5f22ca09fc90241fd804e4b820dfc88500be07f46168c23186217fc2b187ef0ffa144c7f781bf185d07f616685ff0aba07f4442805f05f230a435e87750632309c79993351d1a3b142b88417061e08a402d864d05d90c6602f903685f30b341d1860f0bfe1574378888500be18ac2458193082e3ff20c9c0070c1e1bc43159205238a064c2fb90b70cb240d2166c1fd110a30945f38c37224a0b340df8c34859b1574166860f094e15743788fef0ff61db43d687b9005a10d429a85710dca1964348887d200a2de2166c60f12ce1bc4902862b04f20804a5e8b788403001c34891e1216e1b920fecbb717762ecc1d185ff176a2ecca659078837f47947bd8eaa82b3196c1ca854721a5028638087f92555023e7988f2b0a66396202fc6af0d62017c0508c3302aa001c35780a100be06fc3588c3312f2023c16685650b5a12b40fe855508520a6c87580070d5e1ac40508c3300be25e40df808f059a159425685550852)) (q (ReplayFast.packedGroup 6 0x3ce26980f29873028461c43af8b5e0eba6b2c0771ac93b0e334920c9d5712bc7914e7b8ab2531273ac66b22e139663578fd08f8f15643e3446984ae11a241fd52f107d239e25988e69c23099ca5840978d6a3842000c0970001393633792be847b1acc11e4e358c02501a437d35f10dd0f3e02383ce9c5f0e841cf8a4a9c4f3c2c546ca8d0c0218a270ac3a11701012e049804a9be7157c6334bc78abe2b623e1c559179d0cf62ac8bc686770cf419d87c29363028c4d84ded84564eac9d24de38a2614845094ddf94da285c18a8a349bab1da43724dd38772174a36ec1a90db937460a8802896c7161c8424b5f8a262cf20abc15716c6154c3318b5e96c7055c2aa4a3b94762d8a6e0d2e31882157462e4c4398862e226decbc90ac62f026dbc55f17f51bee19e86fa9b5b144c6354dab8a262cfa6a1c5211c9934e62b6869307be14942558493286534de62a856318cd34c62b0855f1701348e2af8c009a2f438c8c54d0b8a262e3a681c0a50146029c0e1834d1191185e30b920a99f7144c871422b8d2608aa679d353017933a6255943899cf12aca1d4ce5a7b60d3266fc5611781336633c86d29953380405e4c9b8cfa0a14081851b1a15322647a914b024a49ca642c5230a2e2962621c55b172130763ac933a9833158458a44cf8ce6172c267426d84da47d25f6c56d2a59186e41d8990867f0cfc30d942497cb15fc87940f381e652725dec1b10b112ece5f7860315652dc68d48b70976320ec45485cc96ef0844a5c932696eb1a5c92044cf899e19925b9c85520452d9e37c830f06ba3f725acc66116b12d9677692d30ba50ebe1d785cc96b34f842e74b238d3202f2590c26705892c1624f84970175217e89688050f121fec3b6831310be2d948224af381fe246a528c56314a109b613684109483157c2b08c429237246c6fe49db875213724a2c5ff1289275619c89d18d2240d24e7c00f012926f637f910c936b12ac28649b183820c342b4814f23260254918496d896625b20efc1df0bf526b637c8ed486d31a547628efd06d1267e255899e9353149489a49a386820cfc4c5499f8a4a137a4c6c675095a199220ac3bb131a10524cad3e9005100e61dd84150072138a4c6c03909bd262e24c84a1017525fe19a8337017525e635f863292d318341ef896892eb1da4315497188b242bc22d49698b6632122f2c65f09ee17922f0c65f0bc214324b1c51b0a2e27ea4a9c6790ab215d47d246e1895a1b824a3c3a90051246e88891f692131acc972481b823e24223b5d02b22ee41123a6c3391bf9082e1058eda8dd3042401446e18cea40ba2dac5610abe310225ac4b50b6910c62ba8d3d1585032621886f904a22eec1868ec3186e2cac02f8c290abe2b240648601047910c612880a1187a2fac5dd8b7d186e2cac2188c290dc230c44a981bb148d1b862ba81eb280110c6335855f0dd20c6c340805f12b6202c36a8c31203615c42b495692231103e3a6908084a30944429840f08621b84a6594f329b64312370c40f086244b43fc8f550dc20c6c3b5934b103615a489687f91eaa0c6c9a5881b0ff61db42598f869037536c592476b9eae15c418d912d0ff23d543fd876d269630b42b491190282270c59346e192362eda218c0a118724e1459681eb2451103e050805f16fe2de45ba94d5225a157c3fd92e5151d0fbe349905284a302841f7896304a2103c3b58431145e14849e88f570ff215d44a38be4886310c4287856d223a03fc9a489fb0dc2163c6f2476b81420fbc4b18ba1143e47a429091cc881f02845de8bed081e1484524440fa4f206ec524425192c619f405083ef12e2103c12893791eae1a6c2b885750ff62f943b6856912d24462128c81b269209447f985710b1e15d43b58c23028215a488c481b8a2610c69a48251851a3d447ab90bb21ae47043fd880508ea1db43c493a308de4114128881a881f258c5db8bb3081e3d442af87fb00be10c24b8c0a1177a30ac33e8b2d1492006e28d801a92c702845bf8b5916ce4d24507494786363d5480d87f30ae2251c177495b8aea47c24a9c83d0ed615c44a3c1411089206e065881a9253075ca3643ef87de2d9c1f791bf17410fbeaa4831107de2dfa08ac66b238d028608a80a10de25012044c6f10c1e022481a491584fe3f02488c1e9258123b699d8b7891831bc418c4115822a1bc405083198cea23b208ac1150de23b540504115822a30dc18c86e98c022b2218cc0c916562eec02f88c10479045618c89e5109a290c300811525823804522457b8c1e18aa18cc3190aae1bc405086750dd2254c2bd88c18ab2158461885df183d15ee378857b0d7652ac48885df118115ee3478aaf14f62a7c0dd85590af62b0a374c0a106321bc433a8be7164e251c0dd85590ac230b460d91dd12b62edc5bc86910af715fc86c89150dd10c6637880a1063215ec76a8929128e18042908ac89253256c3008aaf159224a454f495b97ce30dc5db8929837649e22bdc319014215b4494927b00be15ec35e87cf0ec21fec7a88ac9254e2caa2bdc05f231a30da18cc0a10de20c6476a857b128e18048a18aaf12b22b222bdc6f10af618045578a8f1592183c8f08959861e423a2bdc6f117ce30dc5bc8b27158a2edc34881bb104e1d64815857b048a524218cc0a10ada0c64494c9470956148402f8ac92876) (q (ReplayFast.packedGroup 6 0x24ca0fec60d03f90c7e337831e8237325c08d47098a261c2245fd1db1435222659082d68e2f0b841bd42cd8d1e497201ac2cd006919163798193240a183c13e827f0c5622fc19986e70e9e197432887170b063d9481d46438cea4d72261c1eb047900d684e80350986190c61094948c87427401a84c318422ce4a048561012f025c83a90388987214c261451ba066190c3fd44c3806a146c99b94e3098642742ff8705274e279a28dc51b20661fec9dc86438d5e4b9228dc67914fa29fc18e851b13bd00d684e803518422d4457581e725fe4e3c2908a6c806b00d484e864310a640cc3fd8759213a191488b8dc1097e36f4a648b330ac62cf2322c6bb0e0a180c59993a7149d190e4298a8315a22b642b190cf259a27b201ac0350b3f16cc49444c3a92a445c53f856314f900d6429803488732a547938aa6806b4dbc84e80351a2e3d845af84390b92443c6d58dad20661fec99b8eb109862b6a21cc1e903d639da1d2c30d05c20dd201ad09d0d3200d421c859f26de1a6c3fd87d5074a4d94358864320da419c639459f8df244d41708cc8887342741d28035222d0e962da94e327710dc6a829294806b4dbc34d88030f9a427435d8c21111200d45b381b5038607044628cf50916167a01ad36f0d361fec3ac83711112308438288010e8e09e44d88645200a00d41f3839d12a6314469283f5296d0dc630090eb0bfe457201ac7050d36200c3e687fb0f5a40146a080350d760dc44a98fbb08720e924d8c27f0df226c489a86ff118a194c8924b678df20c3473c8b6706f545767828a7ca2774ffc572508b996632dc10d8c8c9e9f0a748ec4cef86121bfc1948374992f01fc041855297c333bc64b8be096bf3d3c34e87fb0eb22d7c99d90ce9a2f144c3824645a7264dbc34d87fb0faa1d643d6908b0c8a0f4c8ae8b8b167e4a9c56d46458c8a345a845c69b0ff61eb4382802d200a18048455135861a480276cc30b2679076e08f81da9bb318146ec4b758b5a17f4aab894a82b305642fb4b738cbe3b6441843b189560ec45ba83c507622dca14ac29523a144ae3399008a24f19cc42d5125884e17da88fc697272a4542889c56929e9444611b886085e70a34179510d8ada374c67951078c1e252a44ec30f214d191632284c51139222e349888aa1f746a49de50f392fa410284ad0950e5943ae2ff86011521439630685b30d862a2c10b929f0a85433e2898ad88dd716e430786eb219d43666d891eb0bf50ab61568d32a1af0924a18937ca1a750c412346eda99e489c37650cda07a034a862c5610abe2b3285bc52129bd42be3ea83d2a12307a47d64f03884a159c87f85530cbe1b6c9034de9874637a2766c5b1042514167748ecd0a0a08648108f02a1172b3c18e8ad6930f1ac43598aa488bb024422e4127930e049a835c66b20d52dbe5b78c7e974f1ac43598ba6a0b3465c315503b832640ec82c865910f9421628a8c64a1030eec898507b8bf217ec2dc842aa0ef28ac1888a18a03323142fc4c21984240627e4c0b31f9200a2375c6f11e9a10ac37580b719b509de13b826f0bf126366eb898ca0eb18f47d650698b46176a831ce05204e3d2a82cc6f10c1e4814315951f004e465a044c6f10c1e1a3c0948088a0771bc4307808981121b9281bc28d06224702817c55f17490dc68cd857706e1239e2b788e680bb06ec02e48e7884a441c47350278452050409e501998aa180c57550138d5e1ac463c5005a20231227fec5ff0c022ac24c6c0b3131939be24d83b31cdd3fee2b88e1f8c0a4f1a1a5c30106960c040d483069b6b04ac70f4cf99b62422c2fb4a3f9b6a33e467845ed947e17b45214fefaa3e2a2a7f3c63b22e53f760aa8569097210a42aa4fd1817249fa7e6c5b91f9341ec7864fc18d021b4ca5d881e9f6353cc28e94f69f5f1abc9db489d8d5e1ac46304705913a17fc3008acc831306243828c1a930f3ebc7d88c64913b2b643018c409113261c44e88889f630e741d08c529f5f0e7c1d08c44992f180464b4fad8cd64a127d2c3e523d636c405c81de8c431a3c31094269f471ac43598bd09f0f1ac43598bce9e2753c447d4f0d884617f277cca6f0a2a31a26e1d55f14e52f663598bd8896b20b425a4d498a6635226dacdb51b8512d62d99237096a00a270ac5b3250537be2b6856f078d33e6a3e8cf8925318344948ec4855b33e41568d1a9a5315ac22e443b9e323c4421d8d9c889318ac22485f69a4b38545c1471d8bf217ec04180b282ef40ec0bb83788893112477c433186621c721f4cf1307d237bc6944ceb9a5a33ac78c43e99e1a0fa46924f85817240627bfd47f05a51d163a282269ed319b43fa87d90742170432491b09b5f15a46d74b7391522dca3efc7df0d39312e2b0855918953d8e4fe855d14013d5e0508b2c9e4714847914445873611127a7c513171139d634e87fb0ffa1f5473a44cb8c92132a058c39f01613cee187874e9307375c4c14f318abe29fa5dfc561177d3cae2af8b089e47144c5184f1f8a2627fa782c1eb25493bfe35088050f1220043a3827b208e079c113813124893b6e038879d1fea4fda76cc10b021222a2767c215228209cc89d4c2b8a5a3c6a2f2c1eb03d229e22f0c0a11855134e32c85e087ff1a4c2f242518d320942197c32d065d0d7e289835e8187030c1ff40978c76025a000c0990001) (ReplayFast.packedGroup 6 0x16bc34b885503b600a23d4c11f18561ea41084f1f8aea3f646a04f0993ae3f5c6a04c2b8d2e30aa781c2972439374e18783131bfa2f6a46cc6731ba612ac8a7852522063e2c46c4629896619cc2d686289ceb0e6c73d4e6f920623da267c855099d389e2d692069c271abc3588c7296e3073c5b84de9963606ec50148fb8b9a173c02488fa9a1730e42ba8c2c9a07231431549458cd6251267bc1ed272d33be35786b31559331e0f581e914f5330e0f581e91501325e0f481eb13bd30ae14b916697a714941dd8276977b15b4085929110612d8e21085e68777042c1dd883095f3156c63a4a8d8abe31b21dbc3b70126269a51dc56118ad276e085908087c316cc1f08423075a0e624b1c3a1165d24be33585631bd1138e890886089bb016426e83c10216138a482c55f1681237e2af8bfe916b18040f68fac8d2716e47c14629884a09c2025c3c10095118e290936c883f157c56f437b8abe0dea1e9c55f16850dde30290f886831a4419f90350af60d04582433b8de2183c8d790350dca06c4582427793b6107a0dfc00b037e1a6424d849f04ee0c2c2b7846321720b8c0388d2d1df61a6400582e30b7a07c410f8eb284ef002c0df8497093e09dc00583450d3216f416e81f11e163acc0f4862884ef0cec185827726190cee30786f1240a2d8c4974277a286195c19d41bf87a61a6400582dd037e09dc00a815706ee12744828c2a893b0c2c98b89031d610f4e00581bf04ee0054185884f074e3ac4a3090bd29a6002c00a830b07a63ac21d3c423074e179a1e9c5bd03e21a6400582dd28c254147be90bd1a390dde78c8fd128c22ef485e8f1d0c5e164445a8e7c84ef1a6400582e3037e325c3fd856f0b7a0f4c12882770a3a127441685b31d8a0ddc33a93170956385434981dd234a3f2405a8171021203e4361909286ef16f4128851d00160d1434c852d06ee2a3478443d38d32002c17181bf192e1fec3ea88df14760f4c4b14a3ba1660d3246fc69900160b8c0df85b30c1a237c31790f31cdd258e24e8c9684ef3f342128455266a1e7413b48df992e1fec2d9860d240e237a1e9c3450b7a3e9c1cd8f0b14762a341e941bf8ade1bc48d79007125e0c2c986920f2286194c864887d289245f40df492fa306450a482d46f29fe258a481c3ad0846179a24ec00b068a127478547178b7617e22bdc6f10af512765e9800b0b7a2a34314871726ca53fc24e48df801616f41a28e2706ed213e2b7809323ad1fde21180288e2f4d949608cf726311bb630e86ed09d60daa1edc3db02ad0dee2ac8bf882af0c2c1bd865f02ad1b7e33a84ad125e109489090ff228a054c05992070dbe09c224ec8050f121fec3b6855915f22c2c3cb8b1887b715bc18583db25360dea1edc1551e050dde73a8375a5d653fc9fc411b8ad24efc08d436388460e9c2dc83da8667144c9c14331896636b2046c49d1fe1021e186856f0de6483c460808712060d8c0e081c3011a0c347b687f706e902362b7830d0de63db49078f211209021e9a68087061a1bcc1bb8f6d011909de7d28cea80170c347dd800b04ed0cbe2b7912880db213c036432d82165062195c6b7022109de13b86f31f7615bc1868699065607040e1883505c2483c1b1833111bd0cae13b86f3061a1a6438b8277198609fc6af832e811b0cb4199808d01223c84197408d8ade0c34195808c99870c347dd82770ade1bcc9079034992f40cc350869d0cfa342a433c6f91ed9213e06e8ff08f6b322c2fc83a5846e00a21bdc42527950d3634c87b529fe07d62908f1e82af15bc21292071c2605540ab81f4865748c4077949d134e3d6213bcfbb0d321be47b694f104ee0cac0e081c305c223148328cee86571be47b694f1061a0d34195837b014e0b84427437b865653c419488c520c90d362b7830d2252195c37c83a51c1609fc0a6906c84ef3eec37c8f6d29e21a64681834d04ee0e9413e837b119e219c2fb437b9f761a6437c8f6d069a09dc848434d9f761be47b694f11a0615bc186912920763f9c64b834d0382433c1bd8cc7195a41d42c88cc2a19f1a641705091861a4c8a83ac627089617da836c6f91eda53c44629065119140ee7dd86f91eda53c4681856f1fce325c1a681c1035248c27f3cfbb0df23db4a788d030d320e947f381c1118a419437f4fe7861a1a649914277836209dc1a64fd5a05a4bf44e1400782aa15a489e9193000d3ac6758886283ff15b40aa81ff02164a448984dab9b5631627ddc5bd1ec93e16a7f8aa29ecb07c401a4f218c324192685cd0b0a3a42cc5bf48378c0242423fbcf85116a20dc2fc44698fee3fec40c435786ae11a47714da39b0217646d14ee19e4217647704f618cd618040f68f5c9e1b49847fd8fbe9d6308dc4374e79814239de307952a922b183c48a83889ceb19ac3e791ad2aa2261e0f689869c5f1e346ec89189b8312b46d6d207228a1814a514dab86be31aa692c6f1235d135e14c84d682b3197c0ac4bd98d5e2f62457c5b3115d1bae375887c9a2f19a473a863d0c76471a5b3c51d16cd325e05a826f20312d9e2ff930b073e3f9a5afcb4306be2ce24b1c96326f52c865278a59073a290a2f6ce2f0bd9286e30085ff14f90e161c2863b0c8e48d226bc5bb09ad0a562db8294922b1be448a49b18b723c3202cc4af00b114ae7ea852a9267156c97d49299d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ee3c1847e827b04f411d8aec827b0c9c608831306a61e24337832718220c4c35983530ed61e0c3ac876d205a429c4e180ff028204f435e824115d904f611481e31476517c63d818b027a2be4634447f864e30441898fdf14dd11b6336889e886715b47908cf287a31ecc26543798cde1fba193caed16a619bc1938c570c0628ec1bc8b9b07a231ec3398433267511862ba92431bb23eba219c7611f661af482d86af18ea419464043d190a62bb45a9866f064e315c3018a3b06f22e6ca2f8549254e1d743b087d929350c9e193856f061a2bb41bc8b9b13a61be480594f516a631a463d860107a2320435793a914dd0f46186856f0df2483c4338087206a21f4137835d06750c9e2ac855f064e31d21bccb530df20de40298bdb205a1d7c3e687b310a631a4537830d1df2157c9d792df214231d4252839b240219cc63d90c30a910de6a73885318d10c9e9198c688643040c88d83d084c71a0c33f8b9e81fb197c33080fc84bf122ca5341b984c611d482b86cf29f5014e8ba80530be617d45c681f10df208d411b82931bc24a64193830922c60d3c154814d037211846f8847f0902108423b80351176097c1bc83211da23b2c2c88e6c86f3398c75c85911d6d0c86173826306f21f943bc8321209e063c734437984c6182c30486cf0baa3b042d785d91d31097e8cf81631962181a0dcc8c90183070c05d40538df20a4c6f09299064e05340298611137a2312029c30922ea08dc14993350b5e0c9c37c8319253212fc5c681f11c1208a48b182e7069e0aa42fb86530cb23db436582d7006a05b40b4883f02c622ecaac846106f2030474e8ec71d7635fc736805304be01ec5ce40c184f21184809939324f60d3c6d781b91d2235e47318eb500a6098406084331d72064423687111eba41fa0dcc34f04c606e4190904f031e39a4219d05125d906e613184610eee1df43bd870d0efe182c30486cf1b763a546b98e991cc206e482884331d2d36ee131846100a6176475f807b1b7639a427f8e649b77063c38f80c11af936be6e48dcb1b8a35546dd826300f6014c5cec18f018243da5c6d1f922e92dc608586b69177209c70c81eb150d2116a178a72904f38645744741861a19cc3798f6a8e4b06c4414462584523d7a2a6c6bd259e40e2158c6810562524c3f94545850a0c549fa450184f6079c974442b8abe040c28a882705bf1d643d682de88130c6c4c442df8546193496f411da2f23d7207cc66b0cde2c9a00cc08301f20e5c00c842b0172029c05b84831a0618bc37c8280803303e408e862f0bde173c3068b7101f2047431986c10dea426431785ef0b9a00641dc8cf2803315141cb80f9023a18bc2f990990bde173c2e6804910de18cc37a801922860f2416f85011e361024a5245018a0218944228f0a8a8b020c07c811d0c5e17bc2e785cd00920e5c8934413a0ba2c4a08ec673023a0d9e37c9134823b427408e85450a9a450c6668397010619cc9df81550e4a3e6417b90110b5a43444be85f900923edc39b90d502ce104c89582db0e820d9c78548899556180c5e1484985b61a2c17244138b5a020c339841287fb196433088891fc104762d685cf07fa1b0c364811d223114062808de30a2a2e32422c31b216e2e747c546258666370a27ed44715310ff61fe86251b5d104e42d812287fb0e5c2d690d10bf201244248f98823b427407c862b209217bc2c085cd0092120407c9143010619cc39b82f703de220427e94c3082602f207cd0d101f210141fe847723c642e408e92ae8cb73e64316411d81f212842d690d1213a11dc8f190b90106196c08e81d10e4a406208ec3fd0cb6101423b91e3010622ec91685510d82085c4c5811d0a1503e686884770ce616b484e91e32a7212b485c884501f2450c34480bc9f1729cc18d8a2a81f319947c580f9117542e68a190b9004202f285cd0b9213a16b404184a11f3a406285cc47721a216048f15091830e060c07791b6a103179458d81e7156d41d6294807100de028c0078122a0a72b640f38b3c915f01f4041845a86d70dac2d993090b3d0dae2cf8695266a41d41b5842920a50dae83a86950b6653c499a856d0cea1a64255931f0cca22bc14b810b27d2138445d80350d2a19d43068ec51dfa0dac91384f328c541d62d994f1266a108c2558675224222ba82ccf552aa5126624c8d029fef1bc47fb81929f3b54440f84dd5a3d6438431541f3a07a07ca0ecc1d91baa15bc0e881f1017a33cca9a920483b3076436186c11baa33cc0f841d99baa07440ec8ed51f3a43440f84ff78be641627cecf9d078e22ec0c980bc9bab19c437a81f103b2477476a90d10df739c47fb41d983a208e47cc81d88b07183c37891c5032648142bd80e308ee1bec2c1887d0cb2375481a4583905e160c2b4859c8df7064c2bd8477240a038c307919720f6009c132882f0df608e2836c3291c1541963799134a077105c29c4ff18cda4b1a7f3c1ed21953f66337923a8a03378c50c44f989f214047c544fd89fa13dc7c54e2f8ff61fe43dc8f551c5d3f5e13d90d69fa347642154fa7814a431a26fc6b709bd349e02780551a4d21de31388768e7f02fc8c0873e833f1b0c360880f030a067c854404b8216012a7c1d3eb156d1ea6a7689f0877b0ef41d587a910753c861dc8b7396e617322d7d1a928fe0c020edc6730cbe) (ReplayFast.packedGroup 6 0x19bc7c641c58ff61d64a644195a21e1f743b082a10c8e4fca033c9ed03ce280a032cedb2122405403387ec80770714090819500765294696822b213a42ac61586970ce60f9c4698f0711b209a48649185131622fc73e8de71e3236748c881310b22019478e843b09f20ef20e2c19521561a5c46982d2832b427401d83e7039e07142ea83df1bda0aa469381d300fe020403e80831b3a34b477a8f171e2a395405f83d708d61e4c3c8872b1eb6386c1658f0b032a096a0e9c673038a16ac84e81cf1bda12dc30d41c5a13a34d48d080ab039e0ef42e6909d1a6a468405581cf1ffe469c3308fe103b6010402280b5014a52e43168a8b0df216bc0e291ec80774274855803b03a6493c7be41d3a20600ec45485cd080e2ec40e8802720e6098c339908701b6539484c81d310b62dd20e9c6f103a2074c19394791f350c9e1a2801911a9098e881803b215622a45d881d10bf1090633d826282ff0074011881a806305fc018406580ca02fc387417f8e2a1e4423241598a5e478a030cc990d9500ae20f802b28520182015c02b06ea09041bd8159067a0c445ad93f882b30c2c030855700560aa420f81591dca06fc9a993fc82b319c437791dc80c3107c01582a90aae018418583db02b24ff40df916f1dc9056620f80610616041e9dd874a80c3107c015810700c210940ac817f290637ca0acc15900c3041c015837504820deca07833d27fa0c44340827b25f201849a3410786ea00ac120810706f6503c19e8311051a4fe40f6824f8eb61634a0041078056107c1ba8241084a4cd40ac817f1a46041c83184190edd05fe212831b02fe18149e385fb0ae208a43f9904327450566015841f06ea090481783270db24854786402b8056107c5c383db0bbe00ac20f8241170e0f6c3bb85c302b20c4c5ad87e482b300ac1ba860a820f157c635402b820e155c015915702b21a2c12743278abe2f32127c41f278a19c41ed8425049e1de42dd85f11fdd093e38884251eee235432f83b7004245120acc41f0e960f4c20f83db0672107c12083db06ea056419388df049e24140f68809204e3f3a0acc41f04820f6c81994ff0ff23cac0ac8f55062648bc7fd8cd886730dd46db8339083a0c4c8e443d384822a346f994ff07a5093e1ba83270626237a015c107281e093c0154549a5b6380a015cee506ea0dec20f842d048200ac9fc424f86ea0dec20f82410ce21bd48ee93f921de0cf2083c1072a6e3b94a14841e820f107c083942927f105661ba8158820f107c21683750482079c015837b07b640bc8158761100a3c8c350402b83ce1aec13d81070d3a4aac32093450eba1d1c3a98221044e09241278d1900561cfa083c27b03ce1aec3fd88050ea21d64083824e883f09042a48f452772079c2da841f1a611526120854903ce4ee22a4d3b904820dd4a92827b27261aec2da8d310d161df42a4876b16b611cc623477d86160a4c0aa8dfd060e0c3c1148fd68b6b09041ba952504f64e4c35d933b28f63b5c3ae8549061e1d4c185815528460c1220fc3752a4a4e4c120869929fe107c2da87fb100a42743ac878903c60a9c81580ff123615221bac3750efe09042ab94f50b6a53fc9dc437586ea155c3be47e58abe2bda3bfc55706ea0c344d08f450efb1be47b7925510ce1be42128217292e2c1447347778abe2d721bad39306ea07c43a087770e964e4a3bbc35b27250dd69c9837506b63b921bac375213a4ff219cc55f1791090619c87770482155c79894e329ea2f1a3bcc4b304e10ce612086f70ce20c3419c441fa7263d1434e90330d4219ec6238a410a1e343c68f42ed84f23f8c176441d8abe3192193c55f1795090612092eb28524312120c3270eee4bac86283db0482107420f83130ef215c470f83468ef30c9c3bb92eb218a0f6c120841d06263fca3bbc55f15b91c460a984bb21fd182e2af8b688b87157c5c745498abe2efa265c1a521cd0c9e33886f5064e0ce219ec55f06790ce690092ea864f0ce45e383271e621aec99890e50abe2b6a19cd0c5175e4baa193c30b0483157c551417f8d020c6c369881d0eda4e8c8138806820f4d14153828b04f61e243a49047044e04c42af810682b3157c58b41579b9a33c410d8dda827b2d4c0ab815919021abc1938c1115da04f41148f9d213a31ec13d8f60827b2bb40ac8c81027a31d42ba866f02ae1abc11d8c7b0c0207b40bf880b0d7a18143db87610bf60a8420b930e84771d2ca7c417f8cde1abc30081ed0d7a4b3c7d7413d95da04f45ed83db18ae05542b4866f02ae056464086af0616180c35e876102fe31ec84e81e31c4643320bfc3271822055c337815919021abc09e8bdb07b6315c30186bd0ec207b495382411ba62e6a0abc159027a2f6c51d855902ae31d20acc6f1027a2f6c11d8c7b268219cc0bf85ad0c1e11fc0ac927c84772d4c33786f1027a2f6c8a18339173608ec8ee817f18ae31d42ff905b25e22bb211dcb53027a2f6c3788ed518d20c9c6088651047511fe330914305f621f2120c66f071a1af40da87611c4647da11dc42b14dd04f609e8c8116a608ec63d945f20561d743a987d915da18041938c111c6a08a443e85a10b8508ee576813d19022d4c143832718224d143ab860f220e406c11490a71e960c3ca128b9a827b2d4c09e902b0eb208ea09ec32718220c4c09e90a70eda)) (q (ReplayFast.packedGroup 6 0x28f4223844d06de18ca0f7c9e5145e025c3a280f92a6e292484e81e31ce21bd42d6867304f6440c0f7904b0bb60bdc1ab92e90e3a16c45228a1f141e181433f868b25e64d1c7da830f09ea08123a2c7f113ca18043f28a2f012e19ac02f9163141e4a9c3b087450d792026186916e8fe3279404b85bd0142292499b8a468fcb325c3f28a47069e16f40508a4900be025c4f2860106ae287c9f987ed8aae4ada3f2c5bd0142292404b933713c91f7e2ac857527691e8e01585612a9a28f23c9c5ff0ac250f23c6c26f067505fe185856d02aa0f6c9e4400f801e05fa3bfd1c512291df63008fe687c312ac1f046938b661a4a26ec56d09b907fe18581fe8ef353c480c45b78a3e4f72105c5b704151dde4c1802a8edf1acc3f8475b810244421d8c3b907611cae15c90fa8bd71484842426d84da4ce22a6d01b0c151026334854c86af27948778a2e865b4e4481540f9958a0cb45f38b270812458c5bc933b06ae03e4442805f1f661fbc204832d17ce0d6c0c4440981f230e461b86790e561d844028fb10d350cb607c8c2508122edc61c832d16f20a4c3ad83db0bd630b43b78c3720660c2c499476f88122edc97a875b86ae03e4442805f03121fbc7d9872b94862c9c56280f9184a040c0f382a68bd710245db83db1a150d5e07c8c2508122edc2b1855b0bd6306a196c409176e1cac61c921b158903e62048bb701f230dc18bc6f51da903e62048bb701f22f9c61c896112ce259433c90330ff2200c4028f550f9a1e243ad842d07b630b43c68d0b0c0a3f4c645830f062e0d5c0da830b065a3ac23adcc390cf2017c60d81890ac240e207ccac5164e10245db93150312306c07c805f0ac21af43b088ed0812014c5db45eb87b630b2204cb270eb610245bc85eb22c62f9a2f5c5eb1871102620487572056079c562440985521d8c61c8b790812167c61a475b987230dca438437158917ae18985ea8e8b1be42ab86711f551cfe10c8f9e8e5715c47cb8d0a883f107c84e46a98d2a4cd430685b30ce20fc483e86f52496550435482b92a750cee81a8fe90675176e30685b30dea150c2ed862c83b3427479081d9220d1c3e8fc91068df73c8405e46e197da02f236cd03b227d1a1e01591168cb712ac5e9460ba20e08a444e91428bbf19cc2d691ef226a08ea14ec29d0d3d176e4be929e8b1b1a2c884444983d609ec9ff8744876f0e7c2ff81eb20aa3c1219ec0452112461219cc7591e0907d66d18da883a30b947bf416783d629aa08ac9450ff5025e04b833d022a191404b41158b06025e504809702ce045450189ff03ea43441cd951b175e105c1f98a0082cf025c50489fd02ce07442ed858d1409074637a909d21a21fa437d41679412074419c40979412025c4fe81d102cd025e50480972a9a045450140979072281c19c809707662dcc5014339940e02f404b8a0282cf10b44fd8a090bbe280ca0e80bc822b025c50386890dea19c40e88115140a150c30685b30d52127c316821708920dbc94f411583ea07444fd86af0ade168c04b8a070dea19c436589df0c02059c08a8f6907360ce20b3c5590056280429384ab02ce3a020fac1d113f6143c28e8f49140d07469ea8a07012e280c0e88bed03e907469ea8a07012e280c0e88bed13fd07469ea8a07012e280c2af8673107244b43fd87f90f5a1d8c1db89f903a216b4868837b140a13e41cd83ab1402131442d864d290227d21dbd3d5140e025c501912d0ce620e42d690d112d20dec27c83ab140a280442d83b68bbf27f42b085bd0d5e177c2edca03012e281c2ed932b13fd176e4fe8a030bb6182c4fd45db812e176a305c60b279e2802305c48f0746158c04b8a0720fa143c35785ff0cd6182c4ef87a30fae512a305c43d082e52fc2b8901c8b1b280c04b8a0727aa27ec4ff85632ac1025e34c858d1412277c30085bd067a182c03380968c37269c256913102ca43fa305c56113f9177e7c78a048b1b281c2c689f920661fec3ea89df0bbe380c502416782ce43fa2efc9df0b7a002c81987fb00a627dc48485b30d2a177c4fe8f630ac627fc37080348bbf00ac6e0860a8b1b0d3c5039033100a1e243fc8f550ff619e44ef860113f21abc81c894513fa06fc2ef89f7245e1634a7545dfa06620143c487fb0d5e277c97285df13fa0f6c305c5591401177e4ef92e5052620e421685631ec627fc18581551fba246c2568bbd060e0e9608483a48bb74f5450345c380a6002a2dace0900150ede4fa85d5140e002c501909d1a6a0eda288c1eb24ad13e6a8085ce896f35f46c0821b19c111ae149952088d34a7c31544658cfe4d1a22ac6030fdd10ee8088df0883f196c4a5441d963e223a20ccaab15e20c4c55d4407a8122bac0f38b5080cf325c03343d791763aca1e9c05913290ef60de89352a510ede170822c87130c4c234437b894e38ba1bac4ad0e22370489080b2867b0cf41ba837b140d0dd61ba86f10c663e8424f883907120b6a1bac33d06f60dd4503437b837e280c3078e270af6064c7ba90d086eb505c41c8510867b20e41a04339a65227fa0e8cec50672074419e93df13210cf60f883398d320b9479b8a03192e3aca119c711084a1154473809301663f241198f76864f4044803882e84d319ec3ef85da84c73454697404993223cdc34380492135076e6998db51cfd074e1898346839f) (q (ReplayFast.packedGroup 6 0x3f740aa875b0b170a6c183451b94e21484350447386d60c7220dd2c502fe0c7405785bd16724cbc1cf839b1d523d5a0bfc17f1f7605fc20d831c82ff0c740bf933708e6146c45c855906ea2c62239d33702fe19e43578601183240e20bfc6790d3a1fe47aa86010d5e40e499b817f063a15842ac834b11662c1c1ba8b0a86974f042c5922e82ff0c740578015095605fc01385b91fba196c98481bf06d60c742b6860106964d8c23190e286971abc18e86012586312ca1d417f815e0054185831d02fe042c084829b0eb63ac405988f723560d2a0bfc31d015e00542cb84ab106205fc300933708e5165e25581bf2242138c01188f68a0b08d458244db82fe44c2239d363222d0c7601580af0c0253fc88b831d1686144c9b286b10d662d2c1ed8b10863b445c5af40afa9fe180426d86a10ff620143ea876d0f1202bc0158561063a1bc41b58ed50a0a2c1c59a910f0f2e2bd404b869108e6423a282c1bf0d220cfc8e2833a863b156401585b51172306436f8b18852f15bc2f3845f01260a5a057c4db0d421fec484860126ca1ac431d80af16160c2c18e8b3113aa06fa18ec31d167619d42b68456815f180426d93650c76345c1cd86a10ff624242da85bd285202bc45c8b03162a3f7433b831d29b22c5c0508675095a44c44ed810905360442057c5b509b61a842b488050f12200c3e6859d0ae2165c2458d2504f202ba26dc521012d124e0df858287f3445c2498b4b0d624d9428783f8892712b4493850f0d42200c3e690c288f719d42968d1f198911b61c39304889b15b48b7429781061fda0e8c5f9293217f208fc11f052e008c34b81d108f509b613690d11abe04a48f194708683271ca83426da1560d0200ec52d1a3e0072115c4f522a100ee34b867307be09b411585ab274a003c105803b10760ae415e82c3015240242858e8d204911162d1883687bb285c53689ed0d5e073a194c32906050e0693883aa86ff08f41d543218e7240a484842d58a320c8215dc1eb03ce2b42155c09703d6293a0fcc51f0a2a309a091c0f50e06048c4e7817c8393351c8c241878f3e23c20a3c56d0b3640740da850f030e4534042844481d304c403340c38956124a040c3a1064101fe35e906b0ec20f7203ec10308d900be323892e803f05444d891dd016621bc36e85f8803b3c6c03f80811cbe3bdc0178e2d05860afc7748f250392007416a8df8803b3c6c0178e2d05760b0c00e801f0a0a46142b684ab2046136c2e590fc805f020477b807f1cbe3c6c1548f5b01d21c9c39a802f1bf201f415e90c11e4901f600f87ff0a0900be154807f1cbe3d6c39681f90e4e1c3407480831e7e01f46d380811dee3c6c01780c3028e3d04a5a82bd1dd20aac68c838106fe175479c8f791e5d0fae37c85de87570cc43448357812e0eac51383570a9228b435783310f262884354859e87570eac1abca29089a1c1c2a48a2d0cfe1abc3148a250aea1b4440e8357144e4b944f043578a9228b43148a250aea28a41ab8a21089a1c1c31c850f0cfe1b4441087cd0b2e122c40e87ad06621bd49ea954d0c660ebc6ea81ef144654fc016839b07d518a61ab8a2114521c1c2a48a2d0d5e025c4f087110c52289a388c5a311691c1e31c83310a4e00aa226c3571442210c302844d005615645128711240e109476e80b2889b0d5c22687c90faa0cc451486050f46289c70189e0889b2884302844d0c72143c2cb848b06621814951444d8a9228b42b88575278e28921abca290c72143c198856106ae18143a281ef091e1e8c51387a71c1e105c3ed844d0e0d1e8e37a841e8e8b4f54198435786621d1424783568e8b15245168a290cfe18e428783310a5207bc3a285710da2271498947458c720cc4293852903de15842168a290e0e105c3d38ba3144d1c1e31c83310a4e288c2a48a2d0a5207bc9e794bf144918e67a483308a9354dc198444d8f9a15c498943ab86621bd420e433186621134513838501790cc62a488010fc61fec3d6844d144e28ac1988a210ce60e1451688430ac216b45f6896921a213e451190b714520e6c1d5837b098a2894324885b141618e430293f08c73107c89f86f9068a00622a4c385145a40cc5154331889a289c2d6854914460e145168a2b20660dec1988a248a9311347288a26889b28ac1c28a2d012e4cdc4f043859456025c1c28a2729fe27821c2ca2b012e0e1484e81e30ffa3ecc1e8c2a10c821a721c2ca2b012e0e141e88a0b0cfa1a3c7288a23216e1a6c91487fb03c61eb431485d3278628921e8c3850ce61a3c868838b02523fdc88343859456025c1e88a25089a288484e856103c627843018385271e03fc2878639216d11361e8942914490f463c2868f10860cfc1e8877f067628721e8ca2b0ab21ac43348a2108aa27821b7c5a31e0a07ac4914357a7aa07ba131c54926f908160f582a71a560f443af41ef8e8a03e40f78263040a1b043618cf284c707bc3a280f906ae174c969826286af07bc3a280f91dda098e05e835703de0b945238a2f0e8a03e4426860f220e3804a12913f235229141878db11dbe098c33d821d0e0d0d5e37c820503de1d1407c8e09017908160f782e1141e1d1407c85ad213a085c2cf8e0d045a29120f7c74501f216b4339805f0dea1e8c10b90d103de458c04b8a0f0b3e0854522820313ca546c76f81cf0c06) (ReplayFast.packedGroup 6 0x1d4189814f9cae06a46d0413580ee01ec486894d11d20c6c40387730eea1efc4118f810fe6545c49f400182e201dc04d800110f221c410b935a813721fc486807700f205d2000c1710002026c3c18f9304f64e84420409b8be601dc03a80790ea21db44b588ad0f462482000c09902c201dc03c800110fe05d448640018132026c666807700f2000443c8135068a239418a8e44826b01dc03c868b06ae06ec13d8e3109963902000c57100ee01e4a5683130cfe1a04722834503620d241398e431c7a0afc0008dfe813701e409a814f013601d40d48d8c842f21fc0fac1bb1065053e09a814f1d8a18da0d5c16d22dd053e04d814f035305b40b5916e82f33404778414f813604d40b8867f0d12175404c807500f2053c6c38345035233b46c28c9d0a0e454c2948db0829f1b3c2ba814f10fe0c4c43c414f80ea01e40bc890d123a0d5c13d814f0376360c8738d6c82f301dc03c90ed02eb3a3c45b417181320586452893100ee01e40adce8f11c104d604d813502b617cc03a86f50bb618dc31684770be63bf4a8f80e3004e20bca42814f0d92465c24d940303e9056e2fa809b0be61bd40b886310472008c0ee843b200e3d649e38880826b17d42f981348137304c2f98c1300ee01d42fa809b1ad204d607d85f501fa1bd410b886c8137304c04d951504ca4a7a07ec44b22d1026e60985f500ee01d404d8d6701f71bd431881712081026e60985f50dea01dc03a85910c6205c48208fb71ab10266aa7832904de0264371809b034e4da4377867100e601dc03c857f02ea17e483d8e310b7615bc365809308963f240bc8e4901fa16542778e4a81374da4342867100ee01d477e85f50be63ca40d892271052151c0488d5d1ad613dc92d8f471ac5026613786850ce202642f992ad1e5241bc913409984de0b349b486ef0d0a1b34338809b013201d403c829d0a9606ac07d815b026a36cc7e8927d1aae03bc2b786cb0bde35540b08d911ada425408b429d8d0a19c403a807924ee4ab487881a9068633b46c282b7237109be3778671053a0acc194807700f601e4723826f0c1e077a194c68520690b363778671056705ac0b686ca853b1a14338807b00ea01e46c48d65053a49dc79480fb0be209c214ec07500f601e46c48d651f52008c1a0425180ea01e402f89371106255c4a8827b2a663fc2024c251009221a41288049136e01dc03d88db021e269446089dd1f021f043ba8e93135a24aa087c1030a2a3dc2024c3f9081e0ca47e285290ab201ec03b80490a7214ec326863f0c9212947c085710cde3f1437b86710a4e1a244d59355059a3a7c93b891711e60c3c29887650566043c28686210c3a0a741f240499f8a1bdc338807b00ea1eec3de87c10fae1e943ba8e93009218dc70b8527122e255c8ee897b091e1504707839b21a2266a024cfc5009214a47e2852712ad01267e286f70ce201ec03a83e70a4e245c8ee897b091e15041cf91630092266a207c40f08360d6c461441b9f8a143c03d807724560e7429488bc881f01ec03b91050f821dd43dd87af1f8a143c91586f70ce24ebc749884123ba21441ce852910950fe67e2850f0dee19c4465885d0a4e14a4015899712ba040c207891d07f247744c043f980f601d41fc440fa28e3a4a128c4c704a10fe6247839d099a4e6c21f43299f8a149c463431d8c6e0c7403a80791b1e17cc0fa431d80f601d46d2425184a2035e0aa8569061a01cc03b807b00ea01e437c8607253a195c6508ca7191e120419485f301aa035c67a4251a226272446d807500f224ac74987710ea63894450422f8a4e3f12094c1bb13ad02c609480af01620c742b0822f16ce2a3a117c00b0b7a08bc92f80a1155e1c8c565422f8ae216f411783f904a210c456543f98ac22d9a117c5610b7a2d9c0504129815e002c058856d0cea0c740df8abf152219f434e87fb0ff21db43b1812906160fe42b88d3d159e15d411743f9815e002c0df831d157e2a44058867d0d3a1fec3b687f90ec604a41858f55156215b433a8fbf045f115c56a41298a3a19f45588aa11f7251d47028311206e08bc847840e8163106c1af831d037e02bc55f841b0e1202c425381bf015e2b3c09483f888370c740df841b182e2e0428e8f510ff62e0419c8b2e8837106c18e80af1581106e0158b66816300ac18e81bf001602bc34c937908362fbc5b48be30bfe02c433e848f104a1a6c5fe87fb0f42552c21e441b837e002c1af8ab0863b0c7420d84930a3625a4239451b8bfe02bc94783a30d0e2b7a239c49308e6106c18e81bf1b5600ac28d835f1715146e2ff8315102a0d7c59f449388e6106c2ff831d015e15b47548d3928660e6c07f882515de2a5c4f78545150911ce20d85ff001602bc2398ea91a720e6c4128ab888e7106c18e800b08e60d7c6004473801611cc33c841b0bfe25a45fe85a30016419c58b44738056106c2ff8cfa8837002c0df80af15620c740df80af083615b44f38ad5152250cc53e80ff0a89106e18e80af037e0fe656a8a91159a40cc18a85130ff620643b685710aea2b3c2b484b3227a44644a78aa0863b002c249417fa2b61712057c41b015e53fc0bf831d0c020dac5aa932f07360fe42ac861b1695106e0bf831d015e1804334841b08e6276462c85610a361fec3fe890917ba0c2c4d692e520b6536402f8c7713b6)))) (q (q (ReplayFast.packedGroup 6 0x2c2e190331c120262021c041000203ec0874035808600dc00081e30092002c07e89cd0efe00d207ec001008240ca024c041006e000481980fb03d6012447040fb800201048198043006e2734024d4430091010e07d8043008200049558637076a0fba07dc04100021a6403992ab195218da024d2ab0c6d010e02080010086012481980fd1ea625da024c0370df2012407d410fa556167c31b40fb800200dc005804111fe19f407d40fd886a00da07dc69d00010266470910b1261012633991348087000402092ab12d218da020c0370ff60124021876d013219d42b280410c0e0112020c76d0ea201d403c80410c0203560f4824c81331db404c80d501f6245c74988c681f70004005876d1c121be43d091350caa194c06b80fb1d2624c46d6891281f700044708dad1185035e03d80750bfe456206ac001097e002a04cc0d70089010e3fd87b90132214c021404591a23a4c49040438f721db403b807b00860354749804481ab1ee43b689171d26010a04cc0010b861be403b807b135e441418c899a809301240008699079a0faa024c6730ff61ee403b807b0092035437c8e09013224c2074d09d10f21ee43ac875100ee01ec03a807903c6093415086bb0c061934489853b1aee109448e40d58ff601243398e090ff61db474986f90f7201dc03d88e11f0244d446540999f0244d448e40498eda1d6403b807900923a4c17988aa809321e4458933b11c90116882891c808701dc03d88c7220a232a020c0010b8621e47498870806f00dc9c8894303d622da01bc001006e250c057887e806f22dc000869900e601dc03c910b121a0c2c219887f127600ac2899229271e23a430189d50e9624e2000c0011142000446d8001008226dc0248949006e241c03b807b00ea01e4021892b13aa27747c0827b03ce53a2021c07700f23a3a020c00100ee01e446d80411d1e24aa020c00111b619bc0248949006e241c1ed874d1bfa263c4ee830f0c06158435792f6806f000446d8001114201240008949006e24ac1888b5a806f000401b85610ab2263c1ed89b6806f0c2c000807300ee01ec03a8079006e0f6c4db933b0eba1d5c3a987b71c4a44144e48433134900de18580010cde01dc03d898f0c0600dc4db86b120b620447d987bf254a4a9c88281e3139244344d240378616012400082a900ee15a40aa803705c6329201bc001131e180c142866f08aa3f2c7d980ff254e4f2486685d313910006024800100e605ca000c099021e00dc0208e85000219c403b807b0ab21bd48ee8ed50086011445288e1132626ac33786031ecd010644988f9119601041428dfa808b0c5403b807b1f0240c49a5404380ee242c43a88f311de15d43018e86808323e418a89be807f040c2a2403781aa19c400082930d1601048ec810f01fa17d42f9823700e600a401f830b006e50648cb80fb00020c2c07e80410bea035433882930d164764087803f046e01cc014803728323f44407843a806f00dc000830b0089010607e8001006e0bf401f8099061601ec03a80411aaa36840218d71008b058c8b7404380f601d41a88d93064e036c7ce909d19ba03a46bd4041800200dc18581aa806f03f4000829300ee01ec70580371aca394c15e904d0e7238fc71d821b19f900de01f800105261a2c087830b0ce200dc0c2817d0ade479c7e8403781aa19c400082930d164764022810f01fa08dc03980291c1600fc01b8093008601047bd91970ba64d9c360814f057e04d20a7c0771c6e0fa435684371105035601f800102a23c0a022c56d281600fe00080fd046e00fc3ff8235061601146b2816922dd011603b807b02ca410439c8e4f19fa087c71d403f800203f411b82930d1619c4039807700ea47642fa948d005200fc0228d6105fa057488f822b1ade366c2c78d98808b000407e823700e619c4149868b23b217d4a468029008e01142e992f316e252bc03a814f058603520a7c00105261a2c087830b277604d633891d91ef6465c7a6850b0a5223f40c4825081fb0004149868b021e0c2c338807500f20c1c76c830101fa0af409a816502ba461c6b68ea51b1a163c6c586a523ba3f447bd861f063904d6000830b021e04d47fc81f10b5a4eec0e8413580020c2c1498301021e03f415e830702a21a2c338807309ae04d4059802923b217f209ac00106160a4c180810f01fa0afc94483070d1619c403a80790356355c6ba813521ce42a46c1821f19ad04d68c380751aaa01e4a0c8d6d1fa20494241894b00cd03f6149830b060e3b64345867100f601d403c8eef1b0a4764752815f1de603f4049919702f103f603c807b1dde01d46c280fd02f1035674d84b701aa0c9a087d4110001026e0aa8fdd061612b40ff8bbd12da23aa04cc001061602649e2893e81330264474887f000201dc03d88b7062e24ec88287bb1f664cea04cc87f00020c2c42388b703ce026449f810f089a24ea04cc66f05261d341ed8e21129a24e407f86af0ac2492422a40018136026403b8079000204d44b583130eda1e0c1a994eb04f607d209ac07700f2056c4524001800221e4345807500f20d5c45881bb04f6079c86990468003000404c807700f601d41a2813502c224c44728315029d058604c8001026a0d14338807700f601d40b0890b0622395c6d0816b02da45aa0b0c099000204d41a2807700f6) (ReplayFast.packedGroup 6 0x130a039c037008251945298097213a078c11e80438c0627c2020c0730b5a41cc05e80430756025c3078041061e509483b407380860eac5358097006e29944f887a90c02012e2ac823c808700dc532834f0ade0c2c0228a6b00863e744f887a90c02012c5398073052600dc53286b1012e0d3c3378559108a3f6435e881101fe1d843df943f26cd01ce04b866f14321a0418a895a8097275422b82e3196101162b79353020d010e4f8830b006e29ac3008043009617e443e804514e60c3c18a8305060228640a6812e80970c2c532865f0cc2194c8908307261a29740a088451d0d011601b8a650d62025c33786050c1e1f7c539404394d627c4762813d13620c2c437830f04c500de0218a73006e4e2c1c24037808a29ac0218a73012e00dc02580ff205a01662a687568097025c2b2913107360ee41df81ef14a62f942478561082e27c485a86030f4a3a0a01bc04514d6010c539803714a6010c539802b0d66011453580970cde27c430186bd0eea182a022c04514a617fc0218a730ac216f404b938b0f520dfa022c043285229ca021c043066221ac0228049861605547ee85ad09f247bc2c5404593e229ac02183310d5e025c1a781ed008a0a84153828301fe3882022c3db14a617fc04b866f26a1010e04b831300830a1c6fd89f0806b19b485640178cfe1abc4058faf0f6e181436c400b97763e4c5f5400180e6000400b87fb0d3a19ec31b8e010016010c00080170ff61a7433d86370c821a848198041213a264c0f18099201e2382005c0430002005c3fd800b0d3a18f48198075006a3bac4e640438002005c3fd86a10a4220ca01ac001002e1fec34e867b006a18da01bc60f1c4d005e3a880370086005c04c80d501fa4272021c0370086078c84e807b00ee1ee48828049006e1e843b680010cd2035406b8563113601144d78603061615a40aa87cf1906115a024c1e3006e1e8400086690086427406a80d70ac6226c4e6860322c1010e0f1888d118e07b484e899a802f005c3ac800107a221c201bc01700024aac1b58636802f00dc00b804910e2000434c8073015e01644684037821e005e3b6875100ea01e4749801710f238940748044802f01243dc87590ea201dc03d807500f200dc025801703c60a9c15080ff0c9a44c40218099049a04d44c04059861610ca021c07700f6221c0218892802f012c01b800100921ff43dc87590ea219a403a8079213a15b4935805901f638944438017112501661858073226205547ee810b02120a6c95c8028809700dc02487a10ea201ec03a80790736012c84e80ef1c4a221c2ff805881df1e8403d80751136261430180598ac2110a025c7590ea2078c0ea92a5261223bc04c8874806f012401b80010d3201cc185843303e100de024800b0cea0d3c01b91dd0216024c0cf804a806f01cc3ac8049029e19d401b8027004a12bc02c84230b720eb41cc84f1065500de03980490ad61db474987b90faa01dc03d8075006e192c326828501de08dc35b80f70316243c1cd83b30226056c6aa829f0b8a35ec6ad89af0be60bf429e8d7f037235e20adc56b00e603bc11b890f00ee01ec0ae844f1b720a7c71d40f780e60e94077c2850c9601cc0ad816b02c6069c0778029213a03dc0b0416b80e601dc03d80791c8e17f407780b282c701cc22785d302c203dc374416182c600020adc2850c9615ac00080730316056c0b0844f121e03dc0b1c1bf11fd058603d80791d460a7c6ee415b80ea01e46ba829f1aa903de00080730046135c2dd82950f6a07ec31b860504d100de00080490ff23d5440087e30f721db43ac8073054603fc0c580f70cbe12c435b87b5046e135c30281fb02b60a5431b867b20d221f401b415b801600040df88ff24c221f44e640f780921d640058001054603fc0c580730ad60d3c34c84e102b608dc01480f7089e0b9403b807b02a2394a07bc0730eb2000415180ff2146053c33a807700f601d407b8d971ac217cc2fa82fd1b3e19946ca84ed1b361b3c98481bf0c86273207bc073046e00a43ac800b00020a8c07f814f0cea0d3c34c815d125235942fa80f705c5057603982371ba1056e024856b0eb2002c15180ff09c201cc0a78675069e01d403c815b1b0a069c1858151003e3ac4160811082b701cc03b807b00f2113c72385fd02a202ca0a7c66305060a8c07f8eab0f360a6a07dc07700f6261402189ae8093012407d41358d7614ea087c76d001601dc03c88b112d6381417888e111560c3c4e840fb81aa42740f1810f01f603f60f18751001601d403c80fc821f1d44005807500f2223407ec27b048d03563a8800b00ea035407e88ad111903f606a8751001601d445680fb910e21c403d80770f724414449876d1d260f6c43c40d58f721db4005807700f601e44cd8985220a26bca1483db139a25ac4904049900a1e243d08751000219a403d807500f2012406a856301f6427444d8603049611043e7827909161abc69289cc81f701ec03b87b9220a1db43ac87510016078c04c889310e24a9474982a710ea2bcc43c40d58ea2266c84e81e3111a026603a8079055d01263d0875100ea01e42ff80d701aa2232021c55d0a7501062878001076a407c4bb8517135500de005807700f601e44e6949f12420f6c4d791052612266a01ac0731c01002e01a80370082000403b80790086)) (q (ReplayFast.packedGroup 6 0x5ac5fc806b17fe058c2d68ab302ba2ff495587fb1c5e1d643269345162d05ae0358bff156605745fe816b174a4aac3fd875929922c5a0b5c06b17fe058c49e804880d701ac5fd816782ce05aa035c06b213a16b43388c010aea2fe4259868905ee1992035d0d1213a1bd4518806b27aa2f8c010945c82d705745fe85a3005605ac0588bff2a6e30043578fad0c022aca0b5c66b005605745fe8ab30c02380c3ee87d90ec22c5ca648e8b174a2754600416783d62c5a0b1cbfb156618040ae891117f9057649e8e01127a3b1499a85b302c22ffc0ae8237156602bc5fd8673072e13e444541618b664cd4762860d0ce21bd483e886507e2492c2a181d705721004a9d415d974a4cd43068c01162e00ac5ff94db17f6264479b8b1f03c618bc2238bb30479056e234862c81f754f45c9915f1691011600787fb0cd21f3c88b86b1008903be192877b01f5003e0ad869d0cf61a84819800f0a4229c2007c6a10a1e056c0078699007602f2007c15d0d42143c34e867b20661474077800f15de02bc63e40ef81f202bc565400f895619d44d483df10ae082c077800f024205840568dd70b110586255898b082a251c206415d8d4240cc199415b82b609b4350850f0d3a19ec81985130a3a17840ae86151d1a3ccc1ef941b07fe0b2c7c4415d8d3246cc0578ada82b709b437886a10cea147405090b3029f3b54044413f953e0e8453b85bd286e0b541d5413b9f0a2c2209ac4090c76191c38940018002427a097c0010921045e0009060822700043a1400980020022087c0010e410276000809c820f000438c40fd80021c6a07dc0010e3d03de000881681df083430b40e9a3fa0e7c4b140dd8c024fca06bd3d9156903563668099aa6e01d203cc51927c501ce661808080e31f64949405980ea016403880a12a6e47146388e0101aa01cc03c89d5013101e6a9b802b238a380409e8fa300f1035603880a1238a39e42bd8193240a3dd48cb8f7b004e004c29284df2042104204ccecf013101e62228ae280e301e49d68071032502963429452813304f416e822d172501e64af81731861016602c80790e82191203cc0a100e739dc322405980e601e404c8b25014201645da4099813202945a286f101a9029604c86f1014a2f3c06ac60f083d029604c80a503c64274624932d05f231bc33d86b3220240e2052d02b0eae406c7d980990d6619a43058c49265a11545704059a13a078c02c902a813302645f885ff174e25049888e01207219ec602409981322c2ca7f8aa481331acc04c828701621a4419f91c5206a1bac18789a304520bb46924099966217fc466936320723804aa3407980f239e203dcad7015e317203cc0731cee257c5928ac3176a3804617867b00f2308c28981c50d3501e64af81d880e7160c03c80a10de21a6495889d51d9e06fc16e807280f34e242c14073972208b463740718b5a434483991e2808b01c463c80731866011470b8c08808b01c463c8073186601e40228c7280f300045a5807118f201cc61989bb0a56299c630802b020614540dd80770e5e1e0c3e4813b27420d541de95292422066412a84671c5101d60388c7900e64f546194045808a16346304071969601d4639869913821bec015807118c101d60578ae480e701d40398c790d421fec03c8c7322762d2a03cc07307ce02f2039c3e7014a01e45a5809900f6458c5ca82851f8a26441cd852718c200ac03940a590ca01ea03cc0a50056318416d82a900f10296604807b0132299c0318075211a313c2db81bb0f961cc4a0a813e813331cc03d80452656318203dc07b00c6299a045c203067207ac111407b95ca01ec6398c7703d2380c3ee87491bea2e54113827b22c6302203dca6700c631dc03a83e70dea2d946a6852718c200ac03c82a922fd01e65338075172a458c6048b4b0376040c03b872f263501de08182de80eb147c533407394ce51cc9f14045969612f4039802b008901ce5a58c7929c601c69d38a66808b4f5461983a1040a040c5334043834221ca018c03100e2036473e80db1df6029c052879d1b3a33240378eed1fea00440098eb31bce0f94045871504321ca476f8117041e386c16484fb0bc500c603880dd1e321e746ce8f1525a600c478840419a3635142ec8d50802f011453580430082294c2b080170756025c2ff823c802f025c4f8804114a601145358561002e28e433783cd00a629cc50c86af25e21152022c041002e28e432283ea8087078c84e87a88083025c02081672722010600b8a39012e27c40208331079a0c241ed8053262a404c50c802b039e18040228a6a808327c400b8a39012e40ac3ae87610fb201042b38425266a04f470194f514d501064f88a650082005c3bf8a38808315643598097002e28e433786bd0c020c340838a6a806f40ac1d54017806e0104a328a5314ca1ac404b866f002e3b1499a860d04523dec4f886030d7a1d540218e3514d5010e4c88f752005005e0208a53027a010c0398a730cfe025c33780370082519453286b10d7a1d54529905b1f6627c403a884512b6079c9a2827b002e0a2c1448231049101d64f880970cde294c01b8a6520b61f5ca3286b114d61ea47c7877d1fb2291c1cd83a301fe267c52e4073812e010401b8a6500e60cc4a3286b113aa28640e789f080e700dc020946514a6025c0398a6b0bfe) (q (ReplayFast.packedGroup 6 0x333c66590b1033a095400e40db8ca2195428186510caa141c06d8cd481f30afc8da81ac81b7036c00186bf014e18b42508c8d0d8a1b1c33a8caf198220d4104821d196d036e2c78cd2819319c423d40bf8006067408b80fd04aa32d2053c00312f1028600180c7017e3242034c3f7199d019639c909080c302dc0538498803b1e54087400381920194030865100d2048400186530ce219d40a285e907c6007437f406980c2019406480030ca2195c169835d29c1018603281fb055203241a782790ce233241ae836d0586332c6578c9f031e018400b8119001e1ca4400873d0e8e063411240618d8a1b1c35f812b024a3234810806080cb167c001405d8ce619d41a68d428007194ca7880a10ca60194001805d12fa1cda02ec0b9098203e437e40038142036c03480650d7e000c8748d028007019405080db00ba194432b86710caa47ec001850309821da437f82cf05ba123205ac8bb1925019605b80b501421b1436386751f2a1ce403240f9901a121c27240e798421f3a064c6710ce607c425182e500ce420406480df037632b2064c65312fa0a02050c67303e2422c02ec05d234e099c33a821504220044011810d04ce19cc6648cb30586467c51f806680bb25540088f9480130024073805d01f22ca2004c0e70192017400480a103121aac5f440a180ba02840c48bb901ce0c5c00440f9a6560022050c0e700ba00240ba80a101f248940f7875903761e0ca75932b1875039e0c480e6834f105c1bb414b8c0233da073c1ef0296028402e8c3b01ce30bc61380c9165200240fc81031e1206ec8b18be881cf06ac073818982c20022073c0090192039c0f782d900ba30ec5948c2717d2040c0dd8de528222ee2073c0c911ae0022064c59f0191017e336857500bd032602e8b7b01922fa40d58c3b01ce2ca20b1c1630d79039e142831500ba37ec56340c980ba2dec064805d184e2ca414280090dee19c489a8c2f21be07ba02fc4a71cb10176004817501ce017c07c844514f606ac07380f9034e017c2228acb0cfe0024338943d03d607c40c482d10dea072c02e8243037d072e00486f503d62b2c338876b037d017630280090dea19c413c86310916017418981bfa3ba2a7a02ec05d03de3c3c3c18fde80bb07bc081805d2a622b020d3c14b01f2069c53d80e700be11120d3c1a700123f14293800902ea0024073805f01f207c40f5871115820b446e6810303dd069e073805f155e052c22280f8829705d400440e78296028413680e68297069c565814b1659039e0d380e703562dfa073c1a70d7606ac0048b2d06de039a0d3c1a7037e29ea0d3c1bf034e00240ba80f90d762a7c1438cc71f8e4a4a0dfc55700124adc0a5800902ea03e40df834f0826098a0dfc0090dea155c3388fab1625052e004817501f2380c3ee876103d2155ca6482a7034e052c4048ba0834f1fb4004414b8892503409881ee81cf05d407c40c9845e0022025d03f036a0322004c1b901f2002405880090372012c05080e70296069c004800f10061f343fd87b90f5a02845658ac128de2abc0df8ac3038b129c2ba8e75005906fe00483db07120f0a0d3c009001e1be47b68f6f15962b046d6837b1585052e00480a101f2052c07c80a1001229ec56594db0785052e1b5800f0ff23d542e1829307b60054082830f15962b1caa98ac2820b0c2c1818301093a053428240e7801206e4025800f0ff603e402f8945157d03261898fd4809702bc07c400b83f606a2004c009186215640258b2b0cde002c149805f06162b244ea8c3d017a15d407c860103da204496587bf0c9a19043f5912f12b5012e56481b901f22cac5be860106de167c09e400b95922eec005804b04da02f2025cb2b001230c407c860103da012a005c1b9019100265958ac90a5e25cc2b481b901f218040f6800b05ce0f6c1858155037e3f740cd81a7001212b45de89ad10c10026337805f0fde1ebc35e876101f225bc6148127078e41ac94b8e390b4e169407381050296403400441bf80160f6c2b08c1e80172b240dc80f903da18040508c3d177640ac3ac8783047a00ac919800a83731c3c05e41ab8e1e02820d4c30f2a41069e81e81f6834315bc04893710305067e2b786190be611720cdc299257105b6347860f238a05b209ac00f0ff619a43e781352aa2261c7c341358cd21f3c09a955083330c7c35a836e832707c41eb40878e1e382418686990de63d942b786cb03960b84043418ba40616620bcd1ef047505d637a87e9004205e40ba86f503160d744ce418b82f20d6c0c541798b5a05d437a95270d163ed429481792a46235c5ac81930e1e149c33984f90b9a0f2427a82d7217a4774a6341938ce60b0c70885b109a623ea0bac6f502ea204a00cc345003235da0bac6f50fd21bd4319817902ea434422884d51ce20f220bac6f50c664824351819302ea4344223951a82eb05e45ac8673213a4344738817506e5064e90482db2542064c904835b05b5064e38786f50c663e9c672818b8032546a0bcc0131ff243d41d790dc82eb42ac26741738c0a50aa0b8c19b022505b6378862d0dce25d4372416b84062bfa0b3c72b03c1058e18a82850f121d8438583530e7e4a920aec603006902961858eb080d701ac3788163014a058c5b4816717f605745fe82dd1d9a08b20b1c06b02ce09b45fd406b9802) (ReplayFast.packedGroup 6 0xec4601403f80ca029a019c16100090006000800500ba00040028161168e2a04001800500021bd406a80750d5e1114131936306264774585401d8d5e19bc0b14001800a007401f8043006600040504033807e010c00280a10ada00cc00e8005283e151201fc033037600fc00e866f0c0201a42b681ed0c02411c674878480d31abc01592ba807f00fc5708033000a01a428785290a4e00240398ad680d30d3c06b803f0066001457093d50012330c0f8851f00c6399c9f38d10807f00cc2de8043003a0014549803f282a1512019c005013227ac01980430a022852019c9eb0066293430186af03da09ec3b592e90756285418582930ac201ea019c9eb006643bc1d54033a5ea0012000c02b050a0c540348a5700021d943c1881d22963e7c1a983551f7e094c2bb858f025e03ac07291d280030c54357866f0eb21f3c95288f5000204040198353048a27aa019c1bd036e0a143c287810f0e1d9c7aa87cd22963e7c9308fbf0b1e466c1308112800323d408092a50066078c42c83150d020a1441e8fdb06aa15e40e387850ece452c00084a90fce16fc2d48a611e6e298a034c315000a15147ef81030f061d640ba8f0518b900fe5498ad7007e27aa021c04315c205d40024055a7aa0012021c003000a05d40f3827b0dea015403a8e130ed601a4185829323ba010ca09807b83ce09ec337811d1ee50156002868b13aa40d41ca8068807b0cfc348833a800b001400ec16d00e9001604380550d9a00f400280c518062e4400e8c6f12d2024a00ec6cd007a031404086cd007a021c00280c500aa300c5c883150b26007440a8207008601ec62e90b301274a049b58a6080f70a1418a85931936144c75091c324e642ec40c8101037a11d40b84055807a02c4002c03d001e20143c487f91eaa20043f187fb0eda0aa433c808700f6024c55a8891154a40fc82281d3245e064412b80cb08ea015408384d10e6a00140e6814908dd024e01e800f00f61b3406280af01b101ee04e803d0d9a00ac062807b012602bc5a293a714c1024e36680c515c200f4289835f159e024c18780da8127000c149830b2a3a00f400787fb0f5a0c047058235046e05440a68b05052e0e6c26284a50d2e0bfc08885f5012637aa06dc087156a00f433c80f8813b00f433c86cd010e1b8404e80db0616547414980af156a03dc0218105061e03e606b911481ef00f418580af010e2ad4149951d001e1fec3578669128a1f3c56791c9061e041206dc09d010e00f406d8ab5266e2c6206dc03d013a19e406d8aa51da62a0206dc03d013a003c4028789266e3e4c585409d8d9a1b8401e800f013a03663fd875915c22f3ca648b44813b00f436686af010e19a4185951d0df62b846019309095616ec2dc8a610cb6138c0dd852100121e2c62440558626527c178864b05220a3c0a4873b201a1f1407b809d0c1201542ee40c9a06620143c487f91eaa1fec3b68feb24b240fc917904503a6065c12e80cb08ea1342043c03d010e03243a580c92a264272064c003007a0166186832f1ec900f606c8b49007a31340648c710bfe2b8c0f68059172608f45e889d520264b2c7ec864b01fe41ac1cd839f074600244cf8c5e80b32d240648c7115c607b406c803d189a17fc33592a50ec201645a480c918e22b8c0f692a50eba1e943ec80d9007a31342ff839f091e383c21e954b0279036601e932481931c3c062c5ad02f10236001856f244500f6001856f24462b8c5a4808d17a200f48778c06811b000c01e86cd0d5e26e496b874b18e219ac5718601169207b406480d918be00ac40887ef25961ecc3eb864b0c9a171c96e839b0012031404680c681b3000c01e92d713721b343a58c7115c618045a481ed01920a4c0828337066a2c14481931710c2008c73740c99692301c36686af17264c8407d8285049d031e185829312fe0c047058235029a02ea062c49516c500f60018075261a031c03a8b4917a21c3c0628c7115c6230435d81ed180e40ac3ae87590fb21e0c887803d0279031e01580c5800601d45a4856f261a115c7d18bd1061a2b8c1438c07018a09b46388601027103165a48bd1050e2b8c5c983111bf502fe00191dc816b0e8400440a782ea300a050c1751721020654080af168901a60ba8bce80b34acc02c406583d6020202ec1751689013e0f49518808740148808601159d00f6a67868d105a1e34746401d850a0c5433e8fdb05624dfc2c7870b2665000e8ed8043003a000c35f803d081618ca01ec03d0266334a01ec01d0d8a1b1c33a8321007a19cc33880b4807b013c00e806501b21b14339867100ba010c39c803d05ca3d9422f840b19a5019600e86c50d8e19d4032404f803a000c064804f081625e2027c01d0006194433a8655091a46dc0768509080625e200ec0030d7e18b400e86050ae2476c65986730ce222ec0b6919d080d010e02186750ce2347a021c6710cea14b4669401d8ca219540278503191a0074004804f008601a466940438142007464686730cea0e1c96c80428143000c660404f803a0c8a021c21f196500766648c8d014e036c66a80030d7e18b4202840109420f9c37e80f9003a32f465f8cbb06fa11c40ce83d50f1e1e4439a804f018a0284655804302de057c65c8c9519460bac82f404f833a013c001825b017e32e416181d6803b013c0638cd108e2))))) (q (q (q (ReplayFast.packedGroup 6 0x136c084810b0d2e2632028c101021e0004058830b2a3a0a4c00780af0b7a01445f089d513e615d490b8933061e04144f440518202043c00080b10616547400788050f12200c3e687330ff61ee43d682a9015e0b9c29080511ffa27542b78abd12a6275c2ba9217091606d429b830f093a01aa028c5212246423c9d081bb0252033c12a818b00a206742b980ee821f02c42de83db1bfa3ff44ac8be0820302c400787fb015e19a488b87cf0d6200043a68dfd13e6256455e4019a13a42ac00c804980920312072c65f0201024e0b68a7f15be536c09d405d873a002202ac01700aa3034429805c80db410c1774055969e01b402a80e518fd01b65eb8055069e2dbc5ad8ae880ab01540498bd680ab2d3c14380550002005c98e90df18ca044485980090a3e01b45a7805500024c74087405580aa30345a7856902324e2c2bf8d0517ae050479d8116823331fc090811917ad048602a80e5181904665748055181a43bc5a74111aab2314c2b08b4f104e08f2072c12501ca046462995590ac204443578355071a18d43c04119824a03941ed8001263a04441aa87830f021ee47aa86d71fa6181431f9287296614d2072c30f069e1b345b78315172e0a4c70581511bfa4c74072812513961a5c08c856d095603ec535810b286a0bd208cc05d14d5045e4718111837629aa03bc6af0ab215d44ad880b0c7e1edc3f5405d8bd6319402e8c0d022e31fc03b8bd7024a044203bcc0d0376157ca75878300ee2d3a08bcc650d1e1bc42158b4e80bb0c3402e8c650abe556408b8c7f169e040c04991bd17ad045e090853f0d5e5564632855f1d8604942b48bd70f9e1e0c08c94eb022d046629f856902310486357955918a617ac6328ec302423b0c632855f0bd6556435785691332045a092c5711f2e14fa090c001023b129c2af9194822330340dd92110fa21e2460681bb208e2ba2036c56d095655640368111023306ec08bcc0d02270c3402c41118b321f243ac88bb205501b62b891450a7e31fc347806c821f29ac14390df18ca15b43598fcb01fe1a3c88e810f0ae201b2087c50f0cde29ac4cc88c11819039613d8ae881274e2c00086b10d1e2d3c93d86f127a611fc03689d50126183c76a931d01ca3d345cb81fd2ab2319440585f7027a129c2d08e4c820f37f4000400380063d3a00fc003003d040600183fc81fb000c89a40fb8006044207cc00312e10226001808881ef000c78940eb800612d2072c0030d3d036e001827081b3000c86a40d78006178a06ac0030589032e001838a8187000c1b240a780061742050c00320110276001948c8137000c9ab409980064b5a049c0032619022e00191de810f000c36540818006199203ccb57050e2f7a03ac1eb20a501ce01f8699037101962b38000807f02c400dc0330012006c5b68b1b0a3a4204914401b80ca00fc00d86f100e63b545b040738012019457d82870a3a29d492840658066019403983111f064a048e6407380ca00fc00d86f11daa2a9a032c003003615b433e803f25021a6c3fd88050eda1e24032809724521e5c2a4830b08ad019633e80330d324a0434d88030f9a1fec3b6801b0ada00fc347807300ca01d488e80c3210613fc3a740758d1e13bc036c60f06b10196171806d00c901ce00186f1029d01b68e280030956448403994290d1e01b4321869f022216ec084886112523e940a0850d1c0a15c43e1944480db000c255912100e61a3c2b6866100da26d467c8db1200234a42fb85fd04e205940b782fb0366067a036c00309564484a14868f0ae216142c384eb00da477414d86db191501b60018661224215b41388db300da4004849921f1eea1b0c0be81871a4901b600484d900da097c1f4407380061a3c255882d07c2385414d86ec80cb000c34784ab0ada447489b80c30d26141c084838708da53c4332848507a60774a67403f801201cc01f8b5115d601942918a6c80cb079c914403f80e600cc18a8075050a4a0401f9273070647043fc8805024a1d8c032407588c637a49394073801200cc00d8b99152a01cc28e915510061f345cc89010136285c094800080e72bec5b0885f0a46285a034d37d15d501961c182850cfa0ad43c4927321760c5440c91c328aa11d412b819101960f6407e401b82da00cc0048c8500362d440198009190a006c04b80330012321400d8afb001232149b580330012321458d801b82da00fc3fc87630ff61d64032867900d2006c5c48c8900d501a601f88050f121fe43b187fb0eb2285c6ef8a35254a4dfc10c9454803705b401f87fb0eb2006c03b926716c2158c62183db170501960b68b9914da326c633405d8ade0166001912880ab000c1b340439782337c22a403fa25a26ca019c00300b100165cc84070ccd00060028175007e00046018001007e28cc02a800900c600cc5b5800516320b6c0458865180900fe01f8055001200147e285270056010c019817500ba31740508b45073a0a1403c405d80aa00147e28527007e10b40ba83c700120e7c0f88cc31d79010e02180331429010e0028175007e01540048097076e298201fc03f00860d6c0024043987e00140ba8c4900aa2cc47e2850f00120194526403f845e0012019c00522c6000402a8b1900120014519851f006600fc0354033800200cc58c8941000a15b49a1940b0a4e0e6c55a80ff212e) (ReplayFast.packedGroup 6 0x4fe35d9300827b4f54739413b818605d45f94139822e41aa09bc5a3023104d6247800882674b2c018412f82a6000202ac67f2aa61dbc40e4005800a015203cc00500f104a6002816a824f00140c94017800a005a092c0050831048600288888237001427e4119800a04f208bc005117504560028c86822300140934105800a096207ec0052ab103de0028a0c81e3001409b40ef800a2372073c0051759033e0028c448193001456940c5800a2cda061c00517ed02f60028b1c8167001458740b1800a2d02057c00515b9029e0028aba814b001457840a1800a228a04dc005182901be0028c5a80d300145ef404b800a31b2022c0051785010e0028aaa807b00145e54033800a24b2018c00516ad006e0028a9880330014543400f83765552006d3bf0001002e2568000800f0a4c0404005801a002c0b6803d000e00145a84007801e0034003801b007a00640188bd5169a0a1c18d8dfb0066302a018c019001e0034003803d25563c9c3fd8c1d16190066006800b000e00f457d8b6114ea521a007c00d001605b4003801b007a2bac21c8ae6801b1a640b683eb0032002e0b68699001642ac2d680bd018a234c050400b801a15bc089800f0ff61d640b6803d0016033c02180fc801700f4006856f0226003c402878910021d1c3fd8759000e1a645868aa717524d149be827b04420a0c005400d82da001c01e8bd9001a003c3fe86691eca00c40228aa71b7a1152022c16d001e1fec0068007007a2f647b280450eb2010c0674045807a19a469b80e68087003c40287890ff61d6401e8f931506225c064403198aa2f045688b3321de2fca006c045021615b400683c12001003634c816d0dc200340f886c30ada044c02280110036010c5bb82e5006203c2021c69902da1b8401e8007008a003c4ed83bb00024cb409a84a50cbe0412006c56d02261a640b686e1008a003401e816d000e2f6400788050f121fe47aa87fb0eda1d643fe8669015e1f3c610804b00862a9a006c6990216003400890b30782484c26e40458ada044c34c816d0dc201148598699001207c4172806f1d6634b40318066808b1a640b686e1007a001c5ec800f100a1e243fc8f550ff61d6433480af0f9e2f8429080ef0162033a003c16d000e1a648558048807f075c10995051a7d001e003801b0d3200fc02281f105ba01a48d4929480d300fc0228699000e0b740f8801b00d2198c32e80c3252901a61858371060100fe01f804581323d9201fc015000e401c01f823520221cdc7ce80cd0d320b74078403f800e401ca2d9011019a0c2c180830503e219840aa85f90bfa1de42c4862704d6037c683400786165474149805300361a6404d91a9046e00fc2b481551c3a07cc18780690ae2046c003901521920b9468e403f803600fc04d8235061654740298699014a029c984802b008a46a423540a7814a026c11b829301ed01a600788050f1200f47f98068814b006c0298699023e00fc04d85b90cbe08d411b830b2a3a0a4c01483bb005602947058045861e0cdc000898b008a213c90b8c20814b006c04d823723520a4c029869922f6548204dc00f100a1e243fd87b9007a014c149803f06160c1c180814102a205541878001022218142fc85fb0e3a197c20b83bb220a2b649be806a807f2c8c01f829300a61a6400d830b014a16ec2d7952101362c8c01f829300360c2c05285bb0b5e014c34c81f12a3a0cd40ad86c1022a029c08f80b2822b026c05285bb0b72197c1858b23007e014c34c951d0526006c00485fb21b20c1c0aa8ccd123e138c1728edb232e33aa04dc0a50cb2197c591803f0526014c185860501360c3c08840a586162c8c01f80530d320a4c00d80a5002216bc08a86050352044208acb23007e0a4c00d830b014a00442d780530d3207c42fc823502b61b04a9080a7802245ec8c9901521923a6a052cb23007e0a4c05285f9046e03da052c30b164600fc029951d05261814088830f014e0292088c00f100a1e2401e834700d301a460740c9a0560794064410f909e0e9c052401b821e0b1c01e89690035043e087829306d1043e2d9928301421a5404084a50b6600040b6800f058e00f49fe8e2f18ce2d449d38a6c820b38bc6104101aace000207ecaeb29922d42077c03d154e2ea477f8b0c809700f4067804b1f262a0a067c03d156e532458d40af807a1aec05740b1807a4d240dd904715d502be2b092ff19be0d2c5f94073a57a000200cc5ad0d321c3c0399073003100f62de80330079024e07e80008113105c028c54f000100f6044803d015e03bc0288cef012625145504093815e0144677803d019e02c400787f91eaa03bc08080af0cd22a2450d834b0f9d022601e8051011100f605780b1001e20143c480510126043c0828aad007a2a72087d1c5114d041604980af016204141008abc820b02c4049800f100a1e24077803d015e0412049c0b101de1ee43d6810f093642cc028800f10061f3408880af022a144c04941158ade22bc11980011536071403541118ade22bc0578aa30a2607141198000821f02bc058800f10061f3402886990012043c43d813f153a14745518375000204a4198410f815e536c53c846315360e2400041058eb2489454441018eb24892077c7fb001e02c2067c051016202bc0078cef022a2ac2028c0b100a200ac14985590002)) (q (ReplayFast.packedGroup 6 0x3a011c1eb00fd007e0b68023003e17fc00285ad0ade00540b786c10372173c2e6806102b235da00fc56f0046030c0378145003e00542b78045062605bc2b680cf094e1ae43608055083a0462011c16f0d62155c2b69199101600540b6803f094e008c04d80bd01ce0a1c11e80290e02078c08b867f0071008e0b785570ada4664013816d007e3a1c00a802300a601a400f85ad0355014e358831305d204cc024c1e3213a045a011c5570d621af43c4802306a609ec052403f8ada4664013801502de00f4035804b0626008a01ccf370231008e2ab86d502921ac42ab880b1eaa1b5431f8022804f05bc0b685750ada012c0b78031002a01e486f80168047155c02d81a70dad007e2b7816f001a00140b6801f0bfe051402280c300de045c9128fcf06261d5c1148f551d8a554c08c401f801a05bc2ab816d020a001433587f5003e1f6420b933502324a4c2228018803f05b40068105000a19ac2ab880b0f6e15b4011801f0162490c018402380d2490c01e401f8aae130c002401582da0054024800d803a0c2c002801f0072008c0b6800d004e045c300810b0d6215b4673866b0d621fbc3eb914910221efc01880c50aea24640a38417085e4cd409b906a804f0034358816d003e00e400e80050c02020c01f81390d621804335864b0052009a01fc083003e001404f811480531ac440887bf0145009e300803103da04ca011c027003e05b40068015004600a432e8293053616cc76293350c1a08d41c792e08053007c013800d02da005401180ea804f046400f803900a5008e01180270b7600a200fc03f0232007c0158053801a1ac40028445003900fe00f808300560034358801d000a18044b480b5022e3e4200fc03f017e05b400a84ab2242014c311801f120639bc01184e280a7448464584e30eb61c5a01cc02b0ab21ddc01c403f8132014c170801700a60c2c4d68059001a020c35881f1022e00fc4b48def02223aba01fc005003a046401f8edf029604a203bd0a5016100a601482370e3a17f42419564803b0074055848b0df201dc2a1811880ef02840b68049000a01dc05780a9094e0074029801b03320062055c01d0156026406440ab82da007405583eb000902ae054816d014a15d403b80af094e00ac00e805300360e8c9e694a9003225a40cc811881530074048c16f022501de4d6801c80730c2c0aa800b177a15b4185815501e6066c37480d2803b02840b68049000a024400e80ab0105007605d8091019204d4050816d015a122c05486c1003a08dc292803904ed007600e8293014205b402480050cd60034052830b06020c1c187814100ed024600e82930176122c050816d00920c2c0489317120621843ad85bb1d8a049c0f8816681230074054800d02da1b0405280a106160304063830f066a0cdcaa981191d8a4cd42d982fd0122001a063c083003a0a4c05d848b014205b40248005014a00342ba830b0606043c0a094a9016a4fb2060c08302da02940068575014e20843e69303002d007605d848b02da029400685750ab2028402480a7003600747df80fd103a20843d687b90f9a007c04181c50b2a20f200fc30b262e240c430875b003e066a05dc16d014a00342ba80a70182006c7df88210f9a02ec77140c1814205b402480c101fa034424f8497018d03460f881171d910306050816d0092001433580a5001a15d42ac86af014e166c05dc1bb002d0076052801d014d02a60548605014205b405f80ad1daa020c052800d0aea0324024860d000a04641d1867f0da242bc40e40a9814205b405f80a9015b012407e40a9817e003476a8083094e19b4064856102da02940548417227e0014055c09f003102a62ba805a803b006c00e8018813f16f407e800d0d62156c04f80c90746045c03f40a38b4218f4230409f8c020034358855b03da3f640818016810705b4057800d0d6200540248083005600142228118810705b402580af001a1ac400a8049266a00ac0028ec3082e15d430080b103da1af4931805a801b05540064015aa5e0052006c16d02de0034041809f015202ac056845303250036185816f010e05b4051800d031a064c0c884892ab9028e1858235060e0c1433091aa801b05bc079830b0336028c0c181812326218c14d8029060e00340b880ed0e4a06c40c8801701a217d404e84ed06c204b2051c16f0146064c0d29070814703040b7830b0176037c07080a3061605e45e290be82f32f1418240bb8176233c0d185d7000103060e080c081e705e40c581908123108405d81a1012203cc0c2419382aa05bc0c940038906000a0dbc563033a0174266413f8b4604fc388414f829e2c820dac0b103ce02ba0d9c0631a1105ae6a78d4919fd01460b5805080ff19ac03f41ad88ee5592003c697000d06ae357880b0f6e1184921867f082e4cd408c400380065592004c3fb001106a61f68008833f0fd4004406380c600220cec5190011065e2978f588003154400041938aa600020c8c5550001063e2128000831b109c000418b885200020c4c57d0001061e2c0800082ab05540004179897200020b8c4bb000105be2b4800082d71594000416589660002030c0ad00c1058e3418fc282bf05d4679415b82da1d2a0a9c16d18cd05462ad8f1e829f16f42f641498cfe04620a2c145000a180400c414582da1d2c06286030031) (q (ReplayFast.packedGroup 6 0x3fc008836d147e001413f803106da0b64001401180023a9a001c1231c2e4f6a000c005006205d401a81f1061a3f1416c800d0dee0114023827906da0d7413f8e330126000c2cf88c50c2203340a6830520da08a414180110e0a000407f817d0e720072000c0410002003415280150eba2b6c0388ad88023437c0004003800a00e41868fc50062011c06c827f06da01140ba803503e20b6437b800302f602540088177003b28fc2778d068007001401886f7008e024c001803906da011401a801d0092010a001c0051f8a00c416c86a300050126002803102ea0c347e282d90d46003406583cf23da28fa021c0050086015a023c005008a1bdc3194045800a00c40ba81f11f8a0b6487486271d36167c8a04035800a05d40b6801d001a00ac01882d9000200d45098a5914be17fc35781cf13d100d6002817502da0074006802b00620b6400086f717c20f7401a8092803b0034015801d008e1d7c3d98044808f001400e803105b22844000933b13cd01160028175055600345258a4f0eba1f6470b80051f8a143c006814f02fd00760488005003a00040ba82bb1f8a143c3588045020601346a04045800a05d4006802b00021c140e78acc803b00140ba816d00620b6400e8b848087385c03140418002003403a403f82ea001201ec0b5040900ee09e8004804715c42ba816f004500d600280011f8a143c28840319aa6001200ec6af000200345c18a9102962e02000c0050dee024c0028e1702ea3f140008135011a2ccc0068b2f016a143c01687b10fb2381c53e4001800a05d40b680971c2e018c7e2801d09de13a4006916320ea03d46a78031167a2d442ba800100ca0f1c599805d1a7500c60028175012e385c031800d06b60f1c0748d3a803f011c13a401d800a025c70b868900c6007c0e193e722c6050c6a580311a4202e423c847d003a482c02082ad15f9007e0028fc5012e00e401a830d1c66385c03186890a1e003437b9163028628fc07f803b02ee00f474d835d003e189c0ed82ad1aa22c0457b86cf02a2353c0c38189119100f6002800d02ea072201dc00d27dd00e60028e171f8a1bdca9f90e90c6500d67448d4b025638aa018c0051c2e0d6c80b4029a7aa001200fc8770009007600282150116197c925401b9e6a06a46a5401982d6023c0cf801c802f05547054015a1b60a92002c00d0009002e0058050800b006c0158015000a005c014803c802f00e4002c16d002a04140159199003600c405888110f7e1f3403b8005094e15d483c811d073639ec062400581220012007c18f08b50016002800f002a05b400c80312332006c01586af0f9e1e0c7c980b2801f003c015801b009208f2007c02b001e006c00a803d00fa005a002c01501ce05b404d86af017a466400d802b0d7a1d8400f92250009007e8cc8015003605b404d86af00561af43b080e7065a02f2007c01f014e05b400f809b0d5e02f4035839b2332006c01d801501ce53243b080350d7a030c2ad849b001d007e0b68015003e00f402580b1050e0c4c6fd80ae803f05b400a81050736466400d8039016600c418980190076007c2b192f6803f031400f815b0009007e062801f0936117c042801502da006401880b306264df4a1888ac807702d40dc80048073006c0b68015020a494c00b403384063f0200dc0330c06006c0b680fd028a02942d6801507d647bc2e78043014e3b144a581e302e60462019c01b01fa16b40b6806f0192051400a83eb0b9e048406181e30065006e01f82e702da00e40ad80050c021aec35a80af014a52a405a8045266a04642d1867f00a6019401d864f094a01cc0c885710282006c34b80db0cc2044c07c81252765006e173811b003601b47f640538cfe1aec35a84a70aea00b432793ed0f560ba482c4045882e0fcc0c7403f82b600143008015008500ee1438144807305b401c815b000a25a408c82410b46180400a8043014a046c00d828d0d72080c4c482b10eca15c429880728073023434b815b000a0d8c300816d093625a408c85a3002a02840578043024a029433f8145050e15bc427885500be05940c78191025e03ea019cfcf047e1daa014c1b50479008e0aa8000801f01940c78458801b5074007800c803b39747a185331e79003e007941d0371003e5f6941d001b05b408b81f110a6507400782dd001a0d1407b8eac801f003c0ba800f003a0ee40dc401d803a003c2b68ea9061a057a00ec01d0216007400783c51055007600781b90956003c292803b229e0ee408f91d4801f15b400785271fc9003e00780ff000a0034084810b003a3f3447b927501422494077401d801e042c084800d01fa008c75483a90736007447b40238226003c1728017022e07c47fa81b2803b001401980f124e203ba007d40b02da0034002800f0c0212ac270839b286653f400b8697003a44847558853004644cc0f6885528721e1404085a10b8e1f743b0902b01ce009e0dd9046804700341cd80050d2e03bc01880b310aa02f40dd94eb0f0602043ea85a10b8100760b68105000a180493d801d006203142b081351d1640743d285710aea022421e401d82da0414002860103da50ec2b092710089003ea05816d095613841cd800500320294357800f01fa03242b08022801f502c00c8eab09564484a05801d008605b4050801711ee044c78180a7024a) (ReplayFast.packedGroup 5 0x7ac1d5801504861d749738052804b002401485a3016a34aa011c6af06f1007618580028013002400e803f000a2d32004c03f003a05b45a8867f0032003400e816d16a200ac0168009012e02243e3937702ca2c345418023004900b62878046803b0034014816d003a2d0c05a8009151200dc0318096803b003401480050012025c031801d14fe2cfc0188e02803b00a401a809700c600140378009016a067401b8a850b4619fc00c802d0b82286c00e80bf14ed007600280090052025c03180b5006e0074542402d80121f4c3ed8f550f661b4c016830f0626041c53b40379c0e00c66df804e803b19fc00c8097001206ec9bb40098052002401f805e8013003403580b500ae180404285c90fb61ecc3cc85bd03e2025c031819d001200b4245816f003a344a010c293002e3ef401c401f801a486200dc449281a04c409f4019806a01bc2ea86050c5a007c00c91a9003603942fc401f8052008430285d5003e01bc316862b01c6226436780811dc1009613d82f4803f01bc72d862a80230354008401b8586004200cc2bd0021005601b80968027371ca9f8ce2801f02fc84b81ed02060e02005c065001d001e00380291bee007c0148df71fea002c00d8f2c801700440228013000e37dc2738015001626440e440158572035a009c075000f01bc008808b00e637dc014808f002237dc014806f01223fd4275800709ce0f9405c80d5016e47ac2798db101160114009866105ae01dc1858193003205a404340138022001c00683e501720354045809d230a002e0188ec8800f36c47fa802500260e4c1c38391008a043400a8007001602dc0cb801881233fd400d8f2d011f136401f9218803f49bc19e801e808f01bc023400180024aa2046c001027500160b08004811700044244089800237a2042c0010bc9020e00090408103000485e40218042001203fc001210101e69dd800480ef000466d4075a0fa0012039cfb5000901c6345800480df1bd4002406b800201aa036c00117e901a60008bf280c3000451a405f80022c6a02ec001146d016e0008c0a80b300045b64057800229e202ac001156d014e00089e280a3000455c404d8002303a025c001175101260008baa808f204c002404580020b6a021c50f00831a9c00240398526382c0a091bb02a900d600082db002100c6773821b0432352c8108f008013067405a8008803b54fc84c8eda802b0f94006926e802348240024003a2de0012000c00506b60014000803102ea07c47e282d9001a1bdc2cf8113012618ac87480031d4e535c0ab835d04fa49bc0b481ad0bee077c3308e0a800700140188fc50dee000431590e9006a)))) (q (q (ReplayFast.packedGroup 4 0x1b4c13d881d103e27b43ac87e102060a8c153864b2499000601f806f0006002403f8015003601640308103054e1d7c3d9807103e200640218d4102de021c0088025001a184c6a08041005a42640038001010612dc00580690ac62252016c627035d009689c803b1cd50046006806f0baa00446e793ef16ed00462ea861302ca004200dc01500321abc0018009050a080ca44801b063600fc02a804b26760c2c3b0807902ba023200dc019050a080ca4481630eca1d6499d803f00a900560068019001201ac00a8285062a00ca00ac00d0036000c00a8023007e2f22011c06f017d006e006806b003219fc00180090046090a00ac00300120054012801b001a00fc3824025801a000c011c03f20a5006e006806b003219fc3578243007e2b645c48bc904f60c2c1498465004601ea00ac00d007e3102001c00d001216f4001801b03d60052011c55d0201006e037800d000601ac0118019001219fc0f582430d5e02fc006806b1546006c1d5402380de000c0048023017e05b40068adf07962f32011c00d0012000c0f585bd002b1c14006802b0329000e004802502da040c00189f300de07ac3008e0326621f741d58761017e0a840178a54800701bc0048025020616f400a830b017e2f8494987d70046155c0014015803219fc00480250206) (ReplayFast.packedGroup 3 0x3403780010012000c0f5800700d602fc024902b0eba1f6401480b51c0e0142003c029001a000c03580b500560014006806b0002002403685ff00fa0172001c001000a016a000c00d00060024000816d007e2bac5368153009a101c081827b054e1d643c193a0800300fc01a80010012000c00a800706260c3c0088103001500460378009000619bc03389ed075609ec1858293017e005c1808625149d002e0008009000600540038313061e01c4021800b0f060044153875f0f6635040838027154d00460008009000600540038313061e079c0109436801700243ac87ad054e35040f38107286d001e00c867f08ca)) (q (ReplayFast.packedGroup 2 0xa1c81692c90eba1d7c35d87d90f66132432481eb0b8d00560008009212e2aa2009c009020600342ad803c801b00240008a690206018c63e800303e22b9c0f3827b054e004c3b5875f1fea007c5ea87b31a1a008c0db800c801f01bc007400d801a3142008c00d14b5002e0068ada800f00346314003800a) (q (ReplayFast.packedGroup 1 0x34003800900c61124005400d82da000400680b5002629c464b86af13de0004004860101ba003c5284013801a02d4004819d0206004c0b7801d002a) (ReplayFast.packedGroup 0 0xa401f80050002003400880030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31686 : (runProg 6 (evenMask 217) (s31686,get4 s31686 0) p31686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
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
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h52 h64 h76 h78 h84 h86 h90 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31686 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z922 20),(R (R Z4791 u76 76) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨(R u62 Z2790 62),(R Z7192 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4206 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5200 u86 86) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u71 Z2018 71),Z5868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z7461,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,Z4348,Z450,Z450⟩,⟨(R Z1495 u125 125),(R Z5326 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2234 107),(R Z6783 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R (R Z7725 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z701 78),Z4523,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),(R (R Z6969 u52 52) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4815 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z5662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2865 117),Z7264,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4247 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5224 u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u120 Z2075 120),Z6246,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7503,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4399,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1574,(R Z5352 u90 90),Z1574,Z1574⟩,⟨(R u48 Z2261 48),(R (R Z6837 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3390,(R (R Z7780 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4571,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,(R Z4841 u76 76),Z1083,Z1083⟩,⟨Z1948,Z5711,Z1948,Z1948⟩,⟨(R u57 Z2941 57),Z7332,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4270 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R Z5248 u86 86),Z1374,Z1374⟩,⟨Z2149,(R (R Z6526 u52 52) u116 116),Z2149,Z2149⟩,⟨(R u126 Z3202 126),Z7549,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4440,Z599,Z599⟩,⟨Z1598,(R Z5380 u90 90),Z1598,Z1598⟩,⟨Z2323,Z6865,Z2323,Z2323⟩,⟨Z3503,(R (R Z7844 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z787 78),Z4648,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1756,Z5536,Z1756,Z1756⟩,⟨(R Z2581 u52 52),Z7079,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4026 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1148 7),(R Z4877 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5767,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4311 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5286 u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2187,(R (R Z6729 u52 52) u116 116),Z2187,Z2187⟩,⟨Z3256,(R (R Z7603 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z681 78),Z4489,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1639,Z5425,Z1639,Z1639⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6922 u28 28),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3570⟩,⟨⟨Z859,(R (R Z4770 u76 76) u86 86),Z859,Z859⟩,⟨(R u107 Z1805 107),Z5587,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2655,(R Z7128 u28 28),Z2655,Z2655⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4798 u76 76) u90 90),Z943,Z943⟩,⟨Z1859,Z5631,Z1859,Z1859⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7213 u52 52) u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z266,(R Z4212 u86 86),Z266,Z266⟩,⟨(R u57 Z1244 57),(R (R Z5207 u86 86) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7481 u52 52) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4366,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 Z1530 126),(R Z5330 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2239 107),(R Z6796 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3337,(R Z7737 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4534,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u112 112),Z6976,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3935,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4821 u76 76),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5670,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2924 120),(R (R Z7276 u52 52) u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4254 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5230 u86 86),Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z6294,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3119 u116 116),Z7515,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z550,Z4414,Z550,Z550⟩,⟨Z1581,(R Z5358 u90 90),Z1581,Z1581⟩,⟨(R u107 Z2276 107),(R Z6843 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3425,(R (R Z7801 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4586,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5515,Z1740,Z1740⟩,⟨(R u57 Z2521 57),(R (R Z7036 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z4848 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R u57 Z2945 57),Z7338,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4282 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5256 u86 86),Z1381,Z1381⟩,⟨Z2160,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2160,Z2160⟩,⟨(R u126 Z3209 126),(R (R Z7559 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4463,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1603,(R Z5395 u90 90),Z1603,Z1603⟩,⟨Z2334,(R (R Z6872 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3515,(R (R Z7852 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5545,Z1760,Z1760⟩,⟨(R Z2586 u52 52),Z7086,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4043 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z4889 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5781,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R Z5301 u86 86),Z1459,Z1459⟩,⟨(R u107 Z2219 107),(R Z6738 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3260 u125 125),(R (R Z7628 u52 52) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z685 78),Z4494,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1644,Z5433,Z1644,Z1644⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6929,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3579⟩,⟨⟨(R u20 Z877 20),(R (R Z4774 u76 76) u86 86),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R Z2663 u116 116),Z7138,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4802 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u116 116),Z5645,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7248 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4221 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u57 Z1254 57),(R Z5211 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2048 48),Z6058,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3057 121),Z7492,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z496,Z4376,Z496,Z496⟩,⟨Z1554,(R Z5339 u90 90),Z1554,Z1554⟩,⟨(R u48 Z2253 48),Z6802,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4548,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5482,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),Z6981,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3982 u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),(R Z4828 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1927,Z5685,Z1927,Z1927⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7295,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4259 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5236 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6362 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,Z4419,Z557,Z557⟩,⟨Z1588,(R Z5365 u90 90),Z1588,Z1588⟩,⟨Z2308,Z6849,Z2308,Z2308⟩,⟨Z3434,(R (R Z7815 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z751 71),Z4630,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5521,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7049,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4007 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4854 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1961,Z5738,Z1961,Z1961⟩,⟨(R u121 Z2949 121),(R Z7353 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4291 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z5262 u86 86),Z1390,Z1390⟩,⟨Z2166,(R (R Z6646 u52 52) u116 116),Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z7565,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4471,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1614,(R Z5407 u90 90),Z1614,Z1614⟩,⟨(R Z2344 u125 125),(R (R Z6883 u52 52) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3528⟩,⟨⟨(R u65 Z843 65),Z4703,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨(R Z2611 u118 118),Z7096,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4191 u86 86) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z4897 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7421 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5312 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2223 107),(R (R Z6746 u52 52) u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7647 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4506,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1651,Z5441,Z1651,Z1651⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4782 u76 76) u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1825,Z5600,Z1825,Z1825⟩,⟨(R u117 Z2758 117),Z7155,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R Z4811 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1873,Z5655,Z1873,Z1873⟩,⟨(R u120 Z2859 120),(R Z7253 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4230 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R Z5220 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2062 120),(R (R Z6162 u52 52) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3071,Z7498,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u43 43),Z4384,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1564,(R Z5344 u90 90),Z1564,Z1564⟩,⟨Z2257,Z6811,Z2257,Z2257⟩,⟨Z3384,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5498,Z1706,Z1706⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6997 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R Z4836 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨(R u57 Z2937 57),Z7312,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4264 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z5242 u86 86),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6450,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3188 62),Z7536,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z567 u28 28),Z4427,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1592,(R Z5372 u90 90),Z1592,Z1592⟩,⟨Z2319,Z6858,Z2319,Z2319⟩,⟨Z3446,(R (R Z7828 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u48 Z776 48),Z4644,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7062,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4017 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4862 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1971 u118 118),Z5746,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z7375 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4306 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1427,(R Z5271 u86 86),Z1427,Z1427⟩,⟨Z2177,Z6723,Z2177,Z2177⟩,⟨Z3244,(R (R Z7586 u52 52) u116 116),Z3244,Z3244⟩⟩,⟨⟨Z644,Z4476,Z644,Z644⟩,⟨Z1633,Z5419,Z1633,Z1633⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6917,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3564⟩,⟨⟨(R u65 Z851 65),Z4708,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5576,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,Z7104,Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4199 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5195 u86 86) u90 90),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5837,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z7449 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4339,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R Z5319 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2228 107),(R (R Z6762 u52 52) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7688 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4512,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1656,Z5448,Z1656,Z1656⟩,⟨(R u48 Z2411 48),Z6950,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3610⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4786 u76 76) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1836,Z5609,Z1836,Z1836⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7168 u52 52) u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z926 20),(R (R Z4793 u76 76) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1851,Z5626,Z1851,Z1851⟩,⟨(R u62 Z2792 62),Z7195,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4207 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z5202 u86 86) u90 90),Z1235,Z1235⟩,⟨(R u71 Z2019 71),Z5891,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z7466 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4350,Z456,Z456⟩,⟨(R Z1496 u125 125),(R Z5327 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2236 107),Z6786,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3326,(R (R Z7728 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z702 78),Z4524,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1674 1),Z5458,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2443,Z6971,Z2443,Z2443⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4816 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u117 Z1903 117),Z5664,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2912 120),Z7265,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4248 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5225 u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2078 u112 112),Z6250,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3107,Z7506,Z3107,Z3107⟩⟩,⟨⟨(R Z540 u76 76),Z4400,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1578,(R Z5353 u90 90),Z1578,Z1578⟩,⟨Z2262,(R Z6839 u28 28),Z2262,Z2262⟩,⟨Z3415,(R (R Z7789 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),Z4582,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z4843 u76 76),Z1088,Z1088⟩,⟨Z1949,Z5712,Z1949,Z1949⟩,⟨(R u57 Z2942 57),(R Z7333 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4271 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5250 u86 86),Z1375,Z1375⟩,⟨Z2151,(R Z6550 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3203 126),(R (R Z7550 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4447,Z615,Z615⟩,⟨Z1600,(R Z5381 u90 90),Z1600,Z1600⟩,⟨Z2325,Z6866,Z2325,Z2325⟩,⟨Z3505,(R (R Z7846 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z798 78),Z4674,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1757,Z5540,Z1757,Z1757⟩,⟨(R Z2582 u52 52),(R (R Z7080 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4030 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z4878 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z5774,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7402,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4314,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5290 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2188,Z6734,Z2188,Z2188⟩,⟨Z3257,(R (R Z7610 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z682 78),Z4490,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1640,Z5426,Z1640,Z1640⟩,⟨(R u62 Z2365 62),Z6925,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3572⟩,⟨⟨Z864,(R (R Z4771 u76 76) u86 86),Z864,Z864⟩,⟨(R u107 Z1808 107),Z5588,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,(R Z7131 u28 28),Z2659,Z2659⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z4799 u76 76),Z958,Z958⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨(R (R Z2849 u53 53) u56 56),Z7218,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4214 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5208 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R (R Z7484 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4367,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5332 u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2240 107),Z6797,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4535,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2455 48),Z6978,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z4824 u76 76),Z1025,Z1025⟩,⟨Z1919,Z5671,Z1919,Z1919⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7285 u52 52) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4255 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R Z5233 u86 86),Z1355,Z1355⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6306,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3120,(R (R Z7520 u52 52) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z551,Z4415,Z551,Z551⟩,⟨Z1582,(R Z5361 u90 90),Z1582,Z1582⟩,⟨Z2282,(R Z6844 u28 28),Z2282,Z2282⟩,⟨Z3427,(R (R Z7806 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4587,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5516,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z7039,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩⟩,⟨⟨⟨Z87,(R Z4003 u76 76),Z87,Z87⟩,⟨(R Z1100 u30 30),(R Z4849 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,Z5727,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7339,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4283 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5257 u86 86),Z1384,Z1384⟩,⟨Z2161,(R (R Z6594 u52 52) u116 116),Z2161,Z2161⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7560,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z624 u14 14),Z4466,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1604,(R Z5396 u90 90),Z1604,Z1604⟩,⟨Z2336,(R (R Z6876 u52 52) u116 116),Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u1 Z825 1),Z4688,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨Z2596,Z7089,Z2596,Z2596⟩,Z3760⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4044 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R Z4892 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7409 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4322,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,(R Z5302 u86 86),Z1461,Z1461⟩,⟨(R u107 Z2220 107),Z6739,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3261 u125 125),(R (R Z7630 u52 52) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z686 78),Z4495,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1646,Z5435,Z1646,Z1646⟩,⟨(R u126 Z2391 126),Z6931,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩,⟨⟨(R u20 Z879 20),(R (R Z4776 u76 76) u86 86),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R Z2664 u116 116),Z7141,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4803 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u116 116),Z5646,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7249 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4223 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1274 121),(R Z5214 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2053 u56 56),Z6114,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7494,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z499,Z4379,Z499,Z499⟩,⟨Z1557,(R Z5340 u90 90),Z1557,Z1557⟩,⟨(R u48 Z2254 48),(R (R Z6804 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3373,(R Z7749 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4551,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5486,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2467 48),Z6986,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3983 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1062 117),(R Z4830 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z5686,Z1928,Z1928⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7308,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5237 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6394 u52 52) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z559,Z4420,Z559,Z559⟩,⟨Z1589,(R Z5367 u90 90),Z1589,Z1589⟩,⟨Z2310,(R (R Z6854 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3437,(R (R Z7817 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z754,Z4631,Z754,Z754⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7050,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4008 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4857 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨(R u121 Z2951 121),(R Z7356 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4292 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z5266 u86 86),Z1391,Z1391⟩,⟨Z2171,(R (R Z6694 u52 52) u116 116),Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R (R Z7566 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4472,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5565,Z1771,Z1771⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7097 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3775⟩⟩,⟨⟨⟨Z194,(R (R Z4192 u86 86) u90 90),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z4903 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5827,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7424 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4331,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R Z5315 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2224 107),(R Z6754 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3294 126),(R Z7649 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4508,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1652,Z5443,Z1652,Z1652⟩,⟨(R u48 Z2403 48),Z6946,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3595⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4783 u76 76) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1827,Z5602,Z1827,Z1827⟩,⟨(R u117 Z2761 117),(R (R Z7156 u52 52) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R Z4812 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1876,Z5657,Z1876,Z1876⟩,⟨(R u120 Z2860 120),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4231 u86 86),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),(R Z5221 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2068 120),Z6178,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7499 u52 52) u116 116),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4390,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,(R Z5346 u90 90),Z1566,Z1566⟩,⟨Z2258,(R (R Z6816 u52 52) u116 116),Z2258,Z2258⟩,⟨Z3385,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6998 u28 28),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3990 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z4837 u76 76),Z1077,Z1077⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z7314,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4266 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R Z5245 u86 86),Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6498,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z7538,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4431,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1594,(R Z5374 u90 90),Z1594,Z1594⟩,⟨Z2320,(R (R Z6861 u52 52) u116 116),Z2320,Z2320⟩,⟨Z3447,(R (R Z7830 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u48 Z777 48),Z4645,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1753,Z5530,Z1753,Z1753⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7068,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4863 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),Z5752,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z7381 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4307 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5272 u86 86),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2183,Z6724,Z2183,Z2183⟩,⟨Z3245,(R Z7588 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z651,Z4482,Z651,Z651⟩,⟨Z1635,Z5420,Z1635,Z1635⟩,⟨(R u62 Z2354 62),Z6918,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3566⟩,⟨⟨(R u65 Z853 65),Z4730,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z5579,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2635 u52 52),(R (R Z7105 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4200 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5196 u86 86) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2012 71),Z5855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z7450 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,(R Z5321 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2230 107),Z6772,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z696 78),Z4515,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1658,Z5449,Z1658,Z1658⟩,⟨(R Z2427 u43 43),Z6953,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3611⟩,⟨⟨Z917,(R (R Z4787 u76 76) u90 90),Z917,Z917⟩,⟨(R Z1844 u52 52),Z5611,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7170 u52 52) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,(R (R Z4794 u76 76) u90 90),Z928,Z928⟩,⟨Z1855,Z5627,Z1855,Z1855⟩,⟨Z2825,(R (R Z7200 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4208 u86 86),Z247,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5203 u86 86) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),Z5958,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z7470,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z460,Z4362,Z460,Z460⟩,⟨(R Z1497 u125 125),(R Z5328 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2237 107),Z6790,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,(R Z7734 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z703 78),Z4531,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1675 1),Z5463,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2444 107),(R Z6972 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3895 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4818 u76 76),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u117 Z1905 117),Z5666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2913 120),(R (R Z7270 u52 52) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4251 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R Z5227 u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2083,(R Z6255 u28 28),Z2083,Z2083⟩,⟨Z3116,(R Z7512 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨Z1579,(R Z5355 u90 90),Z1579,Z1579⟩,⟨(R u107 Z2270 107),(R Z6840 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3422,(R (R Z7792 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4583,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R u57 Z2515 57),(R (R Z7025 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3998 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R Z4844 u76 76),Z1089,Z1089⟩,⟨Z1950,Z5715,Z1950,Z1950⟩,⟨(R u57 Z2943 57),Z7334,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4274 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z5252 u86 86),Z1376,Z1376⟩,⟨Z2157,(R Z6554 u28 28),Z2157,Z2157⟩,⟨(R u126 Z3205 126),Z7554,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨Z1601,(R Z5391 u90 90),Z1601,Z1601⟩,⟨Z2330,(R (R Z6867 u52 52) u116 116),Z2330,Z2330⟩,⟨Z3509,(R (R Z7849 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4675,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1758,Z5541,Z1758,Z1758⟩,⟨(R Z2584 u52 52),Z7082,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R Z4031 u76 76),Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z4881 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7404,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4315,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5291 u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2216 107),Z6735,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3258 u125 125),(R (R Z7616 u52 52) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z683 78),Z4491,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,Z5429,Z1642,Z1642⟩,⟨(R u126 Z2380 126),Z6926,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R u20 Z866 20),(R (R Z4772 u76 76) u86 86),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1814,Z5590,Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R Z7133 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z4800 u76 76),Z961,Z961⟩,⟨(R Z1865 u116 116),Z5641,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7225 u52 52) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4215 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5209 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2035 48),(R (R Z6022 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z3055 121),Z7489,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4371,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5334 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2241 107),Z6798,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R Z7741 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2458 48),Z6979,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R Z4825 u76 76),Z1028,Z1028⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7288 u52 52) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4256 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5234 u86 86),Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R Z6310 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3123 u116 116),(R Z7522 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z553,Z4416,Z553,Z553⟩,⟨Z1583,(R Z5362 u90 90),Z1583,Z1583⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3428,(R (R Z7810 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4626,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5519,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7043 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4004 u76 76),Z88,Z88⟩,⟨(R Z1101 u30 30),(R Z4851 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1955,Z5730,Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R (R Z7341 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4284 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5258 u86 86),Z1388,Z1388⟩,⟨Z2162,(R (R Z6621 u52 52) u116 116),Z2162,Z2162⟩,⟨Z3211,(R (R Z7562 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z628 78),Z4467,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1605,(R Z5403 u90 90),Z1605,Z1605⟩,⟨Z2339,(R (R Z6879 u52 52) u116 116),Z2339,Z2339⟩,Z3521⟩,⟨⟨(R u1 Z828 1),Z4691,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1762,Z5550,Z1762,Z1762⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7093 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4046 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z4893 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7410,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5305 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2221 107),Z6741,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3263 u125 125),(R (R Z7632 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u78 Z687 78),Z4496,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1649,Z5437,Z1649,Z1649⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6934,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3591⟩,⟨⟨Z882,(R (R Z4778 u76 76) u86 86),Z882,Z882⟩,⟨Z1822,Z5597,Z1822,Z1822⟩,⟨Z2665,(R (R Z7150 u52 52) u116 116),Z2665,Z2665⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z4805 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1870 u116 116),Z5652,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2856 120),(R Z7250 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4224 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u121 Z1276 121),(R Z5216 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,Z6126,Z2057,Z2057⟩,⟨(R u121 Z3059 121),Z7495,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4382,Z514,Z514⟩,⟨Z1560,(R Z5341 u90 90),Z1560,Z1560⟩,⟨(R u48 Z2255 48),(R Z6808 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3375,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4558,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5487,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2472 48),(R Z6992 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3984 u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1064 117),(R Z4832 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨(R u57 Z2933 57),Z7309,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4262 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5239 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6406,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z7533,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z561,Z4422,Z561,Z561⟩,⟨Z1590,(R Z5368 u90 90),Z1590,Z1590⟩,⟨Z2316,Z6856,Z2316,Z2316⟩,⟨Z3443,(R (R Z7825 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨Z1750,Z5524,Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4858 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5742,Z1965,Z1965⟩,⟨(R u121 Z2952 121),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4294 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z5267 u86 86),Z1392,Z1392⟩,⟨Z2173,(R (R Z6702 u52 52) u116 116),Z2173,Z2173⟩,⟨(R Z3234 u64 64),(R Z7578 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4474,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5411 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R (R Z6899 u52 52) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨(R u65 Z847 65),Z4706,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,Z7098,Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4195 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5193 u86 86) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5316 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2225 107),Z6757,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4510,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1654,Z5444,Z1654,Z1654⟩,⟨(R u48 Z2404 48),Z6947,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3596⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4784 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R (R Z7161 u52 52) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R Z4813 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,Z5658,Z1893,Z1893⟩,⟨(R u117 Z2862 117),Z7258,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4232 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R Z5222 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2069,(R Z6194 u28 28),Z2069,Z2069⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7500,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4391,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1571,(R Z5350 u90 90),Z1571,Z1571⟩,⟨(R u48 Z2259 48),(R Z6829 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3386,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4568,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R (R u48 Z2479 48) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z4838 u76 76),Z1079,Z1079⟩,⟨Z1945,Z5707,Z1945,Z1945⟩,⟨(R u57 Z2939 57),Z7320,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4267 u90 90),Z334,Z334⟩,⟨Z1372,(R Z5246 u86 86),Z1372,Z1372⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7544 u52 52) u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4432,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1595,(R Z5376 u90 90),Z1595,Z1595⟩,⟨Z2321,Z6863,Z2321,Z2321⟩,⟨Z3471,(R (R Z7835 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u48 Z778 48),Z4646,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1754,Z5531,Z1754,Z1754⟩,⟨Z2560,(R Z7072 u28 28),Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4866 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z5762,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z7390 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4308 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5275 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2185,Z6725,Z2185,Z2185⟩,⟨Z3246,(R Z7593 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z679 78),Z4483,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,Z5421,Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z6919,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3568⟩,⟨⟨(R u65 Z854 65),Z4731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),Z5580,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2637 u52 52),Z7112,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4202 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),(R (R Z5197 u86 86) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2013 71),Z5856,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4346,Z436,Z436⟩,⟨Z1487,(R Z5322 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2232 107),Z6773,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,(R (R Z7710 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),Z4516,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),Z5452,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),(R (R Z6957 u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3612⟩,⟨⟨(R u20 Z918 20),(R (R Z4788 u76 76) u90 90),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1845,Z5612,Z1845,Z1845⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7172 u52 52) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4797 u76 76) u90 90),Z935,Z935⟩,⟨Z1857,Z5630,Z1857,Z1857⟩,⟨Z2842,Z7203,Z2842,Z2842⟩⟩,⟨⟨Z263,(R Z4211 u86 86),Z263,Z263⟩,⟨(R u57 Z1242 57),(R (R Z5206 u86 86) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z5970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R (R Z7472 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4363,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1498 u125 125),(R Z5329 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2238 107),(R (R Z6791 u52 52) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3333,(R Z7736 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z704 78),Z4532,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1689 65),Z5465,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2446 107),Z6973,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4820 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u117 Z1911 117),Z5667,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2914 120),Z7274,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4252 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5229 u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z6270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u116 116),Z7513,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨Z1580,(R Z5357 u90 90),Z1580,Z1580⟩,⟨(R u107 Z2271 107),(R Z6841 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3424,Z7799,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4584,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5513,Z1739,Z1739⟩,⟨(R u57 Z2516 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z4847 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,Z5716,Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z7337,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4275 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z5253 u86 86),Z1377,Z1377⟩,⟨Z2159,(R Z6558 u28 28),Z2159,Z2159⟩,⟨(R u126 Z3206 126),Z7556,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4462,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1602,(R Z5392 u90 90),Z1602,Z1602⟩,⟨Z2332,Z6869,Z2332,Z2332⟩,⟨Z3512,(R (R Z7851 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5543,Z1759,Z1759⟩,⟨Z2585,Z7084,Z2585,Z2585⟩,Z3758⟩⟩,⟨⟨⟨Z180,(R Z4042 u76 76),Z180,Z180⟩,⟨(R u71 Z1161 71),(R Z4882 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2965,Z7407,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),Z4316,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5298 u86 86),Z1447,Z1447⟩,⟨(R u107 Z2217 107),Z6737,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3259 u125 125),(R (R Z7625 u52 52) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z684 78),Z4492,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1643,Z5431,Z1643,Z1643⟩,⟨(R u126 Z2382 126),Z6927,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩,⟨⟨(R u20 Z875 20),(R (R Z4773 u76 76) u86 86),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z4801 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1867 u116 116),Z5642,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7238 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z286,(R Z4216 u86 86),Z286,Z286⟩,⟨(R u57 Z1253 57),(R Z5210 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2041 48),Z6038,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z493,Z4374,Z493,Z493⟩,⟨Z1553,(R Z5338 u90 90),Z1553,Z1553⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3353,(R Z7743 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4547,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5472,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2461 48),(R (R Z6980 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3971,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R Z4826 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7290 u52 52) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4258 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R Z5235 u86 86),Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R (R Z6342 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z555,Z4418,Z555,Z555⟩,⟨Z1586,(R Z5363 u90 90),Z1586,Z1586⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,⟨Z3433,(R (R Z7813 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z4627,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5520,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z7046,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z4853 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z7347,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4290 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5260 u86 86),Z1389,Z1389⟩,⟨Z2164,(R (R Z6622 u52 52) u116 116),Z2164,Z2164⟩,⟨Z3231,(R (R Z7564 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z629 78),Z4470,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,(R Z5406 u90 90),Z1606,Z1606⟩,⟨(R Z2342 u125 125),(R (R Z6881 u52 52) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3522⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5560,Z1763,Z1763⟩,⟨(R (R Z2608 u116 116) u118 118),Z7094,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4190 u86 86) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z4896 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4327,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z5306 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2222 107),Z6745,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3291 126),(R Z7646 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4505,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6936 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3593⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4779 u76 76) u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u117 Z2757 117),Z7154,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z4807 u76 76),Z969,Z969⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u120 Z2858 120),(R Z7252 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4229 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R Z5217 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2059 120),(R Z6130 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7496,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4383,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1563,(R Z5342 u90 90),Z1563,Z1563⟩,⟨Z2256,Z6809,Z2256,Z2256⟩,⟨Z3382,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6995 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R Z4833 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨(R u57 Z2936 57),(R Z7310 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R Z5241 u86 86),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6442 u52 52) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3182 62),Z7534,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z564,Z4423,Z564,Z564⟩,⟨Z1591,(R Z5371 u90 90),Z1591,Z1591⟩,⟨Z2318,Z6857,Z2318,Z2318⟩,⟨Z3445,Z7827,Z3445,Z3445⟩⟩,⟨⟨(R u48 Z768 48),Z4643,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4860 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z7364,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4295 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z5269 u86 86),Z1393,Z1393⟩,⟨Z2175,Z6719,Z2175,Z2175⟩,⟨(R Z3235 u64 64),Z7581,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z641,Z4475,Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5417 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2348,Z6905,Z2348,Z2348⟩,Z3563⟩,⟨⟨(R u65 Z849 65),Z4707,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5575,Z1788,Z1788⟩,⟨Z2629,Z7103,Z2629,Z2629⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4196 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5194 u86 86) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z7446 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4338,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1478,(R Z5317 u90 90),Z1478,Z1478⟩,⟨(R u107 Z2226 107),Z6761,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3303 126),(R (R Z7683 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4511,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1655,Z5446,Z1655,Z1655⟩,⟨(R u48 Z2409 48),(R Z6949 u28 28),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3608⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7165 u52 52) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z982 20),(R Z4814 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1894 u53 53),Z5661,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),(R (R Z7263 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4235 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1296,(R Z5223 u86 86),Z1296,Z1296⟩,⟨(R u120 Z2072 120),(R (R Z6226 u52 52) u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4392,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1572,(R Z5351 u90 90),Z1572,Z1572⟩,⟨(R u48 Z2260 48),Z6832,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,(R (R Z7774 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5508,Z1724,Z1724⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7000 u28 28),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1080,(R Z4839 u76 76),Z1080,Z1080⟩,⟨Z1946,Z5709,Z1946,Z1946⟩,⟨(R u57 Z2940 57),Z7326,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4268 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5247 u86 86),Z1373,Z1373⟩,⟨Z2140,Z6506,Z2140,Z2140⟩,⟨(R u126 Z3200 126),Z7546,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4439,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1597,(R Z5377 u90 90),Z1597,Z1597⟩,⟨Z2322,Z6864,Z2322,Z2322⟩,⟨Z3500,(R (R Z7838 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z779 u14 14),Z4647,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1755,Z5532,Z1755,Z1755⟩,⟨Z2567,Z7075,Z2567,Z2567⟩,Z3739⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4020 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1146 7),(R Z4867 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),Z5766,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4310 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5276 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2186,Z6726,Z2186,Z2186⟩,⟨Z3254,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u78 Z680 78),Z4484,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,Z5423,Z1638,Z1638⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6920,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3569⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),Z5586,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2652,(R (R Z7126 u52 52) u116 116),Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4203 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5198 u86 86) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2016 71),Z5862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),(R (R Z7459 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4347,Z440,Z440⟩,⟨Z1490,(R Z5325 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2233 107),(R (R Z6777 u52 52) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,(R (R Z7716 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z700 78),Z4522,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1666 1),Z5453,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2439 107),Z6958,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨(R u20 Z919 20),(R (R Z4789 u76 76) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1848,Z5615,Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z7176,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31686 ok31686)
