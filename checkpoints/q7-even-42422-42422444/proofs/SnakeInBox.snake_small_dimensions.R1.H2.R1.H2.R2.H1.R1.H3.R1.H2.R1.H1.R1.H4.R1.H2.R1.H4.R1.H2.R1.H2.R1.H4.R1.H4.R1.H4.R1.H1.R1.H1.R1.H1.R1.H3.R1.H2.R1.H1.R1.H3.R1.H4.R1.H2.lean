import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s42073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 8855473069064303984668) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 8486529217773582450784) (lf 13758931077) (lf 13758931077)) (node (lf 6778806307) (lf 6493929528659879837704) (lf 6778806307) (lf 6778806307))) (node (node (lf 79790579942186610048679940) (lf 116557292929064) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 1035922479141044268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1130488178797658132) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177937) (lf 6272568601973985820684) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456909) (lf 102261695397895) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 136353804124246) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 1130507971080994852) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 8191327227616722354196) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 15033171992) (lf 50031738724379) (lf 50031738724379)) (node (lf 532509) (lf 1035930175722438714) (lf 532509) (lf 532509)) (node (lf 53332287332377) (lf 134703731900490) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 55528088969251) (lf 15033172008) (lf 55528088969251) (lf 55528088969251)) (node (lf 14430101703) (lf 1103466580228128776) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 12214951990) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 126456051843126) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1103496267847827476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1026938371845161046) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 15435907174) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 138001058676774) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1008922871206674456) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 963875880487796800) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454570708) (lf 1130522266477199422) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195205) (lf 891813893100847152) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 126450951569448) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027366537) (lf 1103490769484300296) (lf 14027366537) (lf 14027366537)) (node (lf 1892581) (lf 7453277314084833198088) (lf 1892581) (lf 1892581))) (node (node (lf 385041) (lf 737291) (lf 385041) (lf 385041)) (node (lf 401455) (lf 116561118134336) (lf 401455) (lf 401455)) (node (lf 14027448519) (lf 1103489670912180246) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7010438369321756573716) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 131948912394251) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 7822284278442500816950) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 134702523826218) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 7969930271034297679894) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 1117015860944044056) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1008918473831350348) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338135) (lf 1130517869235929162) (lf 6510338135) (lf 6510338135)) (node (lf 3490125) (lf 972891881070067792) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 125353386082328) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 7527109346167288709164) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385855918090) (lf 1130494775330652172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 8191327221019652587528) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 16107044875) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 131955086458956) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161176) (lf 7231871355800711905300) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782145171) (lf 864785690750451736) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644571321) (lf 8855473083357955145782) (lf 16644571321) (lf 16644571321)) (node (lf 122609976533143) (lf 1130511270421233712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178789) (lf 828759099465662500) (lf 3178789) (lf 3178789))) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1080981565830021206) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 8190984947447971807240) (lf 193520556818520) (lf 193520556818520)) (lf 3391835)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 963864884028997672) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 9150666047623862812768) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7969669054559328321544) (lf 15369789603) (lf 15369789603))) (node (node (lf 9740061028098951421958) (lf 125353386082344) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288703019) (lf 9150593961442522431532) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 1130494775867523092) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506990543024) (lf 7453160222693544607756) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1450129) (lf 1080969471201902603) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 868442) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 1103492970386636836) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 6272631657866327261206) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 16107044888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 8855473085556978401338) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900403601495457816) (lf 134704671424600) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 16107044904) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382981) (lf 1103473177297993736) (lf 14027382981) (lf 14027382981)) (node (lf 7986798663) (lf 8191093033839028895752) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 12886007872) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 105565599039546) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1130525562193559572) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 123151745499147) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 16643981418) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 1103490771497566246) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 882806692101259286) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 1080980466318344216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299327662) (lf 1080969471202115648) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1558297154224209946) (lf 1130514570298343492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211591) (lf 8191264192615101841456) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777873) (lf 1130517864806744072) (lf 1777873) (lf 1777873)) (node (lf 16712081637) (lf 891813890416492552) (lf 16712081637) (lf 16712081637))) (node (node (lf 385055) (lf 15033524320) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1130514567211335702) (lf 14966972615) (lf 14966972615)) (node (lf 974903) (lf 6493947549655459119124) (lf 974903) (lf 974903))) (node (node (lf 116558702747780) (lf 10469212184) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 8412580088802280210486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1130511270018580522) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 6862963500321660567580) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 1130522267685158992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342673) (lf 8191246185913173721150) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 131950455947288) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 134702523580428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584178255) (lf 6124985642184786214924) (lf 7584178255) (lf 7584178255))) (node (node (lf 1695903) (lf 954863185621057590) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206733) (lf 1130517866014703642) (lf 15101206733) (lf 15101206733)) (node (lf 16712130745) (lf 7969741118750436147220) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870385950048390) (lf 1008900880973791256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 8265006138411358617658) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 1130514568956166192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 12953297041) (lf 131951865233436) (lf 12953297041) (lf 12953297041)) (node (lf 55530505150469) (lf 8855446079352376918102) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321437) (lf 6124985639985762959368) (lf 15101321437) (lf 15101321437)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3211631) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 94565113888808) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6493947543058389352456) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 131950455947304) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 102266795671606) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 134702523645972) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 1008918473160097803) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 126458870415456) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 1103500666968145956) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 8191093041535610290198) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 102260621656088) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148511) (lf 8486421113790339317824) (lf 34638576148511) (lf 34638576148511)) (node (lf 136903762043093) (lf 1103489673596534846) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522871) (lf 8191264187117543702566) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1035930175722176552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335815) (lf 1103478674856214536) (lf 14564335815) (lf 14564335815)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 14228185172) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 12482986042) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 663631) (lf 1103473178237517846) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 7674737324360576057356) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 9329000538) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 7896044233139708969014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 1103496269055787046) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 117654858416152) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 8855473088855513284672) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 1130525565414785092) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 972881985465417790) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 1105944) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 117659287601196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882010476680) (lf 1130525561388253192) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 136355549855972) (lf 7969849198544423469064) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187979) (lf 15436144742) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 1130522263792844822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836387863) (lf 1035913683047514136) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 1130517867088445482) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490073) (lf 6272640672762163413028) (lf 3490073) (lf 3490073))) (node (node (lf 1302679) (lf 8412490002516081475612) (lf 1302679) (lf 1302679)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 5460866824533992112136) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 8191327257303536304202) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 10470121500) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 1103490769752735756) (lf 113263322349706) (lf 113263322349706)) (node (lf 925743) (lf 7010429357724455305228) (lf 925743) (lf 925743))) (node (node (lf 1140957193) (lf 1026920779659116598) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 131955623329876) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 1130494776941264932) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 7969786154746709934100) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 1116987273641295896) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126004372998078618) (lf 9150449853951027707962) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 1130522265537675312) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 8191237164420267802660) (lf 3408169) (lf 3408169))) (node (node (lf 105563720745104) (lf 7896026204447548293148) (lf 105563720745104) (lf 105563720745104)) (node (lf 11953940565910645915652) (lf 9150666042126304673878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101305049) (lf 7010429355525432049672) (lf 15101305049) (lf 15101305049)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3441009) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 13690830888) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 1103463281693196296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 195719848296484) (lf 6272631650169745866760) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 11543863340) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 117659958689846) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1103489670777962516) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 126459138850916) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 1130496976098770982) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795))) (node (node (lf 837756402579759242) (lf 1080969471201902616) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691405495) (lf 954868681233039424) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272277) (lf 1130514569895690302) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 7453277332776530870314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1117010363385823272) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 1103486371437723656) (lf 14564253833) (lf 14564253833)) (node (lf 135805189808295) (lf 7969759126551875895304) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 14362402902) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 12483117114) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1130500273559961622) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 6051207677487115059220) (lf 2007253) (lf 2007253))) (node (node (lf 10182981044251920580612) (lf 1080987063388209163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 8486340043499488362550) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1103503965637296166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 8191210135125922136086) (lf 3260687) (lf 3260687))) (node (node (lf 14832345237) (lf 7114276888) (lf 14832345237) (lf 14832345237)) (node (lf 106115691389105) (lf 963882476483821644) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 1103500669249847366) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 972886383511928902) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1130488178260787212) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 7969885227341442498568) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 868363) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 123158993305676) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 1130496975293464602) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 7969732111551181389844) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 7113867288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136352328261814) (lf 100062672404534) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976631495) (lf 138001058758704) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 122609909481630) (lf 6493884492663606050824) (lf 122609909481630) (lf 122609909481630)) (lf 3178841))) (node (node (node (lf 1122313) (lf 327691) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 8855392013067104190508) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 1130517865075179532) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521123394619293742) (lf 7674512144379207122956) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 5435957257) (lf 1116992772206690358) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491159056) (lf 125358687682646) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16174948497) (lf 1130500274499485732) (lf 16174948497) (lf 16174948497)) (node (lf 1941725) (lf 7969849205141493235732) (lf 1941725) (lf 1941725))) (node (node (lf 1261056275853262856) (lf 13690830872) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 532539) (lf 7896161328929044070458) (lf 532539) (lf 532539)) (node (lf 66526963769431) (lf 138001461477438) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 7305703377987562766374) (lf 3162411) (lf 3162411))) (node (node (lf 123158188507280) (lf 8486340029205837201436) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840311491) (lf 1117015860944044122) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 5682272789415183171592) (lf 1859683) (lf 1859683)) (lf 3375461))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 11543085096) (lf 3422855203) (lf 3422855203)) (node (lf 15369674949) (lf 1026943867457142880) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 828744803935240200) (lf 7181492323) (lf 7181492323))) (node (node (lf 9739988966106397196292) (lf 116553870016523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 94565114265644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301387) (lf 1103472078591655956) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177905) (lf 6493929530858903093260) (lf 16175177905) (lf 16175177905))) (node (node (lf 14026940557) (lf 102263910383674) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 15033172058) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 15301640216) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 102261695660090) (lf 368669) (lf 368669)) (node (lf 66526426865689) (lf 138002266783818) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326251) (lf 891813892429758502) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15301640232) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 1130488177992351752) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 7453223270889304653832) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 12483354682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 12214681654) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1130517865612050452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 7969786150348663422988) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 1103486373450989606) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))) (node (node (lf 1946378261) (lf 1026937269984591896) (lf 1946378261) (lf 1946378261)) (node (lf 105015911309487) (lf 8855401031261475225664) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909840411) (lf 1130525565012131902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227973) (lf 972878686393663536) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1080990361923141672) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777861) (lf 1130512367248523272) (lf 1777861) (lf 1777861)) (node (lf 16712081639) (lf 7969786148149640167432) (lf 16712081639) (lf 16712081639))) (node (node (lf 647185) (lf 1138778) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 117660629778496) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1130511268676403222) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 136348502524010) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 7896071254737473241142) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 138001058709546) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 8191327228716233981974) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1117024657037197336) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 1130522267282505802) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 126452897726488) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508196) (lf 837764094731173932) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994217999302828) (lf 5534689831825006821388) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433735) (lf 16107266160) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 136353133035596) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 1130511268944838682) (lf 15101206735) (lf 15101206735)) (node (lf 25233924214) (lf 7305658332095684329492) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782210711) (lf 918828887084204056) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 9150620988537844842550) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 1103490772168654896) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 12953313437) (lf 125354795368476) (lf 12953313437) (lf 12953313437)) (node (lf 55530505150531) (lf 1117010363385856086) (lf 55530505150531) (lf 55530505150531)) (node (lf 193520556769360) (lf 5534689829625983565832) (lf 193520556769360) (lf 193520556769360)) (lf 3440987)))) (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 94564040146984) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 9150666049822886068324) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 8191029983444245594120) (lf 15504007363) (lf 15504007363))) (node (node (lf 79174032212100) (lf 126452897726504) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 8486529189186280128556) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1130496974890811412) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 1712273) (lf 954875280248963148) (lf 1712273) (lf 1712273)) (node (lf 1080969475564880044) (lf 16107044954) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107586579) (lf 1130514568150859812) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 6493992586751244533782) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 16643981336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 1080966172667363386) (lf 4362592315) (lf 4362592315)) (node (lf 12691900407449987498008) (lf 138003206307928) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253893) (lf 1130494775062216712) (lf 14564253893) (lf 14564253893)) (node (lf 6912794663) (lf 6494001586253917896712) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 12885426187) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 112162668904506) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1130488178931875862) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 126452897726554) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 136355548954736) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 1130512369261789222) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 891813891356016662) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 1117009263874179096) (lf 10537361557) (lf 10537361557)) (node (lf 864796144299327646) (lf 1026926275271098432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1558295504352788506) (lf 1103496271069052996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227975) (lf 8191291214212866113584) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 1105931) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335753) (lf 1103500665089097736) (lf 14564335753) (lf 14564335753)) (node (lf 1974501) (lf 936849886690279432) (lf 1974501) (lf 1974501))) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 385063) (lf 126456722931776) (lf 385063) (lf 385063)) (node (lf 999913480378728646) (lf 1103496267982045206) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7986798679) (lf 6125057704176870785044) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 954848888546885656) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8486367065097252634678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1103490771766001706) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 7527046286976412385308) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 8855401042256591503444) (lf 6644359235) (lf 6644359235)) (node (lf 123710025162959) (lf 1130525566220091472) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 8191327250706466537534) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 136348502523928) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 918828888023990316) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 138001058463756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584178223) (lf 6272559594774731063308) (lf 7584178223) (lf 7584178223))) (node (node (lf 1695919) (lf 963870384875814966) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 125358553464916) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948557) (lf 1130522264061280282) (lf 16174948557) (lf 16174948557)) (node (lf 16711884985) (lf 8191102047635353419796) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870386419851398) (lf 1026915279751708696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276699) (lf 8412580091001303466042) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 1103496269726875696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260711) (lf 8191147092427720228900) (lf 3260711) (lf 3260711))) (node (node (lf 15100780689) (lf 136349911810076) (lf 15100780689) (lf 15100780689)) (node (lf 55531042021381) (lf 9150593984532266614870) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 6272559592575707807752) (lf 123710025179345) (lf 123710025179345)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 12214255656) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1117024657037197418) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848542276) (lf 7305604282303086018568) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 136348502523944) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 138001058529300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 7231862344203410636812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 1026932871938015243) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 15033253984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134467) (lf 1103503965503078436) (lf 14430134467) (lf 14430134467)) (node (lf 3326211) (lf 6494001593950499291158) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776339) (lf 1035930175722176536) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 918839884214009920) (lf 4228341815) (lf 4228341815)) (node (lf 15101272279) (lf 1130511271360757822) (lf 15101272279) (lf 15101272279)) (node (lf 3211583) (lf 7969930279830390702118) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 102261695397928) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712327) (lf 1130500272620437512) (lf 1712327) (lf 1712327)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 14227767307) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 123157785346106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1130494776001740822) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 8191246158425383026700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46730922074117) (lf 131948912263179) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578646) (lf 837769592289312822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 1130517866820010022) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 1080981565829988376) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1080969471202246720) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130514570432561222) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 909834889216999492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 1138712) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 11543461932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187975) (lf 15435874315) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192721) (lf 1130525562327777302) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 7305649324896429572116) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 94560953106456) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1130522265135022122) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 100066027552796) (lf 1564831) (lf 1564831)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340830) (lf 6051162634893771505672) (lf 123160269340830) (lf 123160269340830)) (lf 3490133))) (node (node (node (lf 1237127) (lf 918820094950866972) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 876647) (lf 7231790286609372577804) (lf 876647) (lf 876647))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 136353669906516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579089) (lf 1103475378200330276) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056413) (lf 936849887495585812) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346057) (lf 12214255640) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998013082) (lf 918836584605384762) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287348821) (lf 1103503966308384816) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424553) (lf 8191327236412815376420) (lf 3424553) (lf 3424553))) (node (node (lf 123155906789520) (lf 8264961085922410414108) (lf 123155906789520) (lf 123155906789520)) (node (lf 14295802051) (lf 1026943867054456922) (lf 14295802051) (lf 14295802051)) (node (lf 15101305041) (lf 7674512142180183867400) (lf 15101305041) (lf 15101305041)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 1130484879457419272) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676963) (lf 6493992579054663139336) (lf 15906676963) (lf 15906676963))) (node (node (lf 1400971) (lf 837764092583575559) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 12214550582) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1103490770289606676) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 8191102043237306908684) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 15301689444) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 1103478676869480486) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 6494019608349008805910) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 1080976068271767576) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405487) (lf 8855392024062220468288) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930389) (lf 1103496270666399806) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440961) (lf 7674638261661448142890) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 126450683035688) (lf 56627600613411) (lf 56627600613411)) (node (lf 1630345) (lf 1130507969201946632) (lf 1630345) (lf 1630345)) (node (lf 1108012517094375590) (lf 828759097586614280) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046280383705464964) (lf 14362001419) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (node (lf 647239) (lf 134702523662358) (lf 647239) (lf 647239)) (node (lf 2023543) (lf 6124994653782087483412) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 1035953267681312868) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 837769593363054646) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 1130525563401519142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 7453367393773962166294) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 1026943867054456856) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 8412679180088710447180) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1103503967784779846) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 999907981276201030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 117656804573208) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 11543593004) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979607107) (lf 1103472078054785036) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177901) (lf 8191246156226359771144) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 1138794) (lf 1302667) (lf 1302667)) (node (lf 855780697969082534) (lf 125358016593996) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 12396716473473078771728) (lf 1130500273828397082) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577650871) (lf 8191093040436098662420) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 131948911853592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 8412724203990356328502) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976631447) (lf 1103486374122078256) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293467) (lf 7969741127546529169444) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1026938369496268886) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (lf 3227993))) (node (node (node (lf 22541129293829) (lf 1138728) (lf 22541129293829) (lf 22541129293829)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1130525561656688652) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7969660049559096819724) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 102263641817146) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 134702523777060) (lf 132506252353681) (lf 132506252353681)) (node (lf 137455329968348) (lf 7453367392674450538516) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1269787) (lf 14227767320) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 954865381624414266) (lf 483373) (lf 483373)) (node (lf 53332287348761) (lf 134703329247300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195179) (lf 7674638259462424887334) (lf 3195179) (lf 3195179))) (node (node (lf 123158188490896) (lf 8265006121918684200988) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377182403) (lf 126450951569498) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 6051207670890045292552) (lf 6913040483) (lf 6913040483)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 918828887084204072) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1080987063388291168) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 7010438362724686807048) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740061023700435124228) (lf 117656804573224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1080958476085837868) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1130493676355878932) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057660081) (lf 828744804203675660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187977) (lf 1080966172666970119) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 15301640282) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 1103490771363348516) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 15435874328) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1080966172667232314) (lf 1564735) (lf 1564735)) (node (lf 66526963769369) (lf 134704134553680) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 15435874344) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503909063) (lf 1103472077786349576) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 131953610063926) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1103500665894404116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 8191147079233580695564) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1035945568885194763) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 1130507971215212582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217))) (node (node (lf 1946378253) (lf 1035944469373550616) (lf 1946378253) (lf 1946378253)) (node (lf 105015911309471) (lf 1035933474257322048) (lf 105015911309471) (lf 105015911309471)) (node (lf 1558297154224275530) (lf 1103490773510832196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342661) (lf 8191237171017337569328) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 131948912394280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564237449) (lf 1130514566271811592) (lf 14564237449) (lf 14564237449)) (node (lf 1974503) (lf 855785093397463048) (lf 1974503) (lf 1974503))) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 12885639232) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1103490770423824406) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 6051225691885624573972) (lf 974951) (lf 974951))) (node (node (lf 116558232961156) (lf 136348770959466) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 864791190053584950) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1130507971483648042) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 6125057707475405668378) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1080976068272013388) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 1130525565817438282) (lf 6376087639) (lf 6376087639)) (node (lf 3211601) (lf 999917876880851032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7231862348606289805445) (lf 9060565016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1333088032240467976) (lf 837764095804915756) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 113813212455107) (lf 1103478675124649996) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584178279) (lf 5682263784414951669772) (lf 7584178279) (lf 7584178279))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 117661971955796) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174948559) (lf 1130512368456482842) (lf 16174948559) (lf 16174948559)) (node (lf 206716307161176) (lf 7453232284685629177876) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003734659206) (lf 954857684640038936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341787) (lf 7896071256936496496698) (lf 4228341787) (lf 4228341787)) (node (lf 9076798002144061571270) (lf 1130512369932877872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162407) (lf 7305703376888051138596) (lf 3162407) (lf 3162407))) (node (node (lf 15100797085) (lf 126454307012636) (lf 15100797085) (lf 15100797085)) (node (lf 55531042021443) (lf 8412724221582542372950) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 5682263782215928414216) (lf 123710025212121) (lf 123710025212121)) (lf 3473755)))) (node (node (node (node (lf 286727) (lf 3539307) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1026915279751708712) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1080990361923174502) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 6051225685288554807304) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 126450682626059) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 8855473077860397006892) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 1103478675661520916) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 8191029985643268849676) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 963882479503720524) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328720) (lf 16643981402) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430150867) (lf 1103496268921569316) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 828752501456273430) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 954865381221548056) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 1116994970223198266) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509781) (lf 134705074077790) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309873) (lf 8191237165519779430438) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 837769590141796392) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630405) (lf 1103475376321282056) (lf 1630405) (lf 1630405)) (node (lf 15504007367) (lf 828753600028393480) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 13690830859) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 116560715481146) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1103472078725873686) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 972878683977744396) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 126453166162010) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7084387493895012302902) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 1103492970520854566) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260685) (lf 909828289865531414) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 117653784674328) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299262110) (lf 8855464081656258527296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12765570287405265141786) (lf 1103500669115629636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 100064618266635) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712265) (lf 1130522262853320712) (lf 1712265) (lf 1712265)) (node (lf 2040037) (lf 972878683709308936) (lf 2040037) (lf 2040037))) (node (node (lf 647215) (lf 15301640203) (lf 647215) (lf 647215)) (node (lf 516143) (lf 12885770304) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 6272631656766815633428) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830433718291) (lf 963856087935844376) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 864791191127326774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1130512369530224682) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 972878684917268506) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 1103503968992739416) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 8191291226307494019142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263389532298) (lf 1130507969470382092) (lf 113263389532298) (lf 113263389532298)) (node (lf 925799) (lf 6493920523659648335884) (lf 925799) (lf 925799))) (node (node (lf 7600842271574581133446) (lf 100064618561590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416572945) (lf 126458065109076) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 1130525562596212762) (lf 14027432081) (lf 14027432081)) (node (lf 1121531563521802424) (lf 6494019607249497178132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7896026205551422750854) (lf 1035922479140667416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 8486367067296275890234) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061472918) (lf 1130517867491098672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309863) (lf 972878685588357156) (lf 3309863) (lf 3309863))) (node (node (lf 15101075613) (lf 7084369465202851627036) (lf 15101075613) (lf 15101075613)) (node (lf 11953868503918561476612) (lf 1026938369899003990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321433) (lf 6493920521460625080328) (lf 15101321433) (lf 15101321433)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 12482723880) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1103458883646619656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848542244) (lf 7969687068957837836296) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 11543830572) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 112162400469046) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 1103486372243030036) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 112157300195339) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130525563267301412) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 102261695397912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 8855355995265201438784) (lf 4228341791) (lf 4228341791)) (node (lf 136904298930391) (lf 1103490773108179006) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277119) (lf 8191291208715307974694) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1080966172666970152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382921) (lf 134702523547656) (lf 14027382921) (lf 14027382921)) (node (lf 15503777959) (lf 8191102041038283653128) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 14228217940) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 125356808634426) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1130496975025029142) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7969903243938975268876) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 131950724382810) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 8264979114614571089974) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1103500667102363686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 7305766419586253045782) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 1117010363385823256) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592305) (lf 1116998268758081600) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 1103496271203270726) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 936856486981271620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 100064618266648) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1130484879725854732) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302673) (lf 868359) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 117661435084876) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 1130493676758532122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130743) (lf 7453223277486374420500) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 327704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 9150548930943806783542) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441649815) (lf 1130525563669954602) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195163) (lf 7010510435711887654948) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 102265050841116) (lf 1826975) (lf 1826975)) (node (lf 13624729795) (lf 1026937270387376212) (lf 13624729795) (lf 13624729795)) (node (lf 123160269275294) (lf 6124949611188743929864) (lf 123160269275294) (lf 123160269275294)) (lf 3359063))) (node (node (node (lf 1368199) (lf 963856091224653852) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 8486457131592242069548) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1130514566540247052) (lf 44535388921925) (lf 44535388921925)) (node (lf 876623) (lf 7305577262904345001996) (lf 876623) (lf 876623))) (node (node (lf 5435957261) (lf 1080963975187660854) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 14362034262) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16175079633) (lf 1130496975964553252) (lf 16175079633) (lf 16175079633)) (node (lf 2007277) (lf 972878684514615316) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 12482723864) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126002723126591642) (lf 8486421110491804434490) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526426882133) (lf 1130525564072607792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 828755801064947750) (lf 3457321) (lf 3457321))) (node (node (lf 123158188507292) (lf 8412535038512355262492) (lf 123158188507292) (lf 123158188507292)) (node (lf 15369543875) (lf 1035951066443415642) (lf 15369543875) (lf 15369543875)) (node (lf 15101272273) (lf 7969660047360073564168) (lf 15101272273) (lf 15101272273)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 14362001448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1103464381204840456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789605) (lf 828752500516749320) (lf 15369789605) (lf 15369789605))) (node (node (lf 1663115) (lf 94567328989228) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1130512368053829652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 116555346771979) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 131956697071716) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1130500274633703462) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 7969759134248457289750) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 963886874261880856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 8265105220901695832128) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885013) (lf 1130517868430622782) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 7114276904) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335813) (lf 1103489669972656136) (lf 14564335813) (lf 14564335813)) (node (lf 16175128805) (lf 7010555456314998652936) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046286980976582794) (lf 14362435670) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 778319) (lf 138001058545686) (lf 778319) (lf 778319)) (node (lf 991351) (lf 6493929535256949604372) (lf 991351) (lf 991351))) (node (node (lf 117108525670533) (lf 1080989262411497483) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 8855274924974350483510) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1103478677137915946) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 123152416636952) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 963882477557563468) (lf 12953575601) (lf 12953575601)) (node (lf 53332690034775) (lf 1130525565549002822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 9060433944) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 131952938975276) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1130493675819008012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 7674755336560062316552) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 16107044871) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 134702523695130) (lf 14027448525) (lf 14027448525)) (node (lf 1117028512710705334) (lf 6494001592850987663380) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 8486511180285328752694) (lf 16644513974) (lf 16644513974)) (node (lf 118211661586583) (lf 1130507971886301232) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326235) (lf 7010528450110397169700) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1035945568885227606) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 7453115184498247565320) (lf 53332690018385) (lf 53332690018385)) (lf 3277145))) (node (node (node (lf 22541666164741) (lf 100064618266664) (lf 22541666164741) (lf 22541666164741)) (node (lf 783720904639398026) (lf 8265105209906579554348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104460) (lf 1103464382010146836) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7583965233) (lf 8191020978444014092300) (lf 7583965233) (lf 7583965233))) (node (node (lf 9731940489) (lf 102263910252602) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 14362165334) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 138001058660388) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 778303) (lf 7674728321559367811092) (lf 778303) (lf 778303))) (node (node (lf 32437673631771) (lf 14362001432) (lf 32437673631771) (lf 32437673631771)) (node (lf 483357) (lf 963872580879171642) (lf 483357) (lf 483357)) (node (lf 66526426882073) (lf 134703463465030) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 1080990361923141722) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 6124994647185017716744) (lf 7181475939) (lf 7181475939)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 954857684640038952) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1117015860944126048) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635))) (node (node (lf 9740061028098481635332) (lf 123154362794024) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131685) (lf 8855446056262632734764) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1103473178103300116) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 7231799293808627335180) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456905) (lf 1080966172666970123) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 15435874394) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 1130512369127571492) (lf 5704933395) (lf 5704933395)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 868376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1035930175990972474) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691792317210438565912) (lf 138002669437008) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 868392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1130493675550572552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913024071) (lf 7969732104954111623176) (lf 6913024071) (lf 6913024071))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1103503964429336596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 882806691430170636) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 16107044970) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1103489671985922086) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 855785094336987158) (lf 3178765) (lf 3178765))) (node (node (lf 1946329101) (lf 116555346771992) (lf 1946329101) (lf 1946329101)) (node (lf 7084410014100092207262) (lf 105560230543424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1558297154224275482) (lf 1130512371275055172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162439) (lf 8191246178216592326704) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613961) (lf 1103496267042521096) (lf 1613961) (lf 1613961)) (node (lf 2040039) (lf 882806691161735176) (lf 2040039) (lf 2040039))) (node (node (lf 647179) (lf 15033171979) (lf 647179) (lf 647179)) (node (lf 385067) (lf 123158187999296) (lf 385067) (lf 385067)) (node (lf 14966972619) (lf 1130512368188047382) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 6125012668180596998164) (lf 974935) (lf 974935))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 1103489672254357546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 94568469331996) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 963886874530332756) (lf 5033730115) (lf 5033730115)) (node (lf 6376087583) (lf 1103500669920936016) (lf 6376087583) (lf 6376087583)) (node (lf 3244369) (lf 7969885257028256448574) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 9329000472) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508168) (lf 8855274919476792344620) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 113263389532354) (lf 1130500272888872972) (lf 113263389532354) (lf 113263389532354)) (node (lf 925803) (lf 6051198665889813790732) (lf 925803) (lf 925803))) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 14227816532) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 1130514567479771162) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924184) (lf 7674593213570546450452) (lf 25233924184) (lf 25233924184))) (node (node (lf 963857191810515078) (lf 963864884028997656) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959775259) (lf 864793389076840506) (lf 3959775259) (lf 3959775259)) (node (lf 8191327264458147414166) (lf 1103492971191943216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211559) (lf 7453277329477995986980) (lf 3211559) (lf 3211559))) (node (node (lf 15101075615) (lf 10469851164) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 8486511197877514797142) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 6051198663690790535176) (lf 123710025212113) (lf 123710025212113)) (lf 3490139)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 1035922479140667432) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1117019159479009382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1035953273856082082) (lf 6125012661583527231496) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 106507) (lf 9329000488) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1080958476085968940) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130500273425743892) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 112156226453515) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 125359358771296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 1130517866685792292) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 7969732112650693017622) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 963872580610506776) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 8265060184905422045248) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564384981) (lf 138003608961118) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 8191246172719034187814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 102260621656104) (lf 125355869642914) (lf 125355869642914)) (node (lf 13356277897) (lf 1130496974085505032) (lf 13356277897) (lf 13356277897)) (node (lf 15504007335) (lf 7305658325498614562824) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293049477) (lf 13691347020) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 117660227125306) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 1130493676490096662) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763))) (node (node (lf 46730922074131) (lf 7114276875) (lf 46730922074131) (lf 46730922074131)) (node (lf 65425170161703) (lf 7527109351664846848054) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 1130514568285077542) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453))) (node (node (lf 14832345243) (lf 1008923970718318616) (lf 14832345243) (lf 14832345243)) (node (lf 864796144030826654) (lf 1035933474525855808) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1103503967650562116) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 9060024344) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777801) (lf 1103503963624030216) (lf 1777801) (lf 1777801)) (node (lf 2040049) (lf 999900281473581064) (lf 2040049) (lf 2040049))) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 1103500666028621846) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 6493992585651732906004) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 85767946993688) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 1130514568553513002) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 8191210137324945391642) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 8264916049926136627228) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 1130525566756962392) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424597) (lf 8191327255104513048646) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 10469212171) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8486421102795223040044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 1130511268005314572) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584145455) (lf 828743704692031500) (lf 7584145455) (lf 7584145455))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 14227947604) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 1103473179177041956) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056379) (lf 7969759133148945661972) (lf 2056379) (lf 2056379))) (node (node (lf 13745439023113) (lf 1080958476085461016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 864793390150582330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798001593970114710) (lf 1103500667773452336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326247) (lf 999900283352629284) (lf 3326247) (lf 3326247))) (node (node (lf 15101075601) (lf 7822239228152575868956) (lf 15101075601) (lf 15101075601)) (node (lf 11953940561512599404548) (lf 9150621006130030886998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321425) (lf 828743704423596040) (lf 15101321425) (lf 15101321425)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1130480481410842632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 3020201997) (lf 116560447045686) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 1130507970007253012) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437))) (node (node (lf 3422740499) (lf 1117004866834595916) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 1103475378334548006) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3482023) (lf 7969741119849947774998) (lf 3482023) (lf 3482023))) (node (node (lf 711654513434574986) (lf 105560230330392) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885015) (lf 1130512370872401982) (lf 16711885015) (lf 16711885015)) (node (lf 3309887) (lf 8191327237512327004198) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 105559156588584) (lf 125355869642884) (lf 125355869642884)) (node (lf 1777863) (lf 138001058430984) (lf 1777863) (lf 1777863)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 14362001415) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 126456320278586) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 647243) (lf 1103478675795738646) (lf 647243) (lf 647243)) (node (lf 2007269) (lf 8191264172823892541452) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 1035951068658057312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 8412553067204515938358) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 1130522264866586662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 7969849206241004863510) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 123151745499160) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028272) (lf 8412670172889455689804) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 1130517868967493702) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 936857586492899398) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 112159246352408) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 125355869110316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1130485979237498892) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 8191237149027105013768) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1106026) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 13690945612) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 1130494776270176282) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 105557411561496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 1008906378532306998) (lf 12886417590) (lf 12886417590)) (node (lf 135804250415255) (lf 134702523875376) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 105563585773596) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1117009263874359380) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 6272523563778688778248) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408215))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 954857686116761644) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1103496267310956556) (lf 44535388921869) (lf 44535388921869)) (node (lf 843855) (lf 7453151215494289850380) (lf 843855) (lf 843855))) (node (node (lf 3288473609) (lf 1080963973643681803) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 123159664394326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101206673) (lf 1103478676735262756) (lf 15101206673) (lf 15101206673)) (node (lf 2007261) (lf 999900282278887444) (lf 2007261) (lf 2007261))) (node (node (lf 1261056275853262868) (lf 12885426200) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224227823600260169882) (lf 918836585679126586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106603545) (lf 134702926594110) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522857) (lf 828759099599880230) (lf 3522857) (lf 3522857))) (node (node (lf 1008911880251736208) (lf 8486322014807327686684) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289283) (lf 1080987063388209242) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764496) (lf 8191020976244990836744) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 737320) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 1130485978969063432) (lf 14430036163) (lf 14430036163)) (node (lf 15906676901) (lf 7010501413119470108680) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 125356540198966) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1130514567077117972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 7969759128750899150860) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 117656804606038) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 134702523793446) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 828759098526138390) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 116554273030168) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 8486466149786613104704) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711950553) (lf 1103500668712976446) (lf 16711950553) (lf 16711950553)) (node (lf 3178821) (lf 855785096081817648) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 131948912263208) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712325) (lf 1130511267736879112) (lf 1712325) (lf 1712325)) (node (lf 16711999717) (lf 7305703361494888349704) (lf 16711999717) (lf 16711999717))) (node (node (lf 253969) (lf 1106010) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 112163071557696) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1130507970141470742) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1080990363466727526) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 9150422830154240180278) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 1130500274902138922) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 7674755344256643710998) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 1080987063388209176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526449) (lf 8855401037858544992332) (lf 12953526449) (lf 12953526449)) (node (lf 6510338139) (lf 1103496271471706186) (lf 6510338139) (lf 6510338139)) (node (lf 3457357) (lf 972888582535184458) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 9328869400) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1103473177566429196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 8191291192222633558024) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 16107233392) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 13691076684) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573325) (lf 138001058578458) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 837764092583575576) (lf 118208171532435) (lf 118208171532435)) (node (lf 136352328261814) (lf 1035927976967716918) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068487) (lf 1103489672657010736) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 7969759141945038684196) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 10469720092) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 117654858448982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 7674476113383164837896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 100059182333963) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 9150548925446248644652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495237412451287052) (lf 1130485979774369812) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723467824) (lf 6051207673089068548108) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187981) (lf 1035930177937129530) (lf 1187981) (lf 1187981)) (node (lf 132504104607919) (lf 131955757547606) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 1103486373316771876) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 7674755343157132083220) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50029725442067) (lf 737304) (lf 50029725442067) (lf 50029725442067)) (node (lf 532525) (lf 963872581952913466) (lf 532525) (lf 532525)) (node (lf 66526963769429) (lf 138001998348358) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1035913683316555804) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 131948912394330) (lf 15369609413) (lf 15369609413)) (node (lf 6778806339) (lf 6272568599774962565128) (lf 6778806339) (lf 6778806339)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p42073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34fc890c2d70505356637783271ab20ea288fc1ed0ba944762b085d89ab30eec6ac51179ad240b46b251118ca60f242d18462a12302648484a8d951a19cc547400d81260a2c079800c946340b46de489d9462433411b9111113a350a884c74902a9441e25884bd1aa23fd46aa4c6b821e04548588cd8913b445c5189111219a0b6437781d3075a0ec41938345113a31aa882c081000a0552843c0fb0962441a543d105019d227665e828b058e024c03a90870386045444e4a85a21212c4624489d80d603cc14583b3058e024c44e8a8501da12a406787330e6e1c0c38587870e920bdc0ae867d1b0e130c2608d8f0a8a35fa542c6f101b2042c0f786891b0e175433e8d8f150a16fc543489d813a22743298d82a10f0ecc03a8cdf20fa42ec0118035033e07a4045822d19fa03cc02490872237028c17991198e5220dc3c45117a222356288ac0530115444e04e84bf01d9444616c90b4a217442c0674bb3904a1d225d8cbb30ce62ec24acc9590cce256a887c749221b209439b510b8e72435e80f815494630b64518820b00b601d486b51098582439c6249107819e19f4882c73b05ee1e36388878ca207070c0e38cd2a1ff002420b400d85820bcc8478787001a01ac0378703196a331c3bc902d04de194c66450f78122024c66c50e781f603dc6244a3185b2025c87280750de21bbc35586a9056228c40e983ad07620ecc19c834501fe03b486c90e721f204ac87b8d43197a356466f82c7038643fa880c67314b143fe04884a9012e1aa4353806b211e03ec07b8d87186e014425f84c10176406c24983dea1fb336c0e18cb8a1f733640e18cb4a1ef356487b8cfca1f3025c0db9088a1ef0a1c6a150e9906a1d12873c2d90dde0ec419c90e900a2439a87ac075011543ce04090f1819e422e845871aa1df15140ae50ed85b201d419c82509463009451881d321d143ae4098758a1d30b6403a86ef07620ce407f808b21cf33f4843cd5904c230da518c6f105b2025c87282b1210e0ce41268a0f21ce28c46a150e7804a025c3788a410cda2914344810309d602ea518c6ef04d619cc5184a0f942219cc507508785b2421a872c6ef04260a0a871c6250839438637783b906720ea286fc3270766435286ec2bd00da1bbc067908f0e6e0ecc38583a90ed20c9c12250a7a14e1d9286dc1c302a943660d690baa1af094c3208232a1ab0bcc8128244a1a720d43b250d1a17a4332867c8370ea9433637886ef05660adc04d82d72191432e15b90c9841a0a0a863c8350f4d4316256806f038e033c39987370e061c2c3e187ab09aa16f420a50c3819e43063aa90bf906e1cd285ec1d30dde0b4c1de83aca1771bbc85cc099033142de06a8308a16b1bbc0e983bb075942ce07e808aa163076483e50af82320592856c74b10261daa855c155010242a63a290a7906a1c6a852c8370e81428e41e881e846f1bbc04d8236a143121c2365015813a405284fc7110ed94276028808a900b20e4402509b8676059284cc76d019e1c4439d50918dde424211bc2d704fd08be1178025046d425e377833b07760ea284ac0992121424e1028244a12304840ce508f85e642360678787211720d4399508980b202da843c6ef03a60ec2842c6ef01aa035c1d850838416094240dc07505b2082c12947178e2e206a840c027007208b283fc105011541f6377907b8132067283cc4c90bb10eae35e86e287530eac07383a8a0ef209c37150758d720ff42da8532a0e71ae42c886eca0e3085410b86b2a0df148438cc7d30dca1c64418506d8156129a835c6bd0dfd41a636a86b506aa1bb2833c6bd0dc9419680c803aa0c71b2437f478f907a1e3a830c5090b4d417e28185208667054c199482390461a4a82ec4f30d111f3e41687ce8ea31c643a8505b8f961f7e41e87dea0b31f7c41e8826a0af042418450558d261f8c4168822a0a71f2c3eac83d0fa94146377837106e60c8c13e504f860e0bfc076504d806a00dc307504b8d9e15ec824c1530a91411e35386991fd1411616b827aa0870b5413e50418b6a1974203849ca07f1b8481ec5df0fe720ac41687f2a077140428f5039841e08341ba50378ac21564095503580e240ce083808aa06316bc0fa81f303a60f02817c11d027d11a61ea8468a05b027426283d508e140ae08c813ea05304fc01a8232a04f0bd4812c765106a1e1a1bac6ef06e9408e06c80e903e500060048005000212b42a1841502ae40863d6901f90261d2a80ec62d0c621aca80dc0df01ca00ea80cc20f04221aca80bc09d18a240562638470a02704140e881f0a023130c807c1d50ba1403608281d103e5402e082900980e2022a803cff51ff1401608c814083f716c425341f583f603540fa50038cc21bea800c109077e0c427ffc4d51ffb1e9c2b6c8350f8511a604e84c508d1159e2b686a30acd3fee2f986fa9ff331142d18c509fef07540f985e90df53fc621485668ba702741e78ff08b9f174c07485ce9feb07542f78ff3898617527f8c481097e11a27f7c6c30b0a1b927f6c6611fd71aa434d8fe98b721bea7f3c6e30c2a3f9641487fb90721fea7f1c6a90d3619847f0c5b10df53f7e22b85aa89ef138c27b80ec9fbb20f441d4fdb8d8215f43724fd98252065a5cdc6c30dc929e65cd837f14f13f5e287851100753f5610982d504b13f4e2de85090b49) (q (ReplayFast.packedGroup 6 0x422637781dd06760ec2541c26119e1284607e91488f13035406d90888ed701cc0ee909a818f031c0e0876b00e21e2483e8a0f804641fa3c4c1c1201645141dd810503e11dae06380c503820af403682370dde1dac5418a1114ca097c8be81830b8e30bc611820520fa09bc01a8023006e043c08d877d0462405c60d88250c4231143848c3f078e013400e476b818e031405f8237212e42d406e80eb0ed643ec617825f0f111dae15e823900da1a9c34f86530ed6097c50786250c76199c81690268ed7070460f8c45038611c4611803720f9031e16e80c68cef435c03687390ed6033c33b824aa00f09bc67ac0cf217e1dea3bcc8350ef11c2e67a916718c51c0e6a7902d1a990b9e03682c1019e1cdc38587690e661c0c3c382e6818f031c046470781360b5c377827f05060a140fe90dc85cf1bbc849912d064e19b41d483b305f1031e8b7909705821bbc0e990b50776035c06e80eb05ae0ea40f88327033e031c17390cd016a43642368707220e03dc8738c2f1846401c3298ba705da28f2883d0f722d91c1e87b8ce71992311408a80f70e0d031e06180c7096212dc25e84bb220e2a3c89387030e4e463c6e08ff51b89463e2368bb108e600fc05242e78dde0eec1d48327216a0b5c07580dd00da0b041738453205a11c48b88037216243dc06787370e161da48bf825f185e2a3c8c6c2050c56092a8bfc06d212609243158d4c85cf1bbc1dd83a9064e42d416b806d05820b9c6228d4f01ee097c04980cf221a424a8b5c8250ed10b9e0cf86ef07760ea419390b505ae03ac0e9909700da0b0404a918d21b245ac32982e722db45fc12f8c1f1846045438342e781ee439c6119007147a0b9c541470780da033c8bf91810e6a097c29e8707184617643aa8ff9030d45ae65a8c6b22d645b28c6c095033e074c03682c1230e033c39a87370e0e1c2c3bd87490ed2463465a8c6b22da06ac8c5518d812a01b416082052126194c12f826f0516305a8c5ccb5191630bc8c4c16f02a9461e07b80f3182d45fe87b806d019e1cdc3858769212632d4635916d1a9d45f612d825f184d33d6149828b19e945be03881d3077604140f8808b228a008c83e5165904a1c7a893c06d05821ccc3b280cf096e12ec547825f0cee44b2547cc45205a310a4acc06d04be4592046d097113a02348b786f1196625640e081c30396335c69d90b5013241f486c8ff501d60b5c01b90cd18c21a246998d1908e20a2c33e8d2f0ca62a3a046c6ef011a02440498cd71a320764893516f81de03dc615807122f925664ac889d196645bc8c182c10de21bbc8bf8d1903a642d41dd80d701d60ea419391810a7a45ec2ec8d2b03f234ec81685411a5e34dc32985f50d1234cc33e85c517fd46163298d2ea2ff1bbc04d82d704fe0a0c8668025005608346788261216630aa4acc89d12b2346416b916292b322746598093113a45bc16086ef03a642d41dd80d701c603ac1d4832722fa45fc4ac9181230712c425e8d331fea34ea4acc6f10386072c66b8d3b217606ac7fa85d50bda32243448d3702e225628c0c06b019e443c0ae517f8a7a45ec2ec8d2b1a7640b469786530b8a28f28bec0f701e630ac84e8c60a2df043c08a916ea2f714f42a285d91a7545e607d80cea2ef042c8bac5f503f145ce1e784a6a2e303dc07990e72142305a8b7d0b119ad2ec604e902d08da31cc2438db6975f2ebc3368bb0a2db025487d8cd9019e1cd439b87070e161d543a4818702ba168c29e85d91aa945ae11b80ef01f603dc0798d51185e318c0e983bb00a2025c05d84e903f11e2611b81d920fa046c64590bb033e01b416086ef077643641d48c63064e011c05187270e521c0c38387650f12092433682f4a2d315045ef5167850e31728b2c0410101458e37786ab0d3e074c85a834f07614586697862b1b65446688c80a6a2bf20dc394508da11a0bd28aeccd719ce18ac8168ce4a2b703ec7fa8d32a2b31ccc3bc80cf030609ca851cdb7229a372a3fcc6150d26428c3fc515780b602da8aac09522aa01b40ee914d1aaa1bbc0e39157019e423c39b83b30e160ea43b483270491455e0ee914d1aaa168c0e3809500da4214067915581f603dc6a88435185d4216142809500da1bbc39a87370e0e1c2c3aa87b50ed209241238327002e006c84283b1030e117406e819f08e6028405e8c62a2a7024c0368205225a09bc3b39151906e1dea886d10d0ed1453e036912ca29b132488e50279a5e311489680f7204d452e39988350e4d452604b8051016d451e3778667170d28063778bfd1712060450051458de6014402981bea28700fc3888085048e1c6c00d87030f4e105a850c4bf214143fe25b84bb1b651c563d880cf0e2a1cf2388c7650eda1c0c388871b0f5e43fa8a0c70b227f1cdc067513da1ce0b0437790f719b235346a88c2f097619f45fe8b89030644ee06787330e6e1c0c385871b0f5643fe87f8084a273033c20b8737226f20943d551358eda1fb43d7513380da01bc6954c0d81260b043779133096219f46068bfd171209ac17a87870e061ccc3b280cf225a060c66b51339a6636dc89684bb0eda1c443d7841708360f2429e8dc1098e1762898c1fd050544be84b8d8ea25b081412350a1812e4282895c3c90a8a1072894c62b082d449e83e82d7224b00d4141512380da1bbc122909303fa) (ReplayFast.packedGroup 6 0x1a4391874d220944368868248a3ef1bbc1c58b32a3eb1a1c1865173a36e351407480d501ce036c37986f10622470434386531b3211b48b98470a3e70ecc8f8c285061147be8ea8c56a3db12d425c8cc9205a331a8f5cd5d065a32e28f4c6ef05a645228f3cbb30ead47968b78b6ea17f007406790bf0e09478e39d826d23c31fb43c051dfa17a3512864c6ef19f234fc04d90c8a36f08348db51dd80e6077c2a88166a3a3071404891d08f4720943d151db8466476610682b2a3af04643b547b18f321ec2423c099108d475604b86ef053a09fa8e9c1b7205547461cb81850f2e1fb43ad51cfa296033a8e6c05b0542083411651cb8e6a033a860c369019e43040c251c9877e0d828e3c0cf09b615b439951c59a7e0da46ae51c38136269a8dbc6ef01360a6c14050ed841643b28d9c06901e2028c0419033a2ca1caa66fc11502a932161b4826c976b14242de85a68f371bbc3cd483380ea468a3cdc1d90eef0b4c1d647738a06147a11cc09304d90666513833119be01f40cc8c85236608e21dbc6ef06f22ae211cd09101321aac34f86f10dde073c83e90d9005243441a683530472269c15982dd02120efc168831104a6190c13187770ee61e7441688330f360eac5da8b8d07160eda642c19900fa02640e7907d21b200d44de419980fa424466f9033195e026437781cf033206ac642816f130d40ce03e8331206608b48d9d0910d561a7c01a820b21620d4a8d8c17502e631fa819c0990dde008c0e7819c99bf1bbc66f837b1571337e03e8099043e073c86c907d006a296c4dec6f10dde0adc15a89b1859e0a0a4d3c6ef236d1dfe409877e80fb46c4640807d1846265e038805320fd01f603e8cdb236232041988a270de61a5c34f86a904c2097c66f8cd519ae46cc02f820b067a33841198cab0c42265c4d38ceb0a6615a42b5817302920754264911f101d269e4cb8cdf23621bac59486bd130e2c248d3858f15dd265e57e8a2700fa336c66f89970662097c66b833d1956269c2e78ced086e151467249a7944e01f466d8cdf236232041308cd50dd60d8402f81ed0b3205224cbc07d19b6289c1308cd52362320402f825f19ae082c66f82330c420cc419e8cab2366338437986970d5233ac29981730292269c40789b103da15cc4de407da362320403e807100a640ca03ecc2300fa464c4cb51bf8f56105a4cbc07d06621aac34f8997232b0efc1a650e58dfa33b24cbc07d06621aac34f899703ef0efc1a5407d866207dc85e807d132e1aac34f834b16ff1bac1b0499786620cf466f407d944e07dc85e899700fa01fc6708069236232048ca82d102120c44184867b050a2dfc0fc81f10bb617d42f6819f036e33a46768c59095e136c04780a317431f243cc873096ff32ac0e4869f0dde1aa406d81d521ca33b466c90f7058a46fc672856f0a8a2e841c58b7ea37f0cc4193902d19ce12d406787350e6e20dc412877b0f6a1d24137801b002e118c2e2815c932f3384407c6ef132d07de85e8ceb2362320451386f30d2e1aa4670810903ee335c8ca825d0592046466a805f028a04fc299819f0c4208bc1198285054e0a6c0fe8c5919b243dc078803f04de028c397c7810e3f1fb439741f780d20cc416891c3237e07dc041817319be0cf465541f78e3e20943e3871b106a203c1688075236232043788311061219ec3438ce9059a12c426d86790dfa176c3128ced04a60754105821303ee06dc15a51bf81de03e48df8310a38700fc0218c5919aa470608082a7061146fe3438ce8a3670ce485e91b2a37b025c08082a722ad46ee85e8cdaa37301548054997932a0e2c4cb51b580e21bcc0df9145216546c68d883310dde2ae4566898719be0e2c1b08ce1067632ac0b886eb19d546c61988a2719be46d46118987236233541df8cdb04b6335c19e8cab02e2113c67551b1a36a46c461151b784260b5414151b1a362402a8dac33119be289c4c3816f19560cf41df91b399ae097c66d51b1825a1bcc34b86a900c6016c29c81bf235f261c577813113cd1c3e3c0801d0fda1c3a8d6c6fd19a546ae16882508eeb20743ba508b819e20fe845808286632a8c41f8393066146a60e88164a34f140c2c1906ea3470b4484151a18fe61782423c11b0356066a198c331107f1bbc55c433186622a8a046c08d1a390cc61bc833115991f8641f879190721f82198d1a316520cc458486c90f221e7442391a10dfd0cc618b86c9144e0cc411f91a58c8e2c828d1c6c916121b8c413883d107641ac8d0c37d0b7e279c0f68b12a33f17843f986e4905720b4415519d8e76033a8cdcce1212232fa8ccd09119bd1f3641c87cca3230a0c6a2516f87661bbc8c8916ea32f19f45c5519599ae3384355869f0dde32ac1a9832d23222cea8c9c3b919bd46461c9838b169945be1c68b3aa2db1b1c2e086fea2cf12dc6cc512781321bbc893514983b20ec2893c28104fe00d4073907ca20f07f414050f9808a0212877c1cf21b142460eb9090a1af026437790d6a1bb0264377803f008231b464b90d7823606c40cd50b581fe43e284dc83d107641aa3a0c741106e1c72063c0c714052a3666c865319cd031e16e889d018e348412f8c3705ba1a9c34f86f1089a1a246c3843b0cfa18ec5464ff99ff2308a84bc1830b8e33b2635c06b1aaa353463581cb21dd031e16e80c70119))) (q (ReplayFast.packedGroup 6 0x48749128369039e00348e190f70976070403482cd019e1ce4409879504b2035407380e103fa0b3412883270d0e44141cb522d84b2035407391f4a4571894914c25706120c9c1d98396a3e701a4067873910261e5439b88250f561cd441b877b078a105c312825304ae07f4193826d23e60e5a913ccd3195231ec08a81a10309489600691c3039e488e546819888c7194c231522183aa487e37e8d54a43b12ec0e7800d238643dc0e080e901ce038406d806908e20b34067921b8e6e20943d583c3007201a48fc8416a41b01a420d84170a7a0f242e7920ca43307540e98da2a42343846c7513ba2ca1f1a12cc2592276074c6ae51f78ca609cc13880170706061222dc2c506d2006400d818b08b609ca89dc25903aa420e37e8d7499bf01a489d4259839e00348e190f7038201a444e900719be07546708d451b4607448418cbf019e045439a8259106e168c3aa83670315337e66f9083896e47da66fc1d5001a22748e1900719be073c87b81c100d2033c3998739106a204c3c387950dfa48446aa8369072e0c9c8418d1504c20a1c1794cdf80d2073c006889d2386401c1da8cdea41b03a406d80691b8a40b42388dbd0786105a8fbc4bd097607545184cf5a05a371266fd1c321ee07040ea8ce11b46074467a8cbf019e045439a88370eaa09642d18cde84b3070467a80cf0e6e20943d58d9904b240b41938d970a8a4602884c825221147be6d181df197d47b639980cea2e742846cc5099800e0212803d1ff057e3512006c1d1001933f687b8cd9040a28b267ac4b509723664661d02d1b2d2ebe16582cd1a4928c65188dc496af033c598c733106a1c6c042473b8dfa351238fc653170500360ea800d039e070407380db00d21bbc6558cb319a6024438f91ed0e7632d41418039041a32bc12e82cb166228b407b80f123de32e2598c0e901c21a7c35486250c56331c21384370ad128b684c82468e77003465982c303aa334c8f681cf19561bbc39d8cc90b461d6e329836717051cee38f81cf195602440e080e901b601a4816846d08e2331c2398037004e0f0c1e7862b1986011420b87a70f521eac41a8837104a1e7c382873707da00740678519022603c463f8c57036e050238fc0e701b61bbc0fe8205050632d2006c6ab0d3e052c906875b001a0e141a9873b166228b40ea832d0dfa1c7a596c04301091c7e3778d8f1aea0efc5a2871f165928b6906875b001a0cb40a586ab0d3e0e141a9873b166201a407b86fd03aa024416486ef16ae35541b48a2c96af070407480e701b61bbc141827f00720a14238908f096e3712598c1cf13d91cee0e7873b13db1bf4908473b84ba097c19681d50e7633d46c783bf1ae91cee073873b06d2432451b83bf168a06042df89ed03ca2d1a51bcd43236e33f239dc6ef16622cca006d20d0296073c07381d52432486c6708091001a097c12e8d791aba0efc803400d839e486c670920d02961aac34f835301ce075490c875b16ae35e400681cf19c202448c8814b0382039c03482cb097a2ebc8f58a37048e1db43f6873b0f5e033c90f80f11b3231b42d191d5174e455e3298d44946f18ac6cb902d1b32168c51b4baf859601a407b80cf0e661cdc41a88250f0e1da417c82470cf619943128bae801b073c67080910382035407380db00d21bbc0f183bf23d603dc15e84bd211e0a1413f8d45001a0a1c63691571a011d6e0a581cf01ce47dc0ea875b22c633823adc09123ee0ecc906814b01ce48643ad825f04ba458c803c1c101aa039c03491911aba340418491b7238245cc1428d4518da0b0c07884bd200d1d6e073814b23ee4864906921b0596464408a8091038201a43ad8d9d01f212bc06787330e6a1cdc41a8837104a1c6c38287550f6a1da4123862b1b2e40b46cc85a3030e067c90e80090109487606a80db00d2007422e803d007e11cc05c8c6c8eb7464408a8069243a091c3b687ed0f5e487c6cc85a30eb5487e07480db205a11c46cb83c30a8a12e420e521d8c5610cc6cb475b812207043ad8cdf8702061a410c83910421a4a5abd191022a02440e08069059609143b687ed0e761d3466f815d02e615146d08d97205a366425a85a3019e03e42e08d9d0bea2d5a90dc14b01ce458a90cd1631b4547de1d9920d0296073c355869f070a0cb41a991f72422075467a92188e3f024416480e701b601a4377836903023554141827f23aa07f41428c7b048a03c401f80a30e3e1db290cc6ef071628b267ac0910592070406a80e700d2097c12e8d751a2a0c2418891b723820a143438d5518f6372c102836901e212c467a826ca42f08141b49215850a09b2909c687062148460ea8ceca3ef0cb48fb838b166316ec0a5869f0dde1aa42df85c5166a2cc42c98568a41f0e345984b67871a47da5a2c6ef168a0e4c5b3520d83aa34ec073814b22c6482e37e8d24811301a4044520980d209740218080a40f0da41cb5205a2ca1e2a878d0f10111464607380db0dde07f41029190a40714f42ed85cea40301a404151ff858a0aec6ae51fd8ca6371286bc03f0082318486b8c88a3f701a40228082a1c703a406d80691a1640b42388d070786151420a425981d2039c07080db1b3240b42388d9700720f0c2a290e304b1420e07380e1210547e63128252a20b0ecc18850ab80d244143f6876d048a005c00390aaa20b) (q (ReplayFast.packedGroup 6 0x1bf46a2910504b2027407582d308da11c423983c30e1e490a635c749001a1bbc1d8832718d632d48448d42a4b749148508d6c8c87027400686ef01de03dc07880f90c860a0c01580ed097e35b48ea8c78a4af00fc053525198c231cc62e923d8c56097466f42598b4612f40e3809104b249446a786fd1b320b64169923d24ad494e29e816aa4a309642d1925284b3168c25e81c7012201a412c8d4f058e1bf46cc923d019e1cdc412876924b2494291ec0f72479496685e889c84b3168c25e81c70122096407b80f11ad2475463a52579a5e35a492ac25f05cd494e16b86fd1b314946163800d0dde34bc37e8d9907620eb4193925084b301a4377809b134e0a0c697820d05960962928c0692126097c6c183b91ad1493e12f82f9204a424a926c4ab00d20f2420b524b80d2105a924c3b91b1d062603486ef134e0a0c69d820d0592062468a524780d212e48a091bea48b03dc0788c66a37f01a48df52438b46071c04880690c8634fc3818d1901e200fc25c825f16ad49060678733106a1f0c26b523f84be28b291ed0bd1ad1431604e8471005a43123c4c6ef01360a0c0158788a18b0274862846c8f131bc4377809b04fe0a0c076820d0f11489620a92218a7a059a8fcc06903fa006c102841723f234ba8e0c02d01d945a685e8d74a18b13cc0764b3181fe03b23c4c103056d1c3e04880f9218909666858189819e09740218b30801b073c0c480f101f2003462c8ce921424892006c18901f203c407486ef03a6075412c8bb10e1e00343c48da30e3f37141b4871e8f130034387818901e203e407482591762074c377916917061bf43c45169801a03a40c480f904b21c3c0788bb103aa074c0e8869f0d520da465f8d990ca647042b491691b4147060e9818901f2096400683691b3a10c46cb400d801a07540e991c324591c3e0c480f101f203a412c8bb103aa074c888921d04b20754006818901e203e48e1910503a644441b481d10e1e1bbc2d186531b7a47046e78173132947060c480f903aa10c46e5425983aa074c0e8818901f203c400691c30dde0964916922106d22e0c32991c124394886354869f082215bc6d18cbf1b3a31b42a290a10f122f7a12cc1d503a6062407c80f101ee45cc8e0921d0b4609646ba51c18dfa468e63d90a11b95096600691c3031203c407c81d50c86074c8b9836903a21c3c08a80c1039e43dc07383c90b4631ec32982591a2a46f40f191c0a2e7368c6ce8c6d0b4645ca387d20d18ae428466646439aaa318c6a885a32142353a12cc0690086080438782728313073c12c818919ca40b4912418984b2073c00691c321ee0704034922103a2074c0ea91ad2346033c39a88370eaa1dec3da923d030e0624321523da47a40b4920923f2471490665a923f822a0df40c5523d998e35346cb811524770da40c54189830e062408a8369197d48e665f8cc908b6118a917d0e11a85020e0348009010547f637e91fca45b487c6a252278e7a033a910c259039e00348e190f7038201a40e881d303aa44448d6910523460da40678735106e1d543bd91f3205a483491081150309488690a921d8dfa371290ac3690ca60e0c138520d99a6168c66451f38dfa36f28f7c4b7199146b616391c3059a3512871c2cd21c5468e25e8dbd096e33d2888cd971b4640b42d18d98a20b1c0c2d18d5484b3073c00691c321ee070403484bb04b2336491c82c7019d1e263298d988c87045465a42598f120964208800d23861a7c35481d303aa48646a28643197e15bc2a28d990ca6168c5ef50e3858e35123c4c2590976073c00691c321ee0704034814b03ba47bc6a282c7019e1cd441b87b50c8644446cc4643839e00348e190f70976070403482591a8a0b1c06780e901ce038406d921a84b312ec12c81cf001a470c87b81c101ce03840348385059a033c39a88370eaa1dec91c81d103aa31bc3c490e3030a487c00b8113022a09b463f82850c8642d4657828f18ad438e00691c306d24882637d0f718de062c08a91ac98df0da490f4789833e073c00691c321ee12ec0e08069059a033c91c81d503a2441439b88250f561cd441b877b0eaa09640c0921f0f12468c63791f3050a09b48718201195d47ce07480d501b61bcc37880b7017a009c02e84710939468e8de8c6f8dfa489a3c4c0e101ce03540e0800d039e470c87b825909760b3403480cf247207440ea921f23e6441439b88250f561cd441b877b070a03a406d86f30de2190c8d1922d242a48bc87182850f1231bc90e84a2a1c7073c00691c321ee09b413882011a2a194c87151a381c2039c0068259070a470c0e8864301aa1bc404f82b52346079c18451a381c2039c0068259070a470c0e886430de2027c15a81cf001a470c87b84bb038201a416680cf0e72204c3ca8737104a1eac12c80d501ce038491486250836171490646438d561a7c10591a304a60d341df90010c860d8291cc4bb001a03a407380e101b6489490dd21b08e148de239846ca46b05bc041523388e61352918c16f02ad485665a8c57195e1e241009214a45f03a406a80db08da02e463a85a318f548b600691c3059a12ec12c81cf21ee070406a80e701c2018402c8c6323e631ba90ec3cf08e1441600691c32442487491281cf001a470c87b84bb038201a416680cf0e6a20dc3bd8369220a09b4142922ca20b) (ReplayFast.packedGroup 6 0xa141da82f2965b1cdc41287690e6620d438d806903fa0834122832d165a32ba923c06923d635c465c817302b5485604d8737104a1da439988350f0e0b3400680690dde359412f9211050a0a0401a81fd048a0c9c1968165198d484616682f50cfa1d867fa8db6844b026c00686f10dde09fc1418285005607f410682b7044a132459842258e6620d43b08d651a0e097c0218224a3ab026c1668091038a01a40678737104a1da43d5800d0dde10448d18d2f22c235a412f8247049207f400d8327065a0a0c20e8cc901c6494a8d1c09100d2033c39b88250f5600341e484d91a3a4444075912f8bb214f420a511181361ccc41a871b00d21bbc141820d19e2010c130808489b30f2404d8069019e1cdc41287ab001a1bbc315924d083a14f42ec80eb09860a0c6b681fd247d115604d809100d2033c12c800d0dde0b3c8db909704fe0a0c142802b03fa136488184551b65440e2648c5d821203b222ac735106e1c1439988350e4e02440348d0718e6010c22a44d9812201a40678735106e1c1439988350e4e31740218d8f1a5e31841e484d89b1f01a4315825d1459317639a88370e0a1ccc41a8727012201a46858c5d079200fc26cc4d9014534561668091038a01a40678737104a1eac0068d4f1a32363c6a6914d0992345465a4d8f801a01a41e4862b083a493429e8d510986176268ac5d9022a0cb429e9180980b0cb4855470f857e0b2468e4643822a0cb48c0425984b21c3c8168dbd0c86345447f8da3180a44bc8814c05a2220b1c25d809100d20814602862b23aa28b247fcd15012207141b488fe9a2b03c407c91a291ff0b1c8168dbd0976027403480cf0e661cdc41a88250e4e1eac3b488ff1b1e35d468a8db11b96428425f90c518f536c637886ef099a19f434486731715345603480cf0e6e20943d58735106e1dec66f841704c2006c1e28d1504da36c4105862100c60a141184d8fa05a36f425d82c700d2033c39988350e6e20943d5876911fe01d439a88370ef61f0c00682d1220a372c6c7924b0c4a094c0fe867304e5363e163809d0786006c237827308e6199c26b48ff858e36f425d800d00d21a9c34f86ef1a7618ec102862b049623fc20d8327065a14f40b58cd28c870964387902d1b7a12ec04e80911aaa269c69d82cb0c56190c3b28da3038a363a321c2591aaa1c3c07b8643059e35d26c7c09d134e34ec8168dbd1b1e337c8eac25f1ae9363e04e82cf03111c3e12c8dc50e1e03dc07880f91aea31ec6e590bd1b46425c6aa865306d2475416886872002363a8eac0f91b9610cc8dfcd3b0d4e1a7c3778dbd22e718ec8b4c62b170d425e16791d48e1f09646e284b70e1e368c3b28d550ca6425c888cd3b2422227284bc2590eca3554048817b0dde30146ba825f05ce425c5194c05801a1bbc169924907591d9600680690dde026c4d382d7046e34ec14183b1075a0a1416581fd041a0c9c1d98d1504ba09143b288350f0e0bcc8b4470f84b212dc0488069038a0b340678735106e1d543bd870f238635543298369242a09cc00b81848e1f096425b8091038a01a416680cf0e6a20dc3bd8d3b0e1e35543298369040a09ca387c2591a7612dc04881c500d20b34067870f1aea097c602867d1b9644442198dbca2231a9c34f84110c5618ec1b29146980b0b340678733106a1e1c1da82f88e1f026c39a88370e0a1ccc41a872704b2024403486ef059e475413f828318f60a140fe803f08ab495c051845509b305fc00e4259980a1bf412c80f101f249648b9425989b2096460286fd058e027425e81c7012201a406787330e6e20d441287270f861eac923889d1aba44443878d9d237e45ca862c28b2189491e25e8091038e136412c8c050dfa0b1c03480cf0e6e20943d58733106a1f0c00682d1220a497c6ce90e11b0d48ce27680eca38348cc23751bf851612fc862d23724ad301612c8c050dfa431407b80f101f245cc169925aa18b096426c8c050dfa0274075847107860ae481684bd038e024403480cf0e6e20943d590c505a64984923862b01194316034911122523492602c2590dfa301407b80f101f245cc85e925a980b136437e82c704b240b425e81c7012201a406787330e6e20d441287c324ba3014930408d811a3482602c7690f56027400685bf0e1e470425f90c508da11c401683c301da46fc27886730cda3012930cd971a5649546b2525d897a02440e384d90dfa0b1c03480cf0e6e20943b487ab0e6620d43e18259205a0034882925d24bf40b400686ef0e1e35fe6cb83ad077235fa92ed1c11b6d494600686ef1403349450083aca4870c9c1d85105813a44128e0c2c7001a01a43778d331b3a081431583b1064e092a862c4bf218945061e78101094d441625f810d21134704238470f80d202742e285bf082a13541e1847308dd136637e84d9238649646a244d98dfa12f40e380910e1e136415c82d7059e44446928d5d0c5603dc12f8cde89b31c3c12c800d0dde190c26c8baf05820b2c1d68d1d14030ee469044d9813a1bbc141803908de11cc23884bf041a09fc142869f205a1a9c31d84bd038e024403486f1019e1ccc41a87270f86495c92891d5016a1a242df908914021364699862b1b6d4226333866d228e06044ff470f8dfa096481684bd038e02440348d191a8a0b2c3878643228231aa387cd190596)))) (q (q (ReplayFast.packedGroup 6 0x18a600680eb0dde030412c84c91afe115606082590992130c353869f0de211546ce86291ada1a2444e8d330c7618ac12f8a410cce290a314c00d01d61bbc0608259098611546ce83ad0772361a22ac0c104b2131c26186f10dde11543148689171a22746cc8d5d0ca619f41b38b8a971b096426186f10c521a2422a82c7098e1324254809102f601a4353869f0dde18ec50086531076033c0c18b890cda2e2a500c00d00d235a4697916104be303241dc737104a1eac39988350f8601a41e4924d082a18ac29e8d1d0b9e19f49014629818209642638a010c5236648708d828c53477c50080c104b2115416384a901b203ac07285bb012201a437783c90ca647e45c386290cda2e2c3278253171a07f4835827322b220ec3be8835107a20943e188270f56136c3708579082947e6312924d0c8a1ea41868837050a1dec13851df86ce1152500c0c104b2115426380eb001a1bbc8ef8a011b320eb41dc8d829403096434f84c90d4e18ec06080eb001a1bbc3298b870c5628028efc0c104b2115416384c7095203ac048800d00d21bbc0c180cf0e6e20943d5876924a20814315924d0496490c6cc4455818211548ef91c3113a35128efc25909861bc422a8689098e132425480eb01be05ec353869f0dde18ec851827f050a44f40c18b89234718ac6d88d1c97131bbc8a38b88a27b44bc0488069234635a4697825f0cfa4232897c2c105963472851c06900f234fc68c825f0c5644f222ac0c108aa470c9178d4488ab030412c84c70992130c07580df001a1a9c34f863b08aa44bc85191f9212e477a8fcc0c1217a31b2851c6f30de2027c23b84a3214544be3778d4f22c2366413f9147075a0c0c5c450a38dde2ddc3398b7488ab030412c84a901d6024400686ef03060604851817f08aa425c6a283ad0772350a22ac259098e12a4631845518c1428e12c84c70952353c6978455859611520bfc03f079211dc052872b0e52209441b87ab0f8a4462060c259001a05fc07780f701e203e4519899506d244bc04b80c1044a45cc5d88ff5070a16ec355869f0dde370485192151a660d4c8fbc32d231f194c59d4225898613246db40c184b205fc07880f9225e025c07b8a33132a0da4077800d00f2104406085d522e60894850846d091617b4228517380ea0b4407640c184b2131c060512f9fea31e2112cff51b82194c1124a339fea35b24cacff5101f31e484b8d50818305fc07c80f101ee030c06080ef038a096403486ef01ca03ac2618dc11ada31e41e490971aa20da432982250ec220dc3d48793082e18943368b8b245228cc181807f101d1d863aa877b23ed089620886a70d3e1bbc8b98d3282ff26540bf822504b240b42588760844b12ec0bfc259001a265426385d50bb6176429e809d08e20f3c1e1846d08e640b411282c5038a024403480cf0e661cdc41a88250e4e1f0c3d5874924a6369c022817f076a37246b284d517620a2c0534dc9813a11c41e7802d08da1bc4168910501da04040fd417f932a027412c84c708e20f3c816800d0baa11b423983c30bb214f411282c50122071403480cf0e6620d43e18737104a1eac9298da7008a1cd441b87050e4e176c102801d02fe13548c7499584b247e44ca84b1225d265612c822523f248ac1b484ab08b2003425485d90b76003437787610a9e3fd44ca921502e63722915c4b3095a44ba8fcc225058a071412c8091001a01a406787350e6e20dc41287550ef61d248fc91f71b6645342648cc90bb2045429e854f02ae05cc6e15215a1463332321c1c50122190a908c5db09a947e611282c50122071403480cf0e6e20943d58735106e0da412c800d23f2176429e84150ef61d540488019003606141c1826ca3f308941628091038a01a40678735106e1d543bd91f7242201d439b88250f560da412c80eb098637048fc826d050a48541448d68a42b036407580750122071403480cf0e72204c3ca8737104a1eac39a88370eaa1ccc41a87c3242a48ac925521581b203ac0488019030a067c186867b2406408a908c411044a0b1404881c500d2033c39b88250ed21cd441b877b0eaa0da4353869f0dde18ec8fb8d2f22c20814516824b04be0e346b48d83077e2db28fbc369058a071404891f6a407176c26d511980d2105490184d4844b071412c80910dde089404e902d098e11b4238847300720f3c90a9249134e0a0c14082cf050a12ec6958d651b4e12c412f8045176244649085249813a131c00685d508da114c38184ad09d2354290ac00d098e176429e809d08e20f0c0168039205a0e1403486ef2492269c1418baf059e033c39b88250f56494c90a8d2aa4a701a420a5249898e027423883c308a601a43818d370f5620948eac737059a033a112c259044a12c425b912f9fea3702112c2cd038a0964048800d00d2033c3998737106a20943e187ab0e9208948e18d4f165a35348a684c9196a176408a853d0a9e055c0b98d52965b0f245968d37801a01a48974b2d8792470c03484c31aa2493420a853d0b9e176c33684da844b0b340e282591a2a11548ea8259038a0b340488069019e1cdc4128749044a0ed600680691a5645342648cb30bb2045429e854f02ae05cc69b422581360b3403480cf0e6e20943a48733106a1e1c1c2800d0dde089407180eb0bb214f490a914d0a9e491c12f8b2d0502) (q (ReplayFast.packedGroup 6 0x1bf46e58d55021a28da6acc0c1001a1a9c34f86ef0c7647cc315892b17f62e041b486fd0cce35548e08bfc88ab06245d7845523e61304639c6fd1b951156353869f082218ec68381c5012201a40678737104a1da407580df01821bbc3158b8106d20e4c37e8d552262092a0c4c4b108aa34940c480c1012200340348c730bb2175429e85db175e3684353869f08220b9c315863b0f4e2fec41a8667234531ce06080910992131c6cb8d990c560f249268d7f0f52116e41b87b488ab12c40e2818901820244006806908b6176429e8baf019e1cd439b8837104a1d543bd87b50f561d241738455076a01dc816914d0c8648e468a8109146f026c16780ec88ab00342ec853d0122071403480cf0e6e20943d582e70e6a20dc3da877b0eaa1ccc41a87c30e3617542ed8d2b09aa11cc22a8db3146b027423644558182024422a847708c631cc84b8d4c85cf01a4173445b838a0624060809100d213242638baf019e1ccc39a8737106a20dc41287c30f6a1eac22d8d2b1a5e0f2451a911888b702440e28069019e1cd441b87b50ef61d5439988350e361a7c35384c90c76131c0608a371b66116c22a845c946f03043778a3706d231be3158b80946f02440e28069019e1cdc41287ab1a2a18ac8db8cdf249a0974685418981820244034818918de28dc6d34c6f895e12ac5184a3783122ebc8f98d070122071403480cf205a1cd441b87b50182024451b8c6f08c64872637d02d0e6a20dc3da80c101221bf46ac4a378e6a20dc3aa8733106a1c6c0e280c1012200340348009003202140c5818704ba0da40cf8a37021231ba8e0c2cf2381471e03480cf0e6620d438d8085000e28b28e0c6ef013609fc8acc30501d9438608481f29b4f368c6cb81c7205a36645d780cf0e6a20dc3aa87b51afe00640c5837d030d35fe231845d1a8a11dc84b8c6c9ab337146aa845d212e11dc63d4d078dfa34ea637c3bf03e1116e16480d901be0244239847508ee369c639909700ba353490b80ba88ab071404880690012116c0428d4d04ba46dc68341898182024403486a70d3e10442568189175e18ec22a8da31a4a071c31580cf17f61ccc39b8667106a20943e187ab09b61704173445583122ebc25680c1012205ec0068069038a033c39a8737106e20943aa87ab05ce14f40848455013a11c4016803701da0b3c0b38c6e88ab1cdc41287ab0e6a20dc3da8411095a0304048845524964584315845d146b118c23b84679a32425c630445587924872173c4111afe10520c4c4ad0822030404880690d4e1a7c0c48da31a4a071c5d7863b0c56033c5fd87330e6e199c41a88250f861eac26d85c10835096663690971a8906262568411099a02440068069038a2ebc26580cf0e6620d43e182e70a7a062407280df02ce096401b85db2381062604881c500d2033c39a88370eaa03ac06f80c102f61bbc6378189236e0a0c2a28caf03fa363c65942e78e6e20943d58735106e1d5439988350f86071406c80df095a0304048800d00d210541e1801908de061c239819f09aa176c0f9425981b20394355869f02d607dc0fc40c184b2030417380f701f2303485e8a3285cf0b9c870889d14690b9e22a846704b216ec6ac90e11fea02440068d331ada36dc90a825f205a070c6e084b705ce1c1c6a850e188aa09640608d869ab3119c0608d9722b240b48b34a3584b203046068455818211542588a35113a357416090e0946b42f422a84b1235a438222ac4cd08ce096400684550baa176c2ec853d0de21bbc2589159217a1a248978a41229a356433e91c70386060c659825f1469471e33e84b1012201a48e351a38f86136a6acc09102f643f465c81151ab24602520c4cd0de21a24353869f1a56359431d825f0cfa29028accbaf21c3119c12c800d08aa176429e80c1012201a46d0cd97229a153c65f8da1022a070c0b98a43819e443c0ab446784b20304521846721c2227460650e188ce290c22a8259012201a425d8a45225e1eac4128737019e060c7fa869f08221a9c31d86f11a661a243158b889b6313a42364c0d9fea3672233ca4304b2003422a85d50bb6176429e80c1012201a42568467238622746a28d5d058e19f426d87c70f9220943cc87ab0e7a106c06781831b61119e2568a4304b2003422a85d50bb6176429e809100d244bc6068183019e20ec2334c0d8d3e1044353863b23463032521c2590182361c521800d04b211542ea8dc90182438485e8d98a1c301a422a8259001a176429e85d50bb6290c25680910dde0f2420a87a70f5620d441287c30e6e136c26a84570ce2033c0c189031ffb04248b94b8d8c4a2e32521c0c104b2290c6c3cff5217a3672522c4bb082200342ec853d00d229146bfc3c3079234dc8b0841a9a6f02742384a45897634da521c0c1148618ac85e8d24948701a422a8259001a176429e85d50bb603042088a4508ce12ec34f86a70c7602445218c0d8976451c5c6c41b1ffa136a233c4bb08221ccc39b8835104a1f0c3d584d5082a106c23983c308ce4582522c0c10822115425d869f0d4e18ec12c800d0baa176c2ec853d012201a41e484150f4e1eac41a88250f861cdc26d86291487060c06782b905964942314c67b0cda2e2222ac0c104b21a9c34f86f10986132422a8d97044a18a46b28689113a19f4695863b04be290652186731489) (ReplayFast.packedGroup 6 0x470c871809100d2033c39a88370ef61d5439988350f861c6c060817d099a1bc43448d870312003488683691b91443633e84db0dfa176c2ea8d5485cf13340be86f10d12062420880c1012201a4353869f175e18ec17380cf038a428c6ae42e788221a7c353863b099a1bc4344800d0e6e20943d582e70a7a176447d90a38cfa31ba47dd0831ab90d9e048806902fa47fc0678737104a1eac39a88370eaa09a4060800d0dde471447d818b021e006408a8415244232e20c4c4cd02fa03043788189238622743448d8706ce07145ac8d45098e19f4500cd990ca62ffa1b3c0c102fa06248e1889d099a1bc43448d8721c6024403480cf0e661cd439b8835106e209438d87550ef61eac50083671b93030404880690dde062c5c28005002e0214174826c9b0f1bbc8e28b831aff199c5c24a01899a1bc43448d451a7e19f45ff86fd0ce6355492684c71a9d20ee6ba85451971062620884cd02fa03040bd86a70d3e1bc4344863b225e20ec0e281c718de19f46ae8d1d1aea062431584c717f6194c5004c6f97fe19cc5fe418981d601a468e90c9031218ac12e8710907705f489780eb0122003403486ef019e35fc39b88250ed220ec1d88327231a023241dc17d225e35fc134809100d2033c208869f0d4e18ec26686f10d1203046c38c6f1b9234ec69284c706d220ec8b08b8898df104434f86a70c761bbc68e91c518dd361e0be912f1b0e482c6e4c09104be18ac8e34d878dfa35726bfc17d01d6037c377817b099a361c13f8283050a00e4208809100d2033c39988350f8635fc6e4913d0995372623784731b7b19f426b4d8788221a7c353863b0de21a248514d7f9a3a48f4864493181d6037c377828304fe07f414290d48313003407586ef07620c9c06f8d1d21920974891417d818200340c4807505a205f425484b1097a12dc0bf810d01da19d4498417f9b9637046e485d482fb05f40bf81c5217a361c5ac417fa17a05fc0be818905a2470c03a80c1012200340348225235a033c39b88250e9235fc37e8dbc9aff36740869105221a03b2112c2251afe369e37e871e9aff36742608d96965b35442608d4c82ff42f40bf4795819e116c39a417f82fa062416891c30182024400680690f2a438c0678735106e1ed40bf86fd16591e560be818923860244034879521c6033c6bf8d9d0986368a6bfc735106e1ed40be8189238603040488da711fe130c2638cc31b811e560be818905a2470c0608091001a01a487180cf0e6a20dc3da86fd02ff35146ce9105198636620bec18905a201d40608091001a1bbc3ca8d7f038a070c85e810916b232fc07685d90ac2025c04e88fd1b2e31b46cc817d02fd35fe85e8d7ea23317642ea8db18b2615aa6bfc79503120b4403a80c1012200340348db1235a033c39b88250e9235fc6de8da31b2e40b4881910d974a36626dec2d1238601d4060800d0dde1c7c2ec85d51b92354c1b48b8311fa194c8818db29aa714f40348d4d0ac2153c65a8d53022a05cc0ab471f8dde36f46aa902d0e3d35fe0c48db12386030437786fd1afd36c63ca818923860304048800d00d236c487180cf0e6a20dc3da8b2d1a8a368c66185d51b923662596c737104a1eac39a88370f6a1d540c491c301820244006806911fe17642ea853d1b9210545968019247523fe06080911aaa23fc6618dc49b631e540c482d1238601d4060809100d2438c0678735106e1ed437e8d451986366404e921a8f2b42f43ca4cc38792118a3cac7950312470c06086ef198635fe6a28d97205a1d6c6cc4cc38312470c3ca80c10dde1bf45ef83691706194c3398b810c6a36f42638db297bf35542648d4c8f2b06240608091001a01a43ca81c503862d6465f84c71b320f246bf87b7104a1eac66147958312470c87180c1012201a40678bdf0e6a20dc3da87951b46131c6cc83c91afd1e560c491c321c6024403480cf0e72204c3ca8737104a1eac39a88370ef61d545ef80d905a201d40608da706d2062c00c8017249609b431282852451369e8e18d55098e2cb639b88250f561ccc41a87c323862cb46a74bdf83120304048800d00d2033c39b88250f561bf45ef8cc3998635e25efc5bb08221a7c354856f197e15145ef86730835330e1688075067a46ac12b80350c4a05b429e841a96b307140e38da2831342f40c447658eca3552496d10d019d1156161909283130304006818908aa36740868b590952459c4968cc296b3062422a8b59181a368a5acc18908aa367408680c1001a1bbc0e38b59125a365c03b902d1b322e9407682cf0eb635125d2c09b22ae24c2496cd250d4e1a7c37784110c5618ec495892d17f62e040768667059e2ff46a282fd04d62a025acc18908aa3674692809100d212fc2608d991b2e2ebc1e4862b227111560c480c1001a1aac34f8455174a12ec67a902d229a0d4c8f79183065a19d45ac4cf5895200342ea90ff1b6e02746d84ba5897a12ec25b8cf523e511560e28189012201a422a8ba5175e033c39b88250f561d2452283b508aa06245d281c5012201a40068baf019e1cdc41287ab148a176429e85bb0c863fd490a4ba581821a9c34f86ef01be03ac26184c9098e08946998dc10c7618ac5fd8b810ca60e2c3338d15174a2ff46acc30304fd1156683818908aa03043778d59205a369c1b491fd1705369e03b800d1b43))) (q (ReplayFast.packedGroup 6 0x372c32986731b822e0481684c702fe18ea1b3d0cf0f5109b61b48a2f011a0304377807f13210896034924e83130a2c531417d96ce2d12046c08d097a05f425d84b71fea28c20bec08d097a06246e584bb096e33d48168dc0811b05f40608367044a2274897826d011a01a403c86a70d3e1bbc5178a3d0ce609ac32986671476409c816863a84db05f4112889d225e0d9c0c480c1012205ec00680690d4e1a7c13684610f12346412f8a3d0ce6199c51d863b08221c0c8aa90fb019e4214846446183120d9c112826d02fa2274897809100d2130c23080cf038e1d92230c00d044a1bbc07583b1064e0eb41d9818906ce09b426084c302fa22748978737104a31ac51f82e780d2097c498426d9aa20b5c00686ef07620c9c1d683b300d2354404d89a7046e0a0c699828503fa097c15e90d4844b0d9c0c4817d0182024400680690eb60b9c8e19007019e1cd441b87550ef61ed452288ff044a36746cb902d1b322e94329846308c2006400d8473030e09bc0cf8285051631b408180bc844b0894803875b01221bbc1b48b830316005c08a826d05162ec491c86fd0ca61c7c8a68db291ff29140c4875b012201a41b3817d05ce470c80380cf0e6a20dc3da8733106a1c9c06088ff1b3a330c6cc809d214212fc8628c6c91ff29140c4875b012201a41b3817d05ce470c80380cf0e6e20943d58735106e1ed43aa80c1001a1bbc1b48b83031600645408a010dfa19cc47f841d170b14f42ec4a0189862802540c6ef17061bc43448d7e948b062417391c31aa229142198d4c948b0b9c8e181891aa235143ad809100d20d9c0be9007019e1cd441b87b51fea280637e88fe85cf06243ad8367018202440348baf019e1ccc39a8737106a20dc41287870eaa1dec3da876905ce28045228d9d1b2e40b46cc8463078e10a46c94a45818206241348225175e1d6c04886ef06d22e0c0c5801704da0a2c5d89185018201a412f8b852259280617381890eb602440348baf019e1ccc41a871b06ce29145008d9c948b0b9c0c48a451a5610cc6994a4583121d6c0488069175e033c39988350f0e0d9c060825f150229145c2c6ef0ce619b45c1838b05f12a0617380c10e06114c68a8da6948b026c0678733106a1e1c377892d145a0c9c0fe8b6705020a1417942e783121d6c0488069175e033c39b88250ed20d9c20882e7148a0da4692825f0c5644b2522c69f0d4e18ec06086ef170619cc5c042e78d3e1a9c208863b175e06243ad83670182024403486ef05ce34946a2825f013618ac5fd8a2d03fa199c520c281050a4232173c1890eb602440348baf019e1cdc41287ab06ce0b9c68c8a3f148a341a51fc0eb22210b9e06081890d3e1a9c208863b0eb602440348baf019e1cdc41287690e6620d43c383670dde097c51f809b05ce19ec84682f9050a2d9c140832703fa0912173c69f0d4e104431d80c105cd28fe20886ef22fe18ac1c98b8085cf18ac1738bfc9403365c692825f085243e46c9475b838a30345ac4367831205f4060800d0dde35b41b389351aca445c26087890eb634fa3c4c2d70f1124d644e8d1d0d4e1a7c37886ef082218ac31d8bfb170228ec12e893504d2194c1358d691502428415949359a7e0b5c8644367831205f46b68367076b10cc6b2436782fa35740e2809100d20b340678737104a1eac0c483b523860d9a1dacd6d11f6130c522436786ce34fa0c4c4b1099a05f406086f10d120ed444e81890cfa28fc046c25f011906260c4817d076a2274520912f012205ec00680691a3a24d406781c721fa45346ba4935801a01a437787350e6e20dc41287b50ed224d469f809b05ae0a0c1d890c903fa0c9c12e8244926b40b46b480c10122118c1e3842d1ac10ed6266817d0de21a240c480c10122003403486ef171a2ffc1da91c321c628040e280cf0e6e20943a4867d0dfa2e1438f83691aa617621dacbff171a13340be86f10d1203040068d87076a07140e1893516b10ed65d78b8d099a05f437886890312030404880690dde0ed46928a010cfa428c12f809b0c4a42345168285220d0ed65d7809100d2033c39b88250e921ccc41a8787171a13340be86f10d12062406086ef0cfa1bf45c2838b05f2097c1da8d3a97ff2e34266817d0de21a240c480c117fe470c6e48a019b2e351433e902d140137268e184cd02fa1bc43448189018237242648da69b931bbc6a6867d06d22e125ffcb8d099a05f437886890182361c2648b59018213340be86f10d122e346c3902d175e03ac06f809100d21bbc6e48d251b3219f412f8bff211a194c142827f1a89372606084cd02fa1bc43448d87099203ac06f86ef1b920a0c13f81fd050a341c0488069019e1cdc41287690182097c8478245064e2d9a6e4c1890182369a6c3c6a70d3e18ec8514b8d899a05f437886890312030404880691aba35946c381c5059a026c4d380cf1a3a1cdc4128749171a420c00685d90ac214f42a79246971b05f42649082926b447465f4189899a05f406086a70d3e1bc420886890312227431d90a318de347431582e78cce2fea0c4c4cd02fa1bc434481890182003403482e72386361c49a8b590bb2175433e90a30a7a176c5c6493585ce470c87180c102fa133437886891b0e06240488069019e1ccc39a8835106e1f0c3da8dc91a8a19f4661893509ae48dc6cc4dc985ce) (q (ReplayFast.packedGroup 6 0x1ccc39a8737106a20dc412871b0e0a1d243b48461125626e66598c8922f648c2495c6ef013200340ce811b021e42440348205003a01046478c7f04be0cb484944618dde0264006819d0236424469f8c8b196a118468c47f9a3fe401c69f475b8eb601a46458cb50ecb010491a446182de2562197c3b303f10ca60468199001a01a4377832919c2466c04c819d21ba00dc08d8c9702de0cbc04982c70ca6366423884a9097e131c3ad8da30396422a197c32904da0b3c6a24329801a1bcc37884610652470c168876512561c0c266809d08da11c48a0917286531184046800d0dde0ca4197809d205a11c4672803703390cbe1948baf08c202340cc800d00d21bbc1978099212242ec0ce8765033e043c08d82cf0ff2176429e89b90ca634bc6d98cc9193e153c196804102de370c0ac8745106a1cfc09b851d085a36a24dcd0911a9e32d40e4874a8ff30b3c046817f0e961ed637e8a308e971bbc04c800d033a046c0879091011a06640348095096e194c68c8c8b196a05bc19681550e96204c39c80cf01e2141e86c8c62865f02340068ce50e0601dc04d82cf22064392194cbaf08c2023400680690dde1ed42ec853d1372114c04e846d08e211cc01c803707860f3c83e8ce319ae457402284bb083a1e9c3d487af106a20dc3f6879f0e0a1db41f783ed136202340cc85fd00d243dc66c8205225a463400e825d065e0ca428387f89373118400687b50bb214f42ea8411175e1a7c35489b9212236c24dcc41121fe02340348cd719ce1c0c31583c9236e107466a87af03fe09743f6876d048d1ed6230808d001a1ed404e8471006e41f487247b588c202340cc800d0f6a1d9416791fd243d1d9637787648e0702349114461811a066400680eb08c2203c0bf870323860b344dc8b2d0ca628046d984c11b8126e607580e5238624ac84886ef01be00340ce8035021e203c25486ab0d3e10448d58327069a26e4882875b1b9633346a88545012646024dcc0eb09961a1c800492b811a06640068ce9220a2a32381c08d08c2203c0bf80eb01be066400686ef175e1c0c4959091033a00d4087811b05062cb432989b9140340b48828db693730ed43ad84c11b6524ae67484c119c9203e07580df011a066400686ef0986131c6748dc1033a194c01a82831aa11c0e23080eb001a1c0c8828c728e0702340bf8baf01d6037c0cc800d0dde1c0c848819d006a043c08d8283076a03c490f865321b231d2381c4a901d6037c04681990dde335c6738a8d012a46dc84b828319aa31640fe80f11b1d118625480eb01ca037c046800d00d21bbc07c880f08c205fc4dc91c3059a24ac848819d006a043c08d82531402114c8168703198e3274049816f019e46ac39b8327221128062668423099526e6046880f08c205fc5d789b888c303ac07280df011a06640069103098e11843298db2937303e425480eb01be003403486ef125642440ce8035021e046c14183b508a640b43818d2b198e3274049832d02de442a1dac4a9011a066403483b50126033c39b88250e92194c6978cc91262327a1dac4a901d6037c0348079076a346465a8095065a033c887918a925703e425480eb01be02340cc80690dde33948168a8d19ce46dc84b827f012a335462c8285019e010c23b914b014d203e07580e501be02340cc800d0dde203c848819d006a046c14182cd0cee094c312892b098e265407c84a901d6037c03480c1076a269e6648c9f012601040b7908a92571aac34f880f212219dc07286ef01be00340ce8035082203ac8d5834d05060b3401b80f9099a12a4046806902fe132c2378473245a024c0678733106a1f0c26b867b200119de37780eb01be00340ce80350506046c0879091011a066449584c70cee26560e48cc9126b194c65a4677859a02340cc867711fe18ac8c24931865a462233bc0f9095203ac06f8069018234bc1da8cc90cee327a495d0910dde03ac06f800d033a00d4141811b021e03e437e808d02fe0b340348d551a76334c654867781260814196816f0ced23fe3158d18901f02340cc880f238623fa407c08d059a03e4254819919ae18ac40788ff951a23ee26390e4901f023403491b7212e335462c825d22851ed604690e48f131514918477b859234623b2c099033a00a462e475b811a003407880f918f2436467447558a8a48c46514715882a119e863871a84db023400686ef19c2351404c826c88c3023400686ef19ca09b46a643b5811a00343778ce71a9e09b6892819c82ff07240e68cd3212233b2060c069012a1c54926408d8182023407b80f902fe09b46b68935076909b685e817f811a03e407b846708c20034060808d01ee03c407c817f0eaa0b44882826d1b32194c51e80c1011a118413680f9001a1d5416880f701e205fc8828d990ca601fc4dc475588c20034060808d01ee03c407c817f04da31b48508d990ca61c7c00680c1011a03dc07880f9086605fa38fcd250d4e1a7c31d8d970c562fea136c6ef018209b4230c08d01ee03e42308467946623ea230c08d01e203e44ca825908c2470c90f4461811a03c423380f9132a003406080f702fe118438f843323e51c7e353869f082218ac31d892b1b41118600680c1011a03dc07880f902fe1a9c34f84c10c7647cc3158bfb0cce1394637417f8d4e1a7c3778d6d1b3a203c1b486fd1706) (ReplayFast.packedGroup 6 0x324136808d001a01a43778cd719b6097c381809b046e0b5c1418285075a0ec40fe90de872b09b423084d907291186230826c872b0e5404e800d0dde141c0ce803708e203ac2364507872a0ca4816826d011a01a4353869f19ae339466d825f057a18ec25d862b19fa2234383446188c242f4500439584da0e5426cc89d217a09b21cac26d0d561a7c1ca8461212228043cd91e907720d3a230c0f704da02348dd439584da0e5415c84612122458a230c6ef04da003415c83ad011a335c15e919319b50e561ca808d0cea06621cac39504da11b416b8461012602546a74461811a0664194826d072a11b416b83b500d2033c39988350e36118432992551a5d11b6848916304d90e56194808d19b6339c66b84b704be0234673809504da1c1c381432984da023400686ab0d3e1bbc16983ad07620ee48cc834e84db023400680690dde0ca41ca8ce11aba466c04c9091033a280401a8037021e046c2368d99205a11c42378d9701d612a425f84c708e609b414190e31b46024c0e58749019d11b60468395033211b469291c322ad11b604a808d072a466c67086ef013200340ce811b192e05bc85d819f0652280486e8d5d12b21c7441b872908da072c6d18c0d21b231b423b80a488db0ca41ca8d5d011a466c67086ef013200340ce811b192e05bc50089590e3620d43a28733057a02540878069019e055c25484b50a7a17646d14395865202340068069072a027481684d900ea470c3fc8507017e032c0bf84c70bb2175469b846d145e14f41e184732122336c67285ef082a33a43d3856d1b79141e816809d08a6023400686ef0a0e33940ce803708e2131c3da4507813a003403486ef0e2a19dc0ce8a01006e043c08d847108de12a425f84c708e6420c3a480cf0126023c283474980d21ccc39b8835104a1f0c3a48dbd199a1d546e54677811a00340348cdb195643dc07b84bb019e1cdc41287ab0cee34dc1e184150a7a15142ec8cec8e2b023400680692122336c87b80f70976033c39b88250f5619dc69b80370786489233bc08d11f513661ca902d06520234006806909b202fc065817f098e176469b8a2f0a7a0f0c1e7909119c6336c6728cd7008a097c38a808489b30ca43878395205a0274229808d001a1bbc26c911719ca34ac07b9091033a097c08d8a3089b30ca41ca809d001a1bbc26c819d006e11c433b84bf098e31ca26cc70f08a602340348cdb19ae457425d80f704be471c3888013048d0e560468199072a470c3819091132a0e548e187030dde0264006819d02360ca45009091011a0664166806909b2332464f8d4f008205bc049874b0cea033a3a5c069107d13661ca91c30e061bbc04c800d033a046c1948a0121220b34034809509b212dc06744d9811a06648e1893500d21ccc41a871b0ca61d946454395872a0ca4046800d0de61bc43778baf09b20264848819d02361d2c0e4817f1972331c66484c90bb23fd486c854f0d1233342518c5719a219f423b91b113351d2e1948395175e13643778099001a067408d8a0121221d2c51991168e972ebc194839509b24244355869f06a61d2c25b9127050a02543778099001a067408d810f2176067c500909100d2033c3998737106a2094393871b0e921d6c3b490d719663224051816f18c202041508a828ed3025403480cf0e6e20943b48733106a1e1c3938285011a066412f82f5211e19945b38a2d0492115c00381ff065a029c65782a118ad1d6e0348cb9191e24c468e44d9811a00343818cdb19ce339466b8095096e13640e4817f229a32aa26cc25f01ee026c046819900d21bbc06787330e6e20d4412871b0f0e1da426c8cab065a24b4122866503fa290226cc25f01ee026c046800d0dde136401a811905020a0c640828501ae256417a82f302ea19f41d98ceb22ea33a226cc00d00ee01a40b28327213209121cac329011a06641ca91c30e06424450089950e061bbc04c800d033a046c84882cd082243fc03484d90eb6269c6a7475b801a4244208869f0d5244641668069012a033c39988350e3602340cc90910dde0264006819d0236130c329875a89b31c0c3778099001a067408d810f2122104487f808d033201a426c8095019e1cdc4128749126a194c0348c8b0f12355226cc0691a9e332464f8dc5012605bc2a28a42876b35a43298d3e872b1044194808d175e0e5484883b502fe28bc33b880e876b0ca45d783950dde0264006819d0236043c01a869f2122280420886a9076a44645d78329072a02648488a010dde00340ce8035021e046c1da841121fe01a449280cf0e6e20943a489b906522ebc1ca9091124a1bbc04c800d033a043c500841121fe136441d9127050a24aa492c6a90d3e10442b786a70c7602546648dc522c21514492492b84be104434f86a70c7601a4847908d0c56451c1c3892c907735a48f58cb9107602548c044d9872a02648488a010dde00340ce8035021e046c1da841121fe01a4495921f1ad2024c1029161247d0ed637780eb05060ed21cac4110d3e1a9c31d90ff011a1bc43818ce719ae18ac26c817f1fea1a241ca8b8889b302540468cdb01ee13648724a31998e28c464e4a339a5e332464f825f14630cb40b790aa945f0234006869f0d5244640bf4a01801a4364922492b879212cc04a870f0dde0264006819d0236043c8488069019e))))) (q (q (q (ReplayFast.packedGroup 6 0x414038850683333fd438781c501220ecc25b83b50e3e1ce4038819923720414038809b0de21bbc2364739813600343778c2b21ce312403680cf0cfa2a143998285106a0a043c3820d22fa0be21dac70f0de23fd434486ef076a18a48dc82b10e7234646788d3306d20a1c33e8a668e733fd431491b900e212dc1d981c501220664036870b210e31e4687825b0e9118a600686ef185e31241b48653232d0ed616d86f11fea1a240ea800d0d4e1a7c3778c33076a4714038810512062e2c076862908b3132431d417d82fa487212cc10500e2026c37791b90e72022a0bec08d02fa096404d86f10dde116407180d70e0e46e4236c2b708da0a023a4c29301e6423a38fc09b001a1bbc619810523721c7c39cc02500a226f4140471f801a4024619417d82fa09662b6870682fb023412c817d245909660068c331a7e1c7c12c445981361bc437790cb04fd062638786ab0d3e1bbc1da8d1d1a7e47144808b6f0dfa0e343b0916f1aea20dc1a98767229a46346b2417d86d2023438781c501221bc437782b3031205f414580f314c6226c53285a308b234ec067820523c5062600686ef1ff2062460b471f86d2042c7fa800d0de21bbc3548c331aea168c47e91b9056233e4531828f18ce014405d90b50882112c83a8c8f1ac235c428e8b7a8cef1ce40674675895645e212cc2590adb014403890b284b31bcc37886ef0566128c12c836902fa15b46b68dcb0516168c531417d8de20acc3778c6718f6168c0be8a628adb1bbc23b8a6116e60a2c2d18d7484b31bc41598d3f18c635546a885a308ee29ac0bed1b90e150236046817d13da33820bec00d02fa096421d8c3a88e3015481a425982fa003412c843b1889096604681d504b1118632991e484b31aac34f825906a605f4208808d0382039c06d86ef08e246dc84b827f050a15b4048843b08c111c690f83690cea11c22b6c4350e0d096604681df02fa10ec383417d8122023489990ff02fa36646928d9723220f2431581d1197e04542b686531a8a09648db8d010092007438288370f5244ac90c456d8e3e168c0ea8da282fb1a7c04686a70c76039c06d86ab0dde19dc04681d50ada023406a80e701c2036c377817d0e0e48b423682828cef34bc8b0867706a633241968b3916be0da41c586671a9e2d2c6ac8b608cef077c90e456d83a20236046800d0ada308a046c08d001a15b461d408d81221bbc046809b059e0a0c015827f050a425c8db81c50cee1c542b6800d08c2311238ac10d098203b22b6c08d01361bbc167856d0505118600684b7185601b423046778122071487f91330dde023404d82cf050600ac13f8285212e46dc38a87450ada19da3a2c10d0e77130c07647158dde023404d82cf05061c1c2b6c1070ad91c1e00686fd18a11c0e2a28bb88cef00342308c448adb00ac236c025011511860068c2b1892309c60b82c9009211dc07a826da39e029a046c6a70d3e1bbc04684d9038a070c5ac8d991a4a351465f914d0ca618ec6cb871f0c56060c5c3408d801a09b426c846108da01dc0468c3b1af2041c1df85078a0e07c2046c6ab0d3e0d4c04686ef06d215b46978cc900da081408a832d16761bf43398dc5049613242ec876d0a7a1fb43a6815c8adb1aac34f835306d215b4377870306d21bbc1968935197a45bc33b46759b4e168c906832d1a7515b61b484718dde463a236c46109b21a7c00686a70dde18ec2368c3b1b3234946cb8071020e18ac329856d0e3d11b634f86a70c76118426c86ab04da0d4c377836908da34bc6649161065a2ce2236c46109b21aac34f826d06a605f423884c308d911c634f86a9223111b61b4846d0dde19d42388b328ceb1a7c353863b0dde19d4381c65322de348433bc3bf16dd19d6377832d198e24d48b444718de61bc43778b3b08ae2cbc223849c88db00343778c2b23ee307a0bec3690d561a7c1a986a90ade05f42d1847088c31364355869f04da0d4c046800d185e35146a78d19196a0cb425b8461243e13242ec853d0c8610d40068c2f0de61bc46a880f518c611b4217849c88db014404b8107017206dc8da44618d4e1a7c3778d4d0c7623fc1b28b3882fb1bbc0be8b3316fa0efc4c88153197909b613684d908da01cc23083298652404a230c0730d561a7c230456d970e06044ff8507a28a022a26cca8d00f911c632991be88db0034353869f0dde30ac61d8c4506d2194c5c18ff9229a18ec8b48c4288c30efc1a58395941e0592194d14520fd0b9e0398a0f02cd09b6039808d21ee00346178d4f1a3201b425b82e704da0ca46a742e7801a30bc6a784b71a3201b4039808d05ce09b6067922d1fea09b46a84329896e34640368737104a1eac916914d0bb2353429e83c911fe1072173c4b71a3201b439b88250f561cec5ef83c911fe105a136c0f518c6066602890b2811b023416282c31a4902363bd8d44801b003426c826c801b09b400686ef033202740469091033a00dc23880eb22c502360cc809d06520e5405f80c904da023400686ef19ae336c2308cd905ae0eb41d8828307660c9c01c82e708e11186194808d19b6335c12f8199205a33942298395019602fc064806922ba1c44896419984da003437784610132067401a91210dde118404c800d033a008c01a832904da02340cc83b521b24334063822d0e1511861948395017e) (q (ReplayFast.packedGroup 6 0x912053c08f014d09be049826e830f02440c3418b8122062a20cc06f0831105e03784168147023c051445f812a117a20ac06f08291076037841c883701bc20d424b80da092a123c06d048d0926036824882bb01ac0ae415780d6055a0acc06b02b1056e035815a82ab01ac0aa445d812a1172052c08f014909ce0498272901301cc88a47fd905a208a3fbc82d0ff91d7e41c875e8e13209438447db904a1f6a3a1c8250e851ece41a91ec8e0320d4380479d906a1eca3c2c79d0f091fd63fb87f48fcf1fdc3f347d38fee1f4a3e0c7f70f81200e40e88088f7f20743df47ff903a1ffa349c83d0d251fbe41e88028f331e6440b47ed8f321fba3e4c7990f911e963cc87a48fd71fb440a47dd90261faa3d0c8130fb91c1641b87048ec720dc3d04713906e1d8a349c81f0d250076389801c8e1b1c3400e47098e120072382c70500391c06380801c8ff30da40e282c5072d115603684548f77045403590da8f7301d48d547b58da641ca3d5c09b20851e9e04d90448f37017c81740bb812e02ea128c07504a111ae04e846a88df0274237425580ea0952129c07504a5095e03a82568507026c141427b813609ea13ec09b04f909fe04d827e8503026c14043718dde0dc229ac6b90a690596039816482d701cc0b5416d80e605b205cc097017102de04b80b6817b025c05e416980e605a20b3c07302cd188e35b86228a771ae429d45378d7214da299c6b90a6514e635c85388ddb1ad437643778dde0dda1b9c6ef06e50dbe377836e8f2f02647ec41978132065a0cac0990329066e04c819a8663114c1984259813609620bfc1c502fd1e4e0068a8e8f1301d47ea4787801a31423c0c00d18991dfe0068c488ef70034622476d801a310a3b4c00d18651d960068c2e8ec30034615475b801a307a3acc00d18351d560068c168ea70034611474b801a30ea3a4c1d10e7b01cc857473980e646a239ac66105610e5603981d107291ca6028807321651c2e330849c8e0f17bc80844618122118233ac1d50bda07ca283c5ed03e9109e03b842689b314b40a44461831609cc3bf8758876b1fb43cb4331a17a022a194c7990f750676275849c819f20d43a9408d811e03cc14980490145022e045808d0132003437781cf033a00a4011907f188a30ec04a81cf217606ac0cf90d9212200346198c1f230e305c60d82bf00d60724023832901461ca441b87350cea033c62484b51fea3142194c00d050a0a2c8938c2e8117022c1688075011a424404c86ab0d3e1bbc0e78109033a00d48d58253069a0efc138c6450621022e04680990dde073c0ce80350116096637789b08117023484886ab0d3e0d4c3778099039e0674011802901160cc20bec00d186d022e084808b001a31143298c2e811b02348e184d904b202340be8d5d001a30ec08291c31a8a366403a86f30de246e40458d010562014c028914500ae0a1c64b8c6d04e2364a0bec00d187604148e180750de205f212cc461011a01d4355869f0a0e09643838329069a0ed2383c1050de6022c8a281f503e20d842cf81d5089a17da12cc507020a11841b4808d238609643fc81c500ea1bc437783b3078246e404582b1004a014c02891450e0e0c9c9038793106e1d846b48c9f18ea1c2c0d089c88e0f01d41ae864704a918a603a81d1067a0592283c259011a470c0068c33188a1bc43838ff50d1218a2230c08d2386096403a800d185e04146a78d3f0de61bc48dc808b0562014c028914500ae322c631870b1a9209c625281a108f2272a12cc08d238601d4378810921c61ce4138817d8e3e05f412c43b588c2360a12cc10905a201d41868507004a0962138c36905a207148e190f700ea00343778c450e0e194c0ea8ff512061d84881883718861cd440883c9076a003462480f5182e1bbc3298903096e042416880750de61a5c354870f06120c44142867b04e219e43c086250fda094c3dc80250072117c2398475017230fc0db864b088614d42074739821202348e18075001a30bc84e808d001a470c617871f02120b443788739011a470c1df8d428e730ad4184473783a203b2399c039081d1c7e03a805520fd1c3e00683bf186d141e08490f488db082c11943b58dde43fc0678653120109663228252833310942b5417da13a0ad2046c08d09b2003412c8c22811b0234378809102fa36646928d5d22ce06640ea8ff5181a1a2407d867d076a3494353869f038632fc8a6863b1b2e428c315818317110ed60068c3b2372340412d82bd00da423414382591a8906666928da30b4635740068c3b2372340412d82591aba34043788d4505620a1c50541898b9e077c2b5417d8122023400681c50e1e05f40ea8ff5031231146978d691b8201b425880fb0cfa033c39988350f0e1f0c0cc8105240607e20cccd69001a31141d982f92372096c6854189811a05f40ea8ff50332062438f84b70de21a2438781c501220034377846d076a30ac8ad8d33020a19f40fc85db09b61f243cc873d0cea0e2c48243b581220714046870f02fa3fd437886890332075425b81890e3e11b41da806d096e3fd400686ab0d3e1bbc8738c49019e19f439b88250f56141c1a98c1f065a0e2c59e4507801a01b425b81d5229a310c1e4912888db096439c4189811a05f40ea819908da0622230c6ef06d21182236cff50de21a240ea8629076b) (ReplayFast.packedGroup 6 0x25c04d82b3055e197c7fc48e38b3214ca467c09701360c0c80948c98df20aca0ccc6d7033122d62d7858d193922be11188a18bfa185243dcf4f01ba034404e80970042026c01886b52012094482183bf077607b404588a1114e21ec67c822d113222d411188cf11b609ac46486fb0b7222bc46184571d3a0a4c7cc48c99192037c068809b0cba195c45784fd11c613441748f9a916b026c45a4cf987760efc04d8cf9004200c4817865f046522d674788b506d23d5470f825f1ec522d67ae8f09065a3d42438c87110a604c445a504390e20df445343338d9e0cca818c6cf02a615dc098854920a614827a3c4570ca93a3e04b809b01323a3c7a3828b1e9140be04b809b20530efc157502797f60ad2809c65b0565401e15a8ff9804200c41194fd98b7e169a7eac03f240240cc4094f4f805e036c0b24f058da61bb2781c2d50426094a750c2d11b85372e02e80ba8433086410d86b29b931acc10d837499ab3f4c2bc85bd19a9371604982bb2339370e10582529b8317b42eb4dbd821a13f26dbc109077e0c226d9c4b7079218ac20e4db18c56106a6d4c17302b5369e080829d0175368e0ec836d0329368608481d301d9367634383bf061536660848d9783aa03b26c9c2cf0536363e106827a9b0f426c4134d838bfa3f9a6bfcfe50dc535860398d608c2f17f430b4d7988ee11d47394d699ad20d7a6bac717105d35a636981d31ad135c673d81731cc51f863f085a69ad335a40fc4d6d8da635a62ca8d6586ae1bb26b0c0770acd357608580ff1cf124b61dd892c9ab300fc6aac4770149354e2d1845c8f071e643c14d33822605bc6994d5180be05126a7c727014535360e181150309352616983089a8b40cc05149b9809a26e26a1c09b05ae03b269fc2d904a11d0628e92010e8204da24bc4970176196c27e4d3b8e0a1c72521c06b148534ce0e1818523ce055a697c0630c4208ca695c063007534963058d1d8db21aca68cc2bb04020a1c1374d1583ae04840b64d0f83b20db416b83a68f4f0db43d34d0b870a341e134836e9a030aac189c10101750c2e18980d7061533f60dc86fa99f30ac415991b9037606b415687530eca0da43a54cf587320c741b74cf1847e3dfa676c5fb0c2933ae28085730a4133a62b985c122da17843fa884499c716bc29941498d7a469a0a1c1490046050a670c3fd0a75336e34f86fa99ab1e443f885e099a70b5c1d74cd18fee201a666c7bf08fd33262df85e0998f20a48334cc38f9a1fec309868f0a3d32fe28087cd0a3d32e635b86fa98f702d463d4cb58db615ba659c6db069932be2868536995717042bc85e09953100c29d4ca38f9e147a64fc8030ca932762868534992f101c3114c8f8ae217da645c5bf0b5132263b187c4990b20a43724c8187c2184a303c6090c0e00ea63fc57f0a3e0f8463dc4a718f313342f14c7385fa4562637c6950df531b60f581e501d931ae2cc85f698cf0c0c3444c61841a09f262cc095011e313262bc0950126310a628c82b100d3136268847c98932ed4622c7e310561b92621c5fd0ca930fe28185aa98770b5c1b69148986f01b43d79137213e44fc00982469663025c5984c33804608b2617c05d017130ae51a8d37079e07ea613c05f0465308e61381c31845309e6138f0303963d3a613c1c9038a07347824c23838e071479c4c1fa2be1ea260dc0f901e203dc7504c17882e119c0424c0d8992073c2ac879703d6174239dc1d502161cea5ffc06b0a8a208c810815c97fb43a43934bfb8d6e08ca5efc045082e119c9004bb980a202e25d8c1210e712ebe33084a4974b03d4025847b014d2e360e883bd03f12e2e2f886fa9713010c0424b878c1e1aca5c1c109216a06dc02c82ab017205245c0c5b516fb1ae437d4b7b812e06fa5b9c5b70df52dbe2dc80ba96cf0f641eb86b296c31ec420a4b5f81260b148604b458b62127259ed0a7048d24161558904967707fc9048b33a14e0912597c10d24252cb62648426951f01cc0ee80ec951b00fc23d9201150b40cc0524a838f92136a540c1df02c9299e0ee82d307720cec1d3473780e61cda532c2c7227d298e32c86fa94c30da40e28184948b0eb4520c3af147f0c741ba4a3b8cb60ad2519c39d01d928c616981e10e8928be2c7850d20e928b61e28414941f006c20b4a0b88f60292500c157203e1c32340c6810df506f608181bd092a02e24ffc7b3244e1c6c3d8808513db002420a49c98d6a1bea4dec54502b926e628e81369363067c09f49a7879a109a4cdc02b045926561b183a6932314f43128426855b0ab437d4959a03208d249ad165010924c602a9008925b0c9c1ab492b878a105a492c3bb06ad241624b80ba92030d8c1d983a687a70f4c01d48ff83761bea1e8c3d307a21aca47ec05b055a126c05d48fb838e1eca44ec053201120fe0798049052620fa44dc16706a31b6c1a5434986921a941a8488da26a105a41fc08f223509b6047826c907b01b4516483b80da24b241cc0fb1b79030625980c0844b0af4112471180de1c4241bc093190920d607c84d488c70254231482d812a330a321c2c90c852096037918c904712d4895481f811e46ca40ec5b72061205e02f90288e2b01dc38a4815895a492a409c08f24ad20461619152901f017c116408580d20212040c0690101021e0348086830b02440c2424580da))) (q (ReplayFast.packedGroup 6 0x3d5e0788d45010139767ab825f1cb9453e26385d4a29b04843b5514b938a271c11189e2a29306bc0cb5147821207c40fc8309062222262d98888a287009c1e790f4a2830b44129513d80ba02da644c47b009603d425683c5191228b43d491370ec61f1c1f6858109a9322623d804b01ea15dc2bd83ed1912135289ac091022a070c85f4bd38aee15ec2be8bd2a1171afc2fd908b0dc543de31590f696df034c00f8b6f016d44ce2da8538a2631a6c34a856ea25f06b405c487d83fe21f22f5c5eb0ba144b611686229b8b08e48f08dc4a2570c9c687489384be224a88ec6b106a5445e24486faa097072c2a281569ef707b48884f0587020bca72ec25d1ec9266e00f899a9c8f024c102870494c716c45314e0b8d5a14e200ec7c9003933ae14980a68f9712643e54ce98d62305e352856e96771b04372493b840a20f248dc2c3229d23c612e8b3a9117361c1d548898cb61bea43ec25b2205215607180d306211a4e014801f0d720512198c3310ef5082672e84791bbd081e10482070d25213e3708693104d21363d69137203e44fc008815690931ab4350856a8faf0b2460247cb89361bea375c4990df5134e33080b5094d133e8d086e687cb006c0038c16848317ec309414d829a08f63278647047721a4431866510c905364278597029a08ec039884f0dd601d41a488c511720e1467488b084771674427414d909e167478282411c16193442786eb0b2e193c3238443223a2204478885509a6133c3e5893b0fae2134479823d047601cc03880671c06391c0a8814d07d60f9485f47d780e601c40a98e028f9701cc038910f1c0509067058f050c9a213c2b8806701f2445c323911d1102140442a87cb008a44a4424887d1112222c042904b07ca090438d87d70e021f340978cea91e33dec4484881923622023e5c5010a3e1f443e587ff0faa412c479887d11e2097467651178b2e213a782c84f0dd63c1403a80730052007c78a816f028a3b7a7e1c71b218e1052782c07500e238b272dcc1f0149393e119865f0df5213e326885110ee3c6472d884f00ea007c0158e4f04663c147ad83bf04c23df2782c25d04be0efc7b44e5b909e038406980711cc23c140fc887720d201d40388e3300e6382400f802b0c9a08cc713825b1c860ee4728832d113d090e904871b04861eca427cf19109e1b4c7e1484fa0d2445c42786471cb63d6488e4f7b91ea08fc49f4f798a863c1a5efc3c517bd3d5e7ab82611ef13d6636988869c6301d40388e311eb209847bd493b91e208fc49d5129913e08fc468512784b6097472151259bce05c46fd512184be05d476751199c0205c46f651178052007c7e18887028a21447e6c07500e601c47e68dfd02ea3aea7e6c07500e205cc0b88de8926f01d40398071126d3f0e45c88510af6231249bce1711df05cc783488780ee01cc286856a909f191c427888711de160448dc91b047e23a2477c8ef047e24da443c8870b022202705ce0b01ca03842ea4e0ba2423f0c03b807500e6007c0158567224a23ac7058f431f2e3c641aa910f04ba448c7b94e0b9c163c627c7c76307d93c6607080d303f1382e03a80731c163c64892912106aa191c72dc84f0af621564778937047e221a427c84f222e2152705cfc3224a23ac890807700ea150c0b98f8f1c160d544278855047e4462705c077224a150c7e68fc311d605cc427807500ee3e3c071825f165e3e9a475c07700e601c47308e0b0a86396a442c88511d608fc3238922a24b01cc7e180770ace22e2891c64d046544867e18f0500e601dc2b380751f8a3eec7998f8b0a861bb436886d5223b248c475823f11093c1607280e11e09393e07280e100e6393c88e81731e0a3cca88ec0e501c23f14782cf050bad393e07280e100e23c142eb8e4ea237092c856815c9f87039407085970bae1bac2248fc2a233191c4315117847e218a88ac29b0611444684b8850a127424c44a510f909e22140a9887ca21b01d40388e2d1eee09847a94f6184be09747b04fa180ee01c4724825f1f41442600f802b0465441e8049105804a0942041c7210f5a020c20a5103857a20f2388c711048d43fe14190fd863a0dc287dc1d70aaa059a87cc1ff21ef0b2c12350f5828a04fc873c5b70a65033620b80cd048d439626a8935926a1f1a29bc027005a00cc01c8fd70a6d1ede255847508ba0fb43d187b6a1c718d46e150df81d203640fc50dd8916436e1e7846aa1b341c412850d7816e3fa405d418b8b46062a86ac1c3022a0572865c06b03964672864c3bb06dd431607f81ad016d430628990bb87ba1aca859c025027d42be161824aa14707240ae509d8b2617dc6b084f6a137059c1a950999306278c0988aeaa12f21b409888b0a127232c1118876a1233b4c76c85431d71423603a8253006203b2845c8290ff6184a843c6ef0df5421635f86e0a107143436d86b2a0ff167483a50738bfa184a829c1d31a8541163e08800a0871b6c2b2502f8b7e1692809c661016a0aca59ecf750ca63e12453cb3d0109226644c88a69e7b088c30c4e8b8b2e3c12743cf3d1d1611d47434f3d88ee11e479e4f9b85861eca651c3e119453e6601882509ec71654782489986f622627aec7d30a3d3d5604b802f004202640a281be9ea316e42514f4f87ce147a43dc87b06b93a3e04b8021013600c411982b499f3) (q (ReplayFast.packedGroup 6 0x1a842b25275962a48c4585527383ae49c60908196a4df0e34551526d8c82494a924d25b054240b42299248a4cb27ac1c08ad0a4c70ebc1b8524984d249242d886ef0df61a549248fe324c6497c7f18667161627a458e85030bfa1954403880b0f9e1f9c61f85a5034617142908aff0ae21592931cb291612279c57786bd0a06498c37088290f9a1e4493252638ae215d42b28afca493492492f926324d7199c58a52638cce498a934c655100e499e4159066a4cb30fc0d18520a4c72c2c58e8c9f993e493a860d0c11a6d49861c2817b06e1497e3338af0a34b19b48d2525d87022b1292dc2a124b3191c92bc39d24a549568048450a4a72c9c928c66d16410e7633391c085430e7415052458dc2140c922524f8a0640ba925cac515822b1c9188ad0a4932bbc923cb0916262ca4918c503205e1af4918523d80760c9428a86b2873b03a406c839d03e1416e281905b187d48de5848b131652140c2bf902f20b7416c28f4cd18bfa33443094be78b8a2f9a66ac06304650a861ce8d3707ba0f3c91e82a1053a0c1414d92370c46193c69b83db005a40b4134809d08a6492466a42a19a6e0f3c1ee86ef248e1adc31182a12496120c344524b8d02129a923c2771a6e009c1199246a49309d4076905303a2305c1b85247856e121c3445245a0b240ba66ad1fd23e646ec628838113be27ac66a89dca48703ec920523f8b7e222a91ecd37006e48b291dc131234d48e60138232a46f13bc6155235987e48c682c86e2993f17f464f87e4873b09d404e8303245634dc0168037079e48b41ce922f0906319a917c6ef0df6129c34e84f314660dc21cec30324561bbc04e80ad091a03b437d839d0d3a0dc2916c1cf032d48ae2708688a4530b5c636522586020ada911caad06f22b02910c0e703f1487e27584d28fe71fcc3734cd199a219526c3cd870dc948762e085e0a4371f4c4189066a43313a490bc59f0bed48561ff8622a42727a41c08acea41b45b457e520b8456188a904cca70dfa3252903c1cf03e147fe0e780eca3fb27841c08ac6a3f30b3c18851f7959247d61c089e2a3e7276c1c08ac0a3df279c8f6c381159947ae10982d5050547a6219863b0ca1479655d837d13d126762bc899ca3c7100425351df95660df44f051c593b60df455651c18ce62c8a8dfcab506fa278a8d5d1b7235546ee2bf8573160146de1c0837913a946d61ac8d88a3672ae48d8c37d13cd46b64f5837d157931465688acd1592419c2fe8c510ca946ae4eb837d155146a62bf85811315468e0e781f2a343458c37d50e581f2439286bc6ef21ad2d7e0e28b5e8273013409c50278dea409a041c0f901051ede1e387b697ff072c5ff519b896220e2060c0f90181089607b8224a293073c8a44b8d82122e32675c04919d5391e0368e46a20f0b44883418b838e062a841c6b92105125e08184969b6312ec6d84a0b81ea282a6d0c2d31b4140c628090309b8307546e05187821a47d2546c0f5151920de162883688c712dc231482d896620b2412c2c71049208e0378822903f00fc40f48e38b5e238a8aec215230d4556031915ca1f712ac8aa501783b6453a673c1db032d134e2dc84d299cb07440b34cd9824243ea66bc38d20c524160818904902703c4409400d801a405a470c091012a339c8168ce5012633648e18cd70d4e1a7c47051998dde066c01b90b901d234dc0ec808aa2c7038c039802d01ca34dc03a916301152ee60ed8bb89eb316447ac519383b61e5a0dec0590379390624782a51c813fc632d8659232603647f851938cb228d2720ce41232602ea8cbc3cf0a71464e012802704fa03ac23551918c0619528c6c62b0e213fc605d802708dd3d9e37c8c6a9c83035c06c827d007211aa62ccc591c46097c7b34c5984b6097472048e18c5618ec46948c789a2177a456c6a506dd203641586e28b5b082c12845a9863a0d2a23ec6f90a661a8c3764299901a238414c8095011e16b445685a90fca1efc23e45a991823164463918d1166166437c8091012a16ac2d484ff0a1216ec6719161117617dc214c4291fe2463e82187488b5b316446388c1231a22cc2cc86f90122025432e907509d2233446c84ff0bee315c2dd880b0fce16b28c6c091012a30fc3f28803231a024404a8c3f0fca1efc40688e10532023c23ec67d08f931664608091012a31643f28c8a98b3203447087bf100631648c6c8ad0cba31164668c5711b121e66228fd2901b1be40488095011e196432b88d9115a233462b880b0f821f9c23f83e107ce22cc8c688c7118216ac7e984ff11761e162c785328533023c049918f11c2196c32b889711b2233462b880d0f0a0a641118878a31b024404a83e107ce22cc2cc918d0a65463e33388d8a31b13fc2d588c099db088c676518b85a2095a3b8c22304cb099467687fb0ee104e628e8138a31300d40118232a30f0cd412a5185841609526bac67f1aea1b9a8c1c0f70e2145fe358834e9ad30eec6b4517b877e451a8bcc3c508311c461f28710a15f0814857517586f225da8b7c05f028d45a61f38616a2cf0e0c52f51618b5e14d27abc03f1ead41e62ac9078977304a483d49d183fe0b2412240fd81fa2ee24e6c0532009272e4e589d107ce27328aec29b0c42456e1068230a2b31acc1e891578c1a00ea8aac3c708ea11728a9cc6d0b96059a3d5c2130f55) (ReplayFast.packedGroup 6 0x1f343c88feb0a42169461f81130b8a171c0c287570eba44dc3e4841d20120d847248fb701f2136a647cb0513be17f42d98c8f25c945a62d884ef238a48aa7f5c6030a061e444028821187e4b748c847f7a2d22b1a0a4c64b101605243fb921e8ffb0f9c66147f788a63fac58f8b0d162e327c2fe8503249e16fc13487e30fce33d44228aa720c61b241c287f70ff93fae816845325ce4ba497692ef13c229547f585b9210e1a5497585710aea159457b52ef8a0617f435e924f0b7e1f8c3f287e70ffa200c42283151886342c83552ed9606294c2bf92eb8bfa419c41487fb100a18541468c42a5d3114c96052e78d7a114c96085fd256648c452a8a2125c3088c7f352b396062b5c2bf92b2a5832c149188b0ea4970f9c922d2c10fa2147a90fc14908a631fc9259169246246ee1bf8a5ea2d30dfc52a4c7f958a22b61bf8a528c2f291482841498c2e0c0c9558a352456052480947f7862a0dba30bc453115a48ac0a48c7f016a2c7c5868b17056a493c10f87e30fee185c1f0921e98ff1af4229922b029202d415a821f22d231fc6c18b0ea2d3360c58248ada05a114c51a846f01d60f6c9228b1f15c62c3458b8503193e45a41348571115a46ea922d245161e2b64581850322d2160c4c052458d7a15fc97085fd248a4b969598ad6a5c315fc35e9245160945a61f3851f0fa21ffc3df880322d211fc621821f013e09a415a480ba5c2202c95e52e389de28d2970c80b033e48ac51a84bf18ce47ba931c6a524c54b7613492dca4bb03fc05b480b833e202c92e922b07064b1a96ec17b062a0dd292ec19f146a11bc07580e9097e4aac01c803718ce09f40cb83bd06e5202e0cf92dd25c2067c2298a3508de03ac06c80e9006e009c1e780b9028e202c1348a409017067c621880b24ba0e043f38c3f157e068c0d283e71ce529060cb8a40a5c348ac40352df8ce62c1c9278b10a5bb067c32591f6948329041b952db949e0e0c4ed5107820e441a96cc26918851f061f387c0a5af19641c189d8a5ab0dfc55f52d387062792968c38313c5485e37c9216a203196c88052cf8446286a966c31d0db20d3a965c37f15994b261bf8a56a58f191488052c58ce62c92961c6d7084a15924ebc9c706fe275a960c7ff20e54ae62668688a08b27644f183e70bfa33443098291208942ee1ed90baa42f13d490b512d8072009c896480787024ae23e0c80710161fdc3e09169052e11fa95fc31d07320dc295ec38314b54aee1bf8a5aa5730e0c5254c6f98de18ea896c3dd079e44b260bc05b017122b68218c170aca0ebc4565267a4ce210295bc67315954ad608180b8a5670f9c958c613255f3f948335045a08a11fa956c9d907022afa955c4bf0d114aa63228aeca54f12fc23552a58c8a2b72946c3e7207533464ec89e307ce3342941c6ef063a3492915c64b029248ac946848d05660ad417e91892506290407481d91a6e40e491c4a41832e2902941c36f06e60c8c9418232a51b0524915908725461a741ba928d03e1416682c8c3e982f4a940ec81dd182e0dd2952c36f06e61a940eb856ea547073c0e98372a4571bbc18182b1056648ac24682ad1a6e1a7401b837525430dbc0ec8196a53f123437d529d8c82234a946c0d5251912062da8481097e14cc2878d36a5370efc804817ca31f463c2b352998dae18ea94bc5b5252b1ae48435293813a3f5c2998535079e04ec01d52919a6e12fc2535197813a00ec09f9196a51f03a41d7528d832e0364943c0371a6d2f6e2e08bdaa507008c013819701d234da150c11b027d052615085b9016a05247f0927d20f606fc6a88145056e0094940c2cf050549f601a8037050603ac69b4fe181ce03a47f0526983b20eb291acd5120f606fa0a4c149054148be01692809087140c94147cf86c233ea279c6671655052693e826908a613cc0a48843245e1f3c92f522f8caa17f4558c6671639210e3338b0a8f9f140c05a85b908a6201c40587cf0fce30fc0bd81bf025a14941f084d3097e4a1a0a4c6ef016a16e42298b0915de272459486bd029205ec91a4149837e04b40a4898689e709dc13a86ef0b7209a422989c9156248bc5758ae711622bcc2fe84f30caa2b04403880b10061fdc3f3884324d22ba427784d325170f8483952698b7e322c8358cd702f60e1487f8a96a45f16e491785b90dde272405a845324d2327c63f8b0f0bfa195440587e7187e05ec0df812d0292260264fcb1f193e2c5a934c5b90dde27242298b05161a2c0c2fe857f24d14a260e9837095632c245588aeea50f34dc0df9285806e009c0a252838dca20a43e687910a4230fc096817b037d4a060728d36a4ff0f7469b527d8b7249ee3778cb898ff140c2dc924f0fc61e443e787f118fd49e61f084d295631bbc2dc845313922ac4917c4ef238b134c63dc4430bed2ac659485b9162648dc2bf924f07c21e443f88c7a89e702d42dc809d0606319c915848109e648bc0c780ec85430a8455891c523c9477e2d889c8a38b199c8d94ab1956246dc8d9826908a6192c8e291bf0bfa195440587e7187e49e40c091df13ad49e655491dfa49e319c27791de95632ac41be89dea4b71b4c2b252498fa620027f0c283007234da150c4530542496c9248fe124be2bba7f0cfe10cce49b293ac9e507022b2a92ed25d13bd3f8635b86ef16563f8493a52778d5a)))) (q (q (ReplayFast.packedGroup 6 0x280a30dc6b70dde16dc82886fb237604ec30d9237070a0dc41b7817b031e1eac90b81670d6619041b083490db9491e90f89810afa2bda906c4f3238a419c4138fdd241a199c8b68afea46f13cc91b921f0fed48de8e284f320ce209c7ee920d0cce48ae52e837f159d485e27f90511fd647142799217243f16142bc897ca3773fac2db85390d6246ec915817b243d48ae82c81bf004a07a405d521fa0a216dc29d853909fe15c47f59217a38a13cc833882910621e443fa9217243e48a626885e2a43f2b7c90f8ad6a37716dc29d85390d623fac828922902f613cc27f8571237548a694490c4a43f2ed47ef8ad4a42f2bfc5da8b0a89e713cc59451bba376331a8e2d26b162546ee3c891bb06fe2b3455f8fdf158946ee52d8a4d1fbe294a8cbc37106e6026c8964a7f92e215ec53f51698132026c1b9516781a2036c0fc515983224162896c323064a00ea5bdc09916f5440607580d9061943160df80ff03f1426e94884a48f0b14342db87849d2f1b5c74b48198a1a1e12406c80d1031415628685910a6541462db865724f516ae0bd85aaa07b1b5418e836f06e21eac0c7819121353fae35b86ef0cba3fa274bc6ef00760c8c8ac4cd1879e11ba31ec50d0c79177e37288310fea16fc2ef4617813a052435c922f19a216bc7db8ff1146a11bc07580e9007200dc01383db079e465c13e90550a7206ac30b4cd185223a5c1488feb146a12fc6688acb16262c242378027007248bc0a48fd38d7a16fc8f785b7252615c48cf4cd18522334474bc64f165133461488feb08de334458d8039146a03ac013823501b202ec52d8b1316122b7c1e783db0292027435e85bf1d2e1be429c85330ae2419c1c1882713ce3f7437f838520a13a5e35c90870b6e279c51380a104463a5a7b8c6591391342e95e89e698a31bbc7b84bdb8b7e2f6a148c64f05212a9e1c6916c8c7b164492d429182921ae4377809d245e0a442d78fb7146a11bc07580e9007200dc01383db079e415481e919685233fac23783dd07b600e451a80eb18a240b40a486b908a62c3458b85bf0ce62c9431e928305222c7c55386a50dae2c047e987e50fce200c4228c431a16418a828c1ab20a141b68dd8ad0a08b1b6430686b29d2717142df8bea98a33fac23783dd07b6009c01b8039146a12fc075922f205a052435c84531d263144565905504fa33d483685b72526421c2b890450c8a4bac8805045961e2c1454f89831fde19cc4159045163141b651a80eb08de00e425f8acb04fa33d41ee803701d240b40cb906d0ce64b4c52c4e939fd611bc1e783db007228d407480eb02921ae4377809d1d263fac2378027007248bc0a486b9218a16dc94985710ce6191435e8b11160e435e2df919ea18b11bc1ee83db006e00e451a80e901d640b40cb867324ea4a0c9318290a0db4164352863b05221eac16c8372a0b30dd41b882d704f941562d781ed232d411614886a510813a4e2d78e93207b14e40d586fb0cb609f430b4ff18cb6421a7f5c1491f6f196494b4f71863a420a749c0e91d252f962e28be49ecf459c4f54f5d9fca1b827a7c4f51ecd3a4e06c81f09aff018c02f8538908316fc3f188411916275e930906a829305244eb8aee99a3195c8964c9f8d6a1bbc18e86d50d65319e3398aec98a3195c51a846f097e319c8964acb8cb6319a545d03d20cd29066bf907290f315e443c49d7829219cc9544843a596296a405cf5d1001201e40389d6851b16e4836414982920a3490b8149051a196c40592bd1515202e22981490cb6196451a846f01d600e413e84bf0df20a342fb85711fe2195c37a83db10864b1c2fe80e9101607b496b83e72562459c822480b908617f40138037148231fc405819f0a064a0c7db8145075e1af40df836f02f60c5482a8c3e9087295c58f8b050d7a0dfc56481ed2132469c4c1428d8c9e0a32405c6730f832b2c1bf8a58851b052432c865708a60a3458d923707ce2b7a146c4530292196c7f886570cb211bc1e78027007208d4146429184a218ea146c80b05222c5c5718a5f161a327c2df83e7051a3dc2148c5fd10864acc9778ad907ce1f04621828d05223a4a421ca5525de294a405d2c1163d05263278cd118a2202c0a48cd110862a2e4f38a5b03da4b2a421c80b029233445848b291516114c35e850313ce2c6c2d985f70ae21b944218829016a1f347a78ade99a305242299246991f1bbc7f441498c9e05222e3c7df25bd05260a485c718a31adc628912d08de16c48434c518d6e2a2c84385b30b6228d423780eb01d24aac01b83dd079e319c520829b0c452a2e25f92e28b8f171c0a4880b205a114c66885b109de17dc2b88c5101d603649558a8b13d607b41844a8b9516323a628d22f013a34dc615802701fe435c86280b70d3a0dd4914837095171af4377868920ce20a437d8791100a3fac34e86950d3230fc0bd837506e209a43d583bd18a2310c31d837f151533462e381491016114c51a846f01b212fc01b80270176323c6688fb793d6392652f837f03da2b42668ccd10b6617dc0a28571037e419c0bd905899a341144e34c8f93be07b463f45c78292202c8b4902d08a628d423780eb01b203a425484bf006e009c1e18c6719a216cc2fb85710b8e2c7c5868ae30a06492a2e3c5db0cf6171c6474cd1948209a466845c78a061af41b190671052) (q (ReplayFast.packedGroup 6 0x14ec83c884f932e1142278c3df033a16cc37789c9062a198c278884e915b114c32a486781ae03541d7484f87be07942e347d186c20d3a278c1ab19c10c561ef819d0b3641b20f5c5c509e106761ef81ed1086485c0ce831d062a07ac42785fd06fe294c52385030fa1214e0a98f30909f485c0ce831d062a07ac56285030bfa2a4c3e8c6c3109d067642187e303d6485c0ce8a530fa229341ef8a530b6613bc35e86e50cb2140c41489d70f9a16ec3b982911fd506761bf81eb0fc6485c56287d1157e0f7c2d986bd0dca0674414480185a60eba3f1d2b3245513c6284904884370f8484541eb83d6086c1ef81ed07be0c74352859f1ac907ae0f584f08bff198c37d41eb8bfe07ac10dc7f720d907ae1ef81ed242e1f8c42183df1ec608bc36985950d6a13a41ef85b30dde17dc0f581e50b96430410d81ad093e0f8483988010fa61dcc63f421ba2ce0dc482c83750672086c8dd47e39ada0f7a2ffc5ff09e313c43f187f783da0f7a3f1caf3161a1f8c3e88b288fc729c41bf8b968fc34b3c52744f189e20f7a2ffc3df0bfe3922386c45b0f8917fe1ef81ed0bfe1c341ef8a7710a629dc35a928902f60f7c3f1903d070a1f8457e470d87be17fc38687f710a71b543f1c5030b6613a490c85bb03aa171c2ec817b035a131c2d3849f19461f8a3fbc3df0bfe1c3428186b52512063c2d984e9243217640d684c725ce4912386c6ef07be16cc7b8866714f117fe1ef81ed0bfd180606c85d88bff0f7c37785b31ee222b45d48667174d13c62d986ef25ae272226fc4f109be03b21f5c5b70a690f7e1f585ff07be2c3a2ffc3df0bfe0fac30083df07d617fc6c38b048c0316144c145ff87be0fac92c8b1e87d70fac58992c507d63a5c18e8a55153a1b0c97e43eb9d2e0c9419186b124b21fdc1f585b70bfe15c429a8533027a18042c283f310ca219c8964601928a250c90f45ff8fee4964594910d099d0fae3fb92c507d615fc57743eb9d2e4b143fb86bd062a067c1b188d911aa2bbc584910d0a06419c41488270f9a1e444108cc31fba14847ec85ff0c020fac8358113038a1c323fbc7f7258a3a5c19283230d4a1ac497788c30b0a214c98148c38fee4bbc9628e97064a0c8c35884cf0b6e16fc45f88c30b1e4c02977d2c525de15fc97b8a4ea5df4b1474b869d062a4bfc5298a4f25de199c22b92f2a5ff17f435e92af143e4bfc50d51d18226474297bc6bd25ed4c0e2db8571110e4c0629a8533027a487e1f9803a8fef3a5c30d831d258a1fdc90f919ea5ff140c4275157945e198a7f2c6d70d66182e30591569d2f3a5c5898e9714aa3f9435e92fda1ae288297dc5c513ad4be61fb85389fcb3a5c92c8b1692cf16142bc89669d2f4b147f28585130e4b147f285850afe15c48ac91671d2e487a97bd0d714353a5e4bd88510d7216dc2868c9d0a6604f41f986731d2e261297ac50313af20a441387911fba275c2d352f394ba4b7452652e18a6a37260d58dc8a55f088c97150d78bfa4b827f2cfe5258a361e35e90d68a3f1af46c3419d9582140c3e68791033a147a624c17b1891185695786149fcb4b145298b0912fe161450f82231fc94bc63228b06a4cf499c8b652ed88ae322a624c57918914bae2c78c9c8b4b115c420419d87c21964275819d093a16ec22985a4a58b496459492590cce2cac32292c4a5d32e8426a52e787c2127a972c79d0e4d3f967f286e69b8b0aec6e252e38dc23f967f288a0a5bf160c2ba89aea5bb196464752d984d219523eec6770fba17223f0c6c70a1217143f086fea2b300d48ac5089813a422296bc64f0cc549663279258a5ab469459352d38b223272965cd1502d200d41929058a58329741118a28a57b16dc82a4f2382de3c8a959c66710852f862df85c117c14ac62df85c1135937263778dc920b14aa611189548ee308fc3b85293898e1742919c4dd2465416e01c851697334b2456447d188ae0f9c3b9905b0fa205ec40192d906e929de5cc837f14ed3a2e1ab8e8aa5131bbc82c8375006a4a22948cb67084d4a2601c851704314a0e2b4856b09921752666cccd0fc949ee02c814498931b04624526d85de35d2935c12502d1498e07484fca4c3131c51a524f897e28d283bc2e91ae93fae1f0849c99a742943d445c786ea334c1b843df8c9a0f7a279c4c708d50f7e1ef864b161619b43208b0687bf0f7c32584f287bf3fac2e3907707be192c9278c678cce2b821efc3df0c82319a83bc64b24d9171e1ef8ae916262b6422b86bd0c82171c83b49718b0225c23bec2010e121df411c47198d861c643b9470d830a43ac386525b837e03fc05d4d1d8a063f7a302c6b70c0a3472927c45724613f662818fd8a46f40b42b2440b8b72197401380b10816426a90bca4f06fe2b02906d12d06dd46ee015821d04f203b28b3c099006241620cec149033944a60b3834887bf100c1ef510d8b7e2c22828c37f148d3f4e96a8a4c8fef1b0c3608a988f8329441bf8ac287bf19341ef461b8b8216fc57a43df8b6e206482891bb07be186c18e84f3248e48341ae8385078204240d5830d059e0dca30dd1bb20a213cc923920d070a06ac1b843dfa37616dc30d86b10a660c741ad83230d5e414427987f70d6e1bbc37d9167027a04ec30f84370c820c2c91587c1242e0f7c894910c87bf00ec1ef86651fa62c2290bca1706fe) (ReplayFast.packedGroup 6 0x61a902d20505e54c5631786b28103098404053138a86161a988c3c90966105a987c03f24013ac625884bb1d614c3604982bb050e423a985cf83065a3eba984c7a50e614c1e0ef8ff2a60b084c16a8250a6074aac12b812501ce0592980c2d1062143160e890c4a037048480d52ff80a640aa97ec05302894bde26283d5084d4bce00a801b10794bbe1e784f2a5cf196c15852e1823205a2399c1dd02d508d603187330469499e25584d6a43715e49334a7b8b5e13d46354a738a0215d490d852092cb29cc4b4857f12c925c653d8971151129ce2c2858314e54b5e2da84a6a59f3f5c29952cb8a2a15aa91bd015246d4b160318e9ea56f15d465f5183857a460a959c73b09821592958c1b1032d2d5e0348b56a55741c412a50b1830e42c49005291a2ba109c9488039067e0952945c1cb0a823dc2944c4b91459496625685431459491604d82d501d9489625983c908291d060208740937b072c4de4b3b878a14741f6491f9f120cb47d848eb81ee0212449c893244a22e44628571167620c43fa921c912722e448f924501ca03842eb88eb029a2314069807524b221ac2bd8f9703f20efc4498faca4b301dc0398f331f8a150c7dd5245918a48d62bc922b8d8e467a372c4bb03fe459a35dc6e5246a231491586bb233d1b96372922b248a2312490d08b124149162bc858510b548d6372891ea4571b94912c8c511ca22e42e0814c923f23142e085bf123d3586193835c8dcb1b9407280e10b1e3582910c57f233d1b9607280e10dca35862ea8d608dcb1b4c47285710dae1b6c36986bb0d4a231407180e100ea227c45888d10dca48841d888a3072621dc1ae8cf0a44322fc90fc5bf25e9221e2c788868d4301d403986af0d420d3a90cc4430a7105e607c81789a7734ec042520f8b2e358265fd067197e20a28e8c65f1c16188a8ddc5b12431020e2568082935b02d44d64c978cba325a675c0f319d5450e08c8ce49df31bbc77c512187b6450a121c06d0485442e035910a909b01ac42644a184ba448224fc4a10df2127a8b3c62b111a43da8acc30105f603b28abc5090302169a726cef51c9a05bc79850638b7e418a8a9c0a92449129604b809d094943060b0834ea16f1a8c352812aa163433c38e506da1a2022a7ecc0d724413a4e0e7907a97f30c8483d4be39d262f8c5fc44cb8b9e132a53fc37914911d5653f8a88818f1da406387548fef1bbc3fb4f9d880e129a7afc1d3075a07e2751c09901360dd274fc09d1fb13a5674a8f9d1d460a3c7b44e959d2a0a1c1498e9e9d2b3a541458f5ea093130c2eb503d81a20374184423781d608da80dc1d702cd1d9607390b6846f036418440c7846e031c14587649417012c5054feb9fc249f491a4281841a0a02619c03518651f7e3ef8c8a9fb30f3c01d4f718222055a7b0c303056d3d5e95f835c9ea30b5c1414f4f8ca609ba77cc039006a41ec85880e91d5b34dc0454e9787b611aa724c34f069607740b34e3b8d521bea70ece4d1f46097c7c4460181aa18026e4c2c506d247420c6c18d03a204aa44dc89b0691361e9558a34936f26dc77c4b4f8db22dc43594a7194e22d3a6b6c04124012cfe59f8e1d1ec23d4a6b2c34f1947049435943ad81ae03541d64b71863e2dc24a2c07501c62512615c3370d652cfe6158b3e96e30c8401d4b4f96e20e4c5a74be38b822f8a5a6cb4d0ce62d2a63fd2b7159930ae130825b1c592f1e2db8fd7007604ec29a4baf816a3d425d4d0430db62e9e358834a972f0e2c90749b79e6e05bc72849afa56226dc2e289ae967f3ddc7b08e3a961b01840a24ad195a20de455e4a71871a0e2c59f46d58daa29c2562c5b3139129e608e811f0d6529c6190834a9467074c1d649ad8b722eba4cfc3610695251603980e1075a0d22461c39b14651fde2d986fa8b8f171c2ba858313590c9600f802d00e201dc207845084f30f7c0f68278862b0b3c1864279803a15c41ef85b3064a0c748b391590fc6196427792dd0bee1a540f28315035a0dd482c87ab04f200ac8a986891b6e0d3a3aec667159d17fe2be89a88b8f267c2be8bc6890b2f644e1857717e10c9600e857107be16cc3f1865909de4b742fb869d03ca171c0d68315894630ac2329014833b121437d401d8fee067418a801d07be16cc35888c30a6614d436f831d06b60c8c09e83fd064a067c377836307e6406c2358fbf0bfe19ec27a8fc1035606dc3a484ab1e9a3ab47988d4d01ea11dc3ae87c909ad17fe35c85b30bfd13c62b58a810ac90076461819d0d720f7c4a286ef0b661bec18a801d14f207947a784f50bb2132437388290ff629dc427853a803b230c0ce83df128a0c5453883df0d724b7437785b30df619ec8ac86df0bb60794278835b2596171c8b0853b1dea3d3c27a8f31035a143c83c8405022217647e0806b1d5a11bc80d8fb90952023c07a80471f7e07f41e4801d09b529e635c83df116a143436d8dc894ef4a2c4214a7189e222d24a2c19d0d720f7c2d986ef0bfe230c0ce83df128716cc1fe84e920ea14ec28785b30bee06dc80a849e918706742cc83de915b09a44564315a0da193c18a466385263d5a18ac31520d913c60f281ab0b8d0c5618a84f10d4a0c746b244f1862a067427883df0b661bbc4e48663128640f41d286d50d72230c970494387be16cc37791571391230e1fe921909d2))) (q (ReplayFast.packedGroup 6 0xa14389936100c6103c23984eb18ee4e660788fd4a6c327449b0868718ed4d86181812b15061c4c14280f126c23f52389c6b50d720d846a893911b0a05d40b78d890e2632ea9b0c9d106064d849cac6b506c231a29b0c47313a22a0c14d90270d6a0c0c9b0939508f24e5e1b08d7aa72b1ad41b08d80a6c31ad495383611b09401e02e86b70d72401a938c475044e194c933c7c508b6117a8d4c3271049401e1e7936095070c0c3e749d186060a9c3e7c6b50f9d089e23a9266831b1adc182865b18e628dc04b900682571ad41818361025649c40118029005e0c140c68c73044e03e40788d8518d213840db80b8844f00a4017818d18e604ac93886b7231233ec021830506060a1425486970d7219ec0a18b8303f2067c63485db09ce028c6c28a830e61063693886b7231233ec021812b023232ec014802f006a1a5434e86b905fa0a140748143033e36840db834d1aee31a412880f10146347c395825d065a45ac4e8412b805200bc01a86950d3a1ad434d830505fa0c0c1b09395235204ac65d818d01da07641a68d7704a225cc1968d1e831b46a49ca927106061ad41b086b7231233ec0c68d890d0e361407c8226a35304840e88029005e31cc25483030d6a0d8466e92710d0e361407c8069021e1bdc18282fd23514e5693883030d6a0d849c886871b0a03e4034810f005e1bdc18282fd02de32ec090873703a2337425491a983e2067c0df829d1a822914441cb5f1aed1c4e0e89176844f49c402184a9021e00dc01180350d6e1ae417e82dd050a19ec21b92010e361c7439290e921a61f2426b8473081e19141298227198a32c431591a8844f089c6948d27209611d469c84c71a59089e389804300d21ae412e81ff044e43dc6d283e707c6220c38251b58d6a46d29c8c6b506c232420c6d271060a0bf4181865b0d0e15c40878037004600a401786f7031a17dc6cc81d5098e4e429c9c0f909b644ec90053918d6e1ad435c836103e23614648819f175e03e40ba8741081e35ea0c6c69d0d3607e40c681f4a71f2c5c1b2527180460c14181938e962f1ad435c8b170ae615e45794b178d6a2c5c938534d998a36e464d934d06c94e3e8049388962f15d458b538d9742135a9c5cf031d420ad29c4c6b506c230d29c3c48708d1409e01c8027204d290e521884d270b006420a538386ea07641b74b3587160e3459a5381824e0652244c48925dd4dfe08c81449d1f196c74745218a0215d4290537b8cba4dea9bec503026214829bdc5b5080e12929bcc403103132a62d78599195128ee04b809b147538de147828b1d9d38663308fe89baf375c70c8dd3050e376270cc28b051e386a51fc09b013228fa44cd1691131208e1c68e4486cf208c1b3818a9baf375c70c82931c6d33862ce8ce0a6ef196c4e44e0b8b6a101c7058c969ebb3d748394cb98cbe32e2905c65f081a482a9bac2b5020202e23f0c6b70fc14dce6af842d1ac54dae1f390729133233c44c53578222072c0ab5355833e396a8d4d1a9198a330407c8bde9d471a74018809b0042025c751902711314d4607c80f71ad54d3e0888158a353332c3438cb698b74d5c5754c2187022772580ca21161e088c52a47e1854e08ba28dd0c70fb10d962b883652352160c9a8858502ea4d3c35b86b90dea30842b691b9020a316c938851b21322c049aa936d03e203ac3f09159056d1f8635c87e0a6af088c527451b8ada1ad40f6851b06c231a4226843b26a736146448d7c98b7041462d936aa4e31ae45744c218d6a0d940ba8c3506c205c460e91a90b0616149a981d10d6a0d8435c89db15ce49c47ab8c2103022ab29a9c6b903da2ba28d4c1750d6a1ae48d4935326ae2bca9b5d0092372015c6814c5b8ada46e462d844d087634346448d04a6a71ad435c851b0a3a2bca8d4d36b26a5146e35a81ed06c235ec2238c3486cb0d9435a898a86cb15c435a86b912f646a44be89810a364dcc4bf85bb0d3a0eac445882913ae1e444ba83650b4d4dce37b86950d3615949b8c4330bed4dbe2339224a6a31ae49a88918a6db1bdc84e80eca6d71ad42c1813113d52c0635c897d1602160c572536983fe4d9e15e8246a6cb02b415b5363a18e1e7a7ffc4ad1ffe48929b0c48b081d4d7e2498c2e9cb703d491284771cb54d760e48f70a6b703e48fd4b018d6a2c029acc20d25894d5e35a8581162d4d5634a869b03aa07442b4509d8b9642729a9c6b50d722bca9a7c12d0dee1ae49a749bf8afe160c4df53518d2a1a6c03980770ad54d3e5bd88709677013459d534d8a8615046dd534b8db20d4a9a4c42525312dce35c8b72a68f0f6c69b5345998632121a0c6b30c7641c41a0534384ee0dd21a0c2d9068209429a0c10503e54cfe2da84070a654cf635b88ff0936197c6e54e0780d201ac0378e06a677082c613533981020984902503f8d8216f481f53378b66065a967c5b7259d4cd675683cf01154cce030902a8e3315fc38c53318d7a2902997c8b50b5e1634996c0610a652e9e2db8538968b13bc5a24b6d8d462e9a5a5cb6d07262d2a8c6c4bb23194cae0788084a65316d429d5327821617da992c3c5040a12ec8b34b1f84462c7a406c80d0cfd4c8e54f8223148d3e667cc80ec8103010c04053218086480298fc25704a60cfc838531d806a04fa98dc11502ad4c6680c8c26a62f16bc5be4187822a) (q (ReplayFast.packedGroup 6 0x427c91387b127a6337c9ea841b1cc614f49e38e69235205aa9fcc06f27d6489c3d893d318aa189466f93d50836398c29e816702d60c8409293af0c0a46247334f4f858e3d3a9fbc6250c5639a4168918b06220c349c5865f0ca20d5473753f58c564fce7818e68909b213420a53f1a13e42ba9f7d1fb1ce54fb68fd93e8a7d703e49f053e9885a39ca9f3c44f1ba14f962198e74a30f0a6c8c353e381ee4f866f58dd0a7bf481c73853dd8c6a094a9edc4af16ad4f6625c93d4a7af40840ad53d58a8a106a9e9c1d31ce207549e8c6fd1cf94f3e98280931cd54f3614d830ca7970c9c12853c9821239b20b6c1dd02d94f1e1688ea104ae4ebc733473782121cda9e2c3c9082d37ae21d8deb1ce94f0e31282d51cd601ac9d991370c6a106c73a53c181d6039c37e911b8bb239f200bc1c900d60cb4812913f230245ac00b824aa04b0044009911a9dff19f407d82b905b20b5c7348e6b1dfe4534733891b204a4bf29dfc2b905a20b4c7348e71040a0cb49dec24b215a4352921c67d2485480e73183451ce1328e0918ca2a14f429c04245d7a406175a99cc1651cc5240615d82872672240411c53a98396071c9d453bb8ac239f29dcc4331cf14ede10c8282a76b0db48f553b381260b1489f53b1a14e09229d7c25d1cde0cf47344d2b87a234aa9d6c1c91cde0cf473153ab83be059a9d4ce63176239929d3ce6d04c203ec160867d1e060bd41438e6a85130a2426d53a580864c829d0c3b91cdd4d1e0b68e62a29f00948054deba29e398c9a38deb1cd94d1e2238e7309764d1c51687af213e041423890091cce00949d082d104a619149d1d0011cdd4e8662a8c531cd20b2c31581ff049639bc19683bf1ce20b4c9cec1d3228d37ae0829009088e39cc9a384bb004e113c73d844d145a39e489b867d01f61f1c26b84db08e6220c2ee8deaa29f3f5408281d118aa314c8a78e6d201600849ce80eb228e4e7e1df8e6ea73b01c48b98a371cd22234735514f89764d1c2238e73078a105489b87c7099a0744227867d01f620e473d84db1106176c2ee914f1cf94d1e29e93471cc64e5e0e882e6a68f150c2278e7aa64303e404252fd850e096c17a47ef867a39ba144c4bb102a493420d82891cee170c3f78e7c8f070b1c13787830cf149062639346a40f0ce473751e787920f1c73a842f1ce524ee049893aa29b096c12f8e671ba2405e77f8fd5889a39e277fceb12372374277ec62b097644dc8b58417003643da758c0fb0596097c8c64e83a29a39ba453c0030026229a723c92d1cdd37fe2398468980b398c6b88c049b8b315462986fa8fdf070433e80fb095a1fbc20b91370f8e20e426d84730bb613cc80b80371cca07140e18e711cc60d140b247ef878640521e5cbcf1cdd0a261e48e77078a39cc0048015058219f407d84ad00de489c92087c90f3211cc14486790c4a18ac73483cb25de39f21e5c0fb0cfa136c16085dd0dfa39ec738844505b237446e18b5704c2399a144c3c9078a0f2c00d801501f612b4037847f0f7a1fbc32a8289150e0de46e24deb89e639f25e7c1c10e7204840b58e65038a39c41dd88671ad101ee25d862b040a024c165806d22ce105c12f87a90f5e44dc736909f104a0c9c03d8bcf227d01ee03d8e47021e1ce25e7cbb11cca07040e2816b1ce204246b4488d888e39cc21d844d1cea3ac431583c5111a2094193839496d718ac8bc4b4ba1aa479c6a64b498b0616145e74b3986f60dfc5544b37966e2d241c98b6a966f0e341c58b368aa72d2c1c6838b1671152e2a9854b0d6515662ac855f20e12da65a3839316d134ce6f581711bfd301e603828f050e3a0a603ce7f05163c2a4b8c96512e12f5e4ae89c70262293a49acd791df9220e4418eff08f239e2441c47b08ea39da389cc070b022f5a0c6c0f9126a089a095c3030e264e24181812b031a113c8da418d86061ad40958359072a32ec4418c9100e20d942a185411afa36340ea818c82571ad418183610256113c6c4412b91063244038812b06ca14f467286950d3a32ec1a685430a82074c6be8d8d031b13240c64a459a2232b468290271905220e095888288db1adc23648838d724bf2389c6b506060d847ea829d012e1c4c09586b50d720c1417e830324f64e446a08883197629140fa81f9271e067c0d681d31b1233746bb85a106d214f46994a458cf6291427a85db02de010c37b8d8501f2481c2fb93931b3212b403b8d7c948b176c0b780430cf612a427393931b09220e6a0809700d21cdc0e884a921be07c4273819f035a361466e8a4501f2044c441520780d217b46c684af240e1c6c99052079b1a072c04982c70f653f561819395240e0c141818285103e067c35a86b906c2050c7ea9390a40f481c07c865b0e26010c35a830506060a141b09395272e028c3959165010a097468f939b8c8a4e2a9cbc6b506c21ae40cf81f102864e440b781d11975481e35a830306c21a1c6c250278a860d927eac1a1240e33724e8c16f19751c4e4e883030e264e52541c063081d1c4e38989d115060a6c81386b71ff204ac18282fd06060a1433d939b1faa11ec9b0c6b5272d3f5607c86b50d723f54409873106c235449b0539b81f21adc35a86b900c6103c2398fd510261cc41b08b0d26c34e443e4816f09ae32ec25487368e272744541829b204e04ac35b86b90606) (ReplayFast.packedGroup 6 0x5660928e630ece39c431c80bf0196072c1d88e7d1cda37ac6e886331cd2097c0ac8249277105660928e63021e14f42a78d7102b109261d88e6d27be00dc9e984270c4a09243b7867d0f92175a319c2d90c6518e60928e63021e18e23b3c1251cc6043c0e4863982aa37ac6e88637886e35c21d8c1251cc601ac9ef810f006e18dc16882d3059e39a47388e6b0392024c1d88639227d1c4685690ae8c6f00a401793d318b918ce017802927a603b40928e63006a315462981cb038639f47328c0d024e18dc129446385a200d49e543b1976645ac0ae8991215d0dde8c08329864e0952092c3b1065204847328091024a048c9ef8c5518a6118c73682d10c660ddc388901d1ce91c46734806d0976472c9f588111cf10dde31987670652118c73682d11cd201b40908e6505a639c41678e6b06d208140918377076202449ef941923961c4473a862b21ee22346e8807f13251c4619484631cda0b44734806d07620484732809127be18cca0c91cb0c734fac9dc46338242399419484631cda0b4c73882cf1cd60da41688e69040a03ac9ef803722a209cc329941688c7118c73480350246049462a8c531cde0cf412a86332629118e231825f229a1c446e84463a7c60ec40908e650122118c73e84bd0c72374433b8711887639d233bd3e30c5621f480b8e668c730ec403681211cca02449ef913f226e467484f93d30c7239d431590f71076006c193841d0a7a05aa31cc3b10242399404893df16ae01149f44463a82a4f8c9f083b100da0484732809127be44fc19480eb006e118c77e8e7488c715842138625238d0ec619480eb02423994092812327be00dc014802f017e071c0e28e7d1ce237ac6d082d91ba239b4734825f0762463473a43b198aa314c2b0901d084d0ca61d88e7706524a1a230cdeb231a37421d8c4b7005e00a49e9832901da03bc9e88e710c7239a403681211cca024409193df021e19dc73a846102c240dc1d88e7d06c6071c861818a88c319dc73a84b708c200bc01493d3065203b407793d11ce218e473481211cca4f7c0878037084e1894231911a8cef18e4734862b08c200bc01493d3065203b407786391cd24f7c2598deb0e223742231c06d0122071c41d8677064e43aca054461805e00a49e9832901da4f4473886391cd2118473a843b1ba2097c7378e6d06760ee44334461805e00a419493d11ce218e4734914d1b4239b2194d3d11ce218e4734812102463f545e78a3d065239d48a68e6d1cde0dd45334329947a18e47348fd5179e39ac10284a927a239c403681211cca02449ef810f0992131473e8e77038e168c329922708c20ca41b1846323ce374412f8e6f14ce39b251ecfd5179e39ac0908e65278a39d426484c51cfa39dc2d1865314794f1631c8e691faa2f3c73582050952048473293df21ee18ac3b7893b0f62071ca0e8e7d0792445e2638e769fab4f4473893eb1cf23f546e880f71cda138c5c64fd5a7d63f525e7d3d11ce2445c737833b179d445e25486391cd201b40908e6501224f7c62a8c53227e44dc9e284c51cea18aca0e83c51ce600dc01a827d08de198488b541d8952105a9e2c1211cca02449ef84a90c7239a4036867721d644fc89b810f006a39dc1418363031639f42648e750c564f12a0dc4b3282f34dc73b53d1805200bc9e9941701de4fac0768e7909864f42a0cc123024212f425d84b71cfa39d473b903725ed505e0908e65038a0e1431c8e6900da048c9ef8037006a5034735820506d2505c13986531cee40549e8541781224f7c8a891cb282b12eca09c4b71cea40b473b540d86e20a0a31cc7ef281918de31b86390d65504601a8252a81b00d412853dfa81a0ae401a8251281a0b349ef540f82ba4084912540d859639a2a05c18b06c60ec2a04c1cd179e0cec73853f98bba12bc9f587c927f1501e6e885dd095e4fac2168e7323f61c943e48dff10693a0e0e581c7039a398c7328e831ce150169e98166a7ab01a42ee84af27d61ecc3e188351bfe4f522a5c1671cc50856a028c5518a6156473e8215042e152c73d85dd042639ac2168e73205a499e25884cd1cee220c9ea8653078e499aa02c039084e4bdc25484c91cee39f4a028e69042639ac3298437087610b473d8dd11ce635e42ee83c724ce20d2a02c4c91cfa12a421b843b085a39ec6e88e731af217741e38045106a43943e2825d08b6399c22f820d2807194c73553bd8596151431593bc8e2b12c425d84b71cf239d473b809d0e29475625891d4a80301b473580930e361ecc73793ff9ce2072473181c51cca04849e98bcf066e4ff61b7907aa30f0b3c8c353fb84be23aa9fac62527e94fe66ff84d4a7ab4fac2668e77110612ac26a53c7a7a64c961dc83ae9b3b36747348811229a39b26cec045078a12ec31284170f621c9489b806f0ae2367473680f704c248047338d7121da0cf47389305179e4ecc7354d9da7a6315462982d122f520466f58dd1021a4f4c62a8c531cd2204412e8e6f1cce36741df900185523fec0fc48118d0e39a43128e6f2002367416782851cd620449928653274339cc2e98e76a35346a40e68e7127420b4c9e98c5518a6451a8d4d3eb097601bc16380930cee1ecc913901f0e361ec49fc91a90c5639a4750918b1cce0c9c0218085278e398c2a29385137946a604982c709764fe403793eb233a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158473181591ce219f40ae8e471b51057606585d682b3398c0e48c04825312ec16093e3025239ac04981591cd245348c641599cf643b48c28e71067a398c6b885430392290a094c2c127c604a4781914d1cd104a68c693f2824b059c0b2854d0aae30aa086c3c9096e431c20b862b1cd21894912853d00de1de404a801727a604347358653024a39b4168825303fa09cc1b1836920f63992092c01727a64f8c3d981c90a9504361e484b7218e4fd420b4017806e056473a80170952506a00bc2d7021a062c73e802902ba39b40c281251cc604a4734836727be056473a862b002e39c40178deb1b320ef40848dd1098e08dc1888db104ba39dc33d87af1cce1fac14d94030cf10b5e086818b1cfa056473a81291cd20d9c9ef846082bb056473a81291cd2062c73e810d005200bc6f5873b1ba23ac473c410d830a04a473481591cea049473193df021a18ac00b8e7105a60b5c7368e6b229a3bfc48d8e790ede1ec46d98b6b274104360758185025239a40c58e7d02b239d40928e63021e02fc9f593e31cf239b408682cf02ba39ac3a6862b27e106160c58e7d02b239d40928e6327a614f42a18e7b030a4fac1b38e7901d617aa0c2c1591cea049473185431cf614f40948e69031639f4014802f030a07247388deb0bda3744194873b1cf23ac47368d99077a437a194c0eb1b8106160948e6902b239d41da8e71030a0b4c16b8e6d1cd6024c102862b229a440a0c2c377024a398c0948e69065239bc0a98327076a39c40ac8e750a8639ec03593df27a644fc8b2841d030a204412f93e6830b04a473481851cca0494731806b27be00d449d883d1cd607fc1b687a71a1e399c6c982850766423c736441d847e02249f343b5824a398c0948e69065a0ca60948e6902b239d40928e6300d64f7c315832906ef062c73e8037012a405473b412982520ddc0c58e7d05a239b49f181251cc60b6473881c901d64f4c5c293c286ef062c73e812905aa39ac04993df05a239b49f181251cc60b6473881c901d6043c01a93d3170a0dda094c1851cca04a401b8023005200bc01a8c5518a60944129862f169d0e5e263900e86cf00a401793d301de4fac07684c31cf1062e01a83671cd20e5c16c93cb06ce39a41cb82d9024a398c0e581591cea15140c28e6527be043c0c5918101264ed4735418b806a062c3128252872f1bf47384367824a398c1b3832d076a39c21b3c3671cda056473a862b072e049473181cb0a8a4f7c087818b204a46021dac3671cda056473a862b072e4f4c19393251cdd0e5e0ac8e75024a398c08782cf05a639ac738832d0e2226f21b3d3e127c6049473181cb02b239d42a293df04be092e3158c3725e610720c2c1851cd2049473181c30122056473a93df0c5612ec1b383971cda4f8c33b824b1ba20cb438a8e70872f0d9c07581591cea0614734862b024a398c9e982cf05a639ac7388205277e0cb49de853d0a86092c73e8e7b27d617ac73c436782b239d40c28e690c560494731810f005200bc9e98397076a03bc9f593e3031603b473c8e6d065a130c25f8e711cde39f473b83b9132a0d9a1dac1591cea12ec0c28e690c56049473181c3012201ac9ef919d244e427c3d8824b076a39b48a6867721ee374400d8007083a054c87943b5824a398c0c28e69049639bc1968e71072e4f1a125c1591cea12ec0928e6303864f7c048806b244e1ec48ce909f030a39a4315824a872f056473a84bb030a39a431581251cc6070c048806b27be0c9c0c58329a33a489c84f87b10497283c125418b82b239d40928e63021e00a401793d301de4fac0768e79098612fc73e8bff1ced061601a818503164f8c8a08e6c831706140c58035072e0b5416c8e6b1ce20ca42834397830a50420c5c159097639d20c2c035030a0b649038250830b04940bd90b7006a06149f593e31cf239b43dc82d1165e0c848ca41858c4a39c40c581591cea12ec2838e6b0c6e056473a81251cc602440e1810f27be46042a18e7b0a8a39f4035919d076a472c867839708c60612283c1591cea049473180910386043c9ef91810a8639ec2a28e7d00d646741da91cb219e29843fc8463833e0ecc283418b82b239d425d81251cc6070c048806b27be043c01b803527a60c9c2318e6d27c6094498291cb244e03ac73590cf0f620da469b8e770792062c20e8b851cf918de1b191ea8763130473c4159887637441d8862502b20c9c0928e6327be00a401786391cd20cb47388e6f0c6e02fc0e581c3029e39f473284c90776343c6d08e6b1cda081412f824721a61c6c0444637824a398c0ac86391cd239bc1968e710876374431b83b10c4a0c9c9ef93d30e2a1d9c408d3251cd91d9e21d8dd10c6e0ec431293df27c6097c45391c68e2b0b4c16b8e6d1cd64f8c12f893a8c7318d41d84637886612c473c410d824a398c014802f27a628c40868e7122e60cb473445d7808a4fac0c684d71bfe39da1d8c159064e04947318e6f076239a4196892d1ce10ec601a825482b3049473193df021e056425484c9098a130473e8e771cf2072c04a93eb2302150421b8e7a82b304940ac901f0e4210ec6e885d71cd20ec473686370c674f8c9f643b1a7a60ec416887148baf10ec6e88159203e1c843a6909f27be09242eb8e6d01860ec22ebc125086e10b46b893ee8493097c9fd80070489) (q (ReplayFast.packedGroup 6 0x399c0868e6f0866112421f8e751cf639cc6ce8128821b0b54735809305b239c415c93e31bd63744219843f1cea39cc25d83c5008a02145ab871b039a431c0868e7d082a39dc2f7853d072d0a260498069008609841438201010a1c6c39187790f1a346411c818305e60e2433487b2846f37ac6e882611cce082c6974205a75a2d5a0c6c07500f64f8c6f58dd100d24f4c0c68e79222639dc04a82371cea081425983c904c2399c7378dc321da16b419e82c10c4a39c473181c9227108de0c693b8840b063473c807527a6081473e84c3248a03b411b8e6a840b12cc04a807b27c637ac6e882c105ae337c5ab86250086370c733418d80f637ac6e893d3040a39d40c68625058219f410a827304c2399c73790ed0b5a0cf47388e630dfa072473e80c11cee131c8444273a7c637ac6e89321007a00240228043102a39cc73387af0c42082c3c68231050a0bd210ac67d095a37ac6e893e30e361c9486387c90511063603d82dd1bd637446e18e670086098499087230f1a4e9a0c1c2bb076901ee736807b030639e40c68e6905a2081631a8214831b060c73c84b11cda0ec40c68e6b0586060c73c93eb1bd637440348309012644fc8b590af064e0f2c03d8077002e4f4c1028e77013a03b416982719ce20cb499c42059cda0ec40c68e6b0586060c73c93eb1bd637440348309012644fc8b590af233a478410282710ca60b4c13983931ce10c261e5818d1cd608147378e6d00f601dc1d893d301964ffc16983b901da0c44184809d0cf60a1473b86530f050f2e0c68e6b040a0b0c6f58dd11cde060c73c93eb1cda01ec1d8806901d612a426484c51cfa39dc13894090396398a138c6530126489c8ce879923c219e47a7867b050a0c320c6cdeb1ba20634737825d1cce39b41df8632831b060c73c93eb1cda01ec03b83b127a639bc1388a37031a12a426484c51cce39f473b81ff012a43e4165909f0bd620f2138ce6f030639e49f58e6d00f601dc1d88deb1ba201a49e98e6b01260b0c48d916b213e09c41e580ed095213248ce8e7d0bd750248658e62879739ac04e82371ced09c6735809327d637ac6e8806905a639c49ff91d4846f194c447418d830639e4736807b00ee37ac6e893d3146e18dc8aa84c50cf639cc73b80450319060e736843300f74e7c03d868703064c0473441839cea01ec21f8e73078a060c03d86871bd637449e98c5518a6097418590011ccd060e25d91670dca081473391871cd501ee11b8e75076237ac6e893d31cf24fac256807b1cee493489b87c7030639ac04d8a3722e639a413887150cf6135c6bc82cb0cee455412e8e6684e301cc7318deb1ba209c406082c90bd509c60e485ea830739d41d88deb1ba239e403d8e77249a1ebc84f8271030639a416190af0e22030419383cb1cc5060e13882691cea0ec46f58dd11cf201ec73b924d0f52116c11b93d300ea0b447cc917319ea02641638653105a39940608183120509c603d8e771cea39e411b93d30e9a39a4168827121191d3613483b11bd6374492687a922a2081416180c11cde4ffc7a782d323e101ee73a8e79095a37ac6e893eb046e0ec4034801727a602748b98e6900f64e7c38a8e6b062239bc1698e7127fe4ecc89b916b0836209429e8327065a4d1a38ad3d310aa28da388c4ad1bd637449f5806904d239bc1dc8e7127fe0cb49d9916b215d18de16793cc80f708dc9e9809d22e639a473c8e751bd63744165867704ba399c03d83031336413a03dce790d06315462986fb1bd63744165867704ba399c3198e6b235239f473784ad27d60ec49e984891ce60f145ef807b1ae217940fc4633859e445211bce75076203ac31b86f9046e4e7c59783111cf219ec319939b1cd118ce14284a91bd63744165867704ba399c14d8e6b2352081431946779bd637449f5918c8c734c1441982b4846f4e7c11b463781d6371434193a28c671e0c73e8653222d17ae1de8e7087630ec4734862b1cea0ec4734939f05964f4c03b8433086e10b473c8e730bd628dc3198e6b1cfa024c2834633a7a601dc51b8e6b1bd637440228e7927d60ec47348625096218cc04e92f701da15841698d7128024802319ce7927a6499c2ed81f88bd713242628e7d1cee0254283c42d1ce610dc73d8deb1ba23a0c9ea43b18c4a0b447508f0323160ec473c8687165e0c3415a865f0ca2112483443b18c4a3c0c73593d3058e0b4484683b11cea37ac6e884a927d646a473e93f7098e1a0c73b83c90ca6141c9c582368a0f37ac6e88ea11cce010c168825303fa462c781806918aa314c67a8a27275e398c7379135263e2ee473243b185a208541d844638086429a230c057201110769dd8e62844f00ec1e683d5044e39ca1dac28705e9089e1138e7686ef005ca024367895a24aa16bd3a9039607349014215842a4f720add3d30992056c16881092119056e21b84c918aa314c73682d7084e14f42b085591cc635c4319871b21d2056a194d3eb05b20b547388e6b0392024c8ea415b84aa094c19382d902b6072473842d7a7d60f0c1e683d51ce639dc2558f031cd619f4938418b808603bc0428261279106162b880171ae21dac737415d84be0af49f1801727a645948b58089049235c4193816482b339cc022825f0cfa063473b87250f921c6c874857104be0af49f192f7085a14f473993f91cfa) (ReplayFast.packedGroup 6 0x374400b80111aba022438d82271ce6001c3b7916b0f62031404980951cd64d6473b40c59bd6374403d80091aba089c7398d7101de01a489f8151085639d44f69320800f001403d80091cc637ac6e880111aba022438d82271ce6001c6b8824502b6054c094842b1ce9001e6f58dd1000e4c82044c0031bd637440048e63002239bc1dd800500f603bc034801718aa314c86980130f66056c0e1824508aa39940fe8e6b1b461e9c0d782a30df5004e0498091002639ac732912b048900460018011077639ba008c01b1cda0014001807b1bd6374404080111aba022438d872521a61f240628eb11ce9031603d80091cc635740e58e7d0386399400280d901a603446f58dd1002e31546298c0d018a39cc33e85d6818b018c1e6803b03fa4064123855f0c4a269a044c07b01de37ac0448dd080230014008807a81030024731807b01de37ac6e88093012203147358e65225642aa008c0ef1bd6374403490f0800b01ec6f58dd104be4f22001c07b279201ec0778deb1ba201a40048e631ce20724002913f22d61ecc38d80031cd20cb41244003800637ac6e880110086399c105807b01ae0942008c0030012398c73881c91bd63744034807b01de00143d9871b01ae16b40c58e66800b000c73880091cc601ec06b80d3002e024c04a80131cd639dc0028e67041a4b14739808100221c6c86981250b5a39a2092c32d0489020603d80d71bd6374412f82511cd1004603d8deb1ba2089c6ae4005800600247318e711bd6374413080051cd20cb443f4005a79e000e73880051cd204940ae8e73002e024c7358213012a39dc03d80d3258a399c0088003064e002473181c901de37ac6e8801b1cda02046b8818b0e3643a4851853d085639d44de8e7d031b17b41cb418b9bd63744130818580f603bc042408182aa42a4040415d80f64f2409280951cee024c735807b1aba0574863821300f6035c78193dd0309057603d80d918aa314c3e18f031cde18bc36c83350d6620e42398e96824b002473181c900f603bc06b8deb1ba201a43d9913f0e3644dc0ae801b024a39b4739822704c2399c8718dc3030b39d4312836682bb357403d41258012398c0e48deb1ba201ec07780d301a2005c62a8c53003639b47378335067e0494733804304c22d5a092c20b1a55006e084807a800b0c9c0048e631ce2072403d80ef1bd63744034801b0fae23c412f8e671cda04943d9910b0e360014900412580f6002473180ef1bd6374404980111cd605548aa901f1ce6043639091fa80370c9c0048e631ce2072403d80ef1bd637446b88d5d021239b412f801b1ce610ac73a81250006004c59993fa803701141138b570e36004c8698244801301ec0848377001239d42b08e7d0aaa39ec6f58dd11cda0434734807b01de05743e3801b1cf212bc2ee81598cfa136a00dc10b00f50026736810d1cd20af46f58dd104be0ddc29e80090e36431c869862b048e006c20c4009802e4f4c0b28deb1ba239b40868e6904be0ddc29e807b01de034c068801718aa314c19386db001239f42ad818b010a399c0228215203234ac7394009857a37ac6e8825f00f612e46ae9321049200245b0876e825301ec077824a821b005c9e987ef02c901ee0948e75046e01ec2648e831cf901ee11b82051cf204a473a8077021a39a403d8deb1ba24f4c0c68e630392072c7388e7d1a8639ac33e815902b635c411285ed065d05660948e751bd6374403d810d1cd2097c11b818d1cc6072473893d300ee081473c867d1a8639ac0ac82bd27c6061438d872321a61e3448d82f525fa18941428e672102109a0c6c15906ed06166f58dd100f60434734825f27c602220acc1291cea109411b82051cf204a473a8deb1ba201ec0868e6904be4f8c0c28e63039639f42a78e7b1ae202242168158830b09c473882051cf206340948e75021a39a403d93e31bd637442aa85611cf639f40c285dd280e057473b87c709aa10b46bc4271846e04a473a81c9039a107211bc2051cf206340948e7500ee01ec0868e69057a37ac6e8825f27c6005c9e982371cd609cc7398045044e2d5c38d80950026434c73b8245098a0c9c6a1827084e704a42168e74846f063403d810d1cd20af46f58dd127c601a4049913f1bd6374403d810d1cd2097c1028e7922ca089c73981291cea10ac0ae4227808a4c8210ac01727a6059419b8e6e840b04a49f2418d8252504a0adc327002e4f4c0a7933882a3005c9e9853d02a2152a094cdeb1ba201ec0868e69057a097c9f1918c824b01a43d9913f16ae27fc38d916b000e02240a98244821b063403d810d1cf219f425882d51cd6024c16c8e710572037403a93e31bd637441448e67041604940948e75040a39f40ad8425278108166f58dd100d2005c0e693db0f6600f43e18226825312c49f18deb1ba204a43129185040a082c03a8deb1ba2005c01e8045007639cc1fa8232825319f410a8272824b01ec0c682b905aa39ac0868e79012604a473a8237024904a66f58dd10c6a141c0ad8e7c824b39cc6f58dd100f639bc9f1818d05720b5473582d91ce20a24733810d1cf212c4075806908220f142288125230a0cf47318329226e105429e85451b8239f2092cdeb1ba201a400b93d318aa314c312862f102a049489b83291cc504360c682d91ce20b5473582b900f64f8c6f58dd10512))) (q (ReplayFast.packedGroup 6 0x2ae41c58acd03da46c20a4c07d0b76222c1c283ab02922b349378799063a01f42dd88d711b616cc1b8836f03222c2406289d715fa140c1e9414983da01fc593807d0b7619b4590888b070a0eac4f3838314b617a42f6815507820bec584814915de1bbc41487910a06275c2d386b10d3a1a94357831d03464364539863b084a2bf20aac6ef0dbe01f42f485ed1eae0d743a091930c0a2c6c101814991ae2c242e585350a660b5c1cb8061232d01f6513807d1636052403f8b270a4a15c42a38b2920ce20a40aa8acd20ee296c1338adf0cc217340f684de84cf15c43fe826689bf279c2a38b29130e01f458d81490a4a15c4833882902aa2b3446b88db0d722bbc0a187fd02622b7c6508c912412137c1ae407d8a8e2ca44c3870513ce01f42a4470582aa07b456645cd8b621bec0f6807c8a8f167c292c5470a4a2ca22a3c07f164e49444c38155159a07b44f386bd0a8e4c9c2fb807d0a922c6c10185cd0afa2bf4313c4250dae14342b245cd9612261c4f386bd0a8e2c6c10188d711b6419c8d985cb0a66458403082d7072e44b48cb837509c6414a2e5c6b10a1a031457e42038d7a279c4c38aef0286160c0989067194a41bc10188290d1e2b7c3fd832e8a931af435b838314b6197c37d85478dc616bc4148aef16121f342c1937c82ab01fc593852516521af4371882f0e2e052433f807f02aa2c9a292c64700fe494a26fc3a1073e137a284d26d144d0526266814915de104e2d78c6a876f1984843420380fa279c1c186fb0cc2296a0a4c987099a01fc5938519029217dc2d985b113ce050c56f8b0902620df455c82030fa620c48f783b71e02171457e92530c8e10945948567173649cc95f8aa2876f160c195d1a51651080e281905f0a4a160c1f38b290c9a2c6a0a4c987076e2b7c19585b10292279c1c18a5b0cc2080c2098b28829313342b881ed159a052459486b5257619842698fe9088a1e1c2e28b0882933f6c41487cd06fe296c26983e102910ede4c3859f0b262ca457e85f10826279c0f68acd256e0edc42183e719722c6a209c13114e50cae2c98afc84cf166457742638afa214a101c07d1391045e1f3928d2492184a03fc64f1652045c3ff882f20ce15c403f41178c8a2c843258b1b0bf6289c3278b2909ea33b452d807f0ae216642c9844315de2bf41978adf09a6045a03fc64f09ea01fc2fb8b090b66279c2d78aef16521af491d898682ab0bbc51341498ee62c2208bc07f0cb216c4277811715de46cc0a4849d07c232fa08bc07d0d72298a03ec9e70dde466403e8ab903022c2203fc4f50c9e2ca403f811715de160c4c3411780fe15c43eb87a715f901fe3278b290ede419c41387d51fba20bc3ba88290d120b742dd8a27022e1ee42e68b0915fa142435e906b0a8e152425d807e822f289c3278b290ede419c41387d51fba20bc3ba88290d120b742dd84a90b962bf458486c10a1241ac2a3854900ff072416688d511b2191459086270c56104c410826704c6045c1958043040642fc382807f0e8e05523dcc76f0d12235c46d904f0f711f5e3b785af0d72193c59485cb0a1a14cc1d58b290b76209c7ee906b070a4cd437d47b998e6210a3d3c64f165215f44c347998702279a3c1c3e7256d0f4e1e98aee8edf196c421865b14b607b41c189e68ecf296c1bd838315720f7c4f3461d84221874613474d8e9a30443398c128e9b199c3368c0e8e830c74093819a8e2b226c0b2471184462c72381c4f50b411b962da85328a0f141c6038e8087a71ae437786db0a1a1634628932f0a6608641e94679821207e233bc56b023213c2334c25705b20dba329c6690ca6191c3368a748cd316044ae46538bb625c231bc4ad09ad18ce02583ed261202922f5c22f0466196c8ec45d785ae183c82690b28b5b0e0c1c08a688abf395423b8e528a973a1c79d4507813e301c78482931e3511564f28aed0262261205ec0ff0179030e3d4871d082a030c900441d88d24a9c228441982261d021fac4b51aa50f2e99084ad1f850ee602f805b037d0ed608d81968763016495a4397823648b21c4c0ff06ef016405c433f972e2d0a197c3e70c250ca620491328613198415b42f58f564d2a16bc037004e04fa139caf1026227a2138cae70262277a123cbd3048e160c2c28bc8849702742638d96848f2f4c1238bea849313a40fd424797a616045e6424583e604241e042439e5e3bcc0b78e4a846f2f742e08bf4844b2f845fb4215839e4d020c5c18b138226ac2b989b48427076c9494205863a2fe20d7ce4d035e3afc0ba8e02835f05cc0b88dee8317062c96f89a0831715fc4ce41858d461ac41a6415d858220fa0adc3030781054673086fd1ca104a61fe9328824b197c31140c58a124bea044c743026d02061bf8a7c80f71a5466d401b820602da00bc661175d004e25781cd0f650046080805b01763fa48de400982364ac2003c5a30e050016816849e8007000c03d8109058239b2001d415000a39a40018e6f06722492002c0031cde0eec6f58dd127a6001c73381ff00f603bc06b8003000a004438d90d3048a0c9c0098779003639b44808e6b048e002473180811a1e090c0e18e648027001c73381ff000a004438d90d3048a39bc001807b01de37ac6e8806902b61ecc1dd80128023001c7338deb1ba2010c0028184800f001403d80d31bd6) (q (ReplayFast.packedGroup 6 0x212c349914701a607c40d5807d00ee01c448f825b1c7e38442a18115064e08fc196835f1c7a191c6b48922822b04540e1807100ee38fc43b940f245e316248fc0e322c621dc070882310961a4c8a3807d01a607c40d58f19115201dc0388e211c3638342a182ef05da0b7c04881c3022a247c1af8327230212e42568e290bde389248fc07100ee388432786470c5624fa425c85110ee458c07180e100e601c47e6891f2712451c425825b2249247e0ba817304ba3ae2458c17502e63af2425c07300e24462411c02b003e08cc03e864d06c11fa6428887700ea1fa40b98f6904ba3df23f4c07500e63c2c350c25d1e25141e6eb8e9502e6141a2d3d0d30e364fea291c4ad0829141682f85c90fd244dc51684150a0a148a28fc07700ea01c471a84b91c5d0c9632f8b72861301dc039884913d90b8e03a807104c2096c71942438cca01fa103c93b1e7105e605a8308826702fc900412f8c960c9203ec85105c622a4070807300e200a400f851f0a3205140d78f1922ee23940398071003e00a428c8145035e164c03e889f11723f6c1bc88a3063a031445f407d80e601c400f80290a32051412181af0b2617c42b8916300ee01d403386c3173620a441388310f9a1d4442588b90a02054c65d8f2b1c063c5475f8179040e04cc09786fb06fe40ec44a83c50cbe34ec465807d04ba4b8a28fc2e311ca22c407180e101a601d403981f90b32147c19383af0b4e247c79845a781c6038428f8327075e22a4039807110460e340b98f268a3f227c07080d303e201cc03881f90b3206bc0d5819f00ea0d242d386a1128a0e14671836318a24b341f084030a3e15f449089228a3f01dc0398fb91e623d345a585450a3d290e03b807500e6169c65a4a3d8b0615f448c48f38a5e2c32448c89100ee01d4985832d0a863e22448c0730b3e3c9c2a18fb085c701d403982e30b4e1a8464f89448b3f01dc03a80731479165e36886ec85e3165c2cf889285c722a4323864f01c603841d782f105c619b447942e39152191c32780e301c20ebc17880d306220e3417142f180ea23d449f8891071a33c2171c07700ea01c47cf8faf1c8a3dfc17782e305e2463251ed30b1e6928c603a8071167d289e27a8688941f098471949ff92763cda4f6c07700ea4a624f5d2d114ad27062db853a8a4304c429049bd8d7229e429585cc936b11dc40949a781fa28442d8870a934302648ff48d78c36235c581484d839615149eb93d8802b290c00a884c933b023c04a8e90840b08149fe499b8976106a4cac4ab08ee13545d080a69327024c04780951d3926462cc89878b5e14ea496cfd70a71091e1e2892c8317091c0c549438a8615047d3493b927615142a08fc692773f242a18fca925b01bc25d9138925719f47d1454b9d0e152c744847b1e7d09263308248924b011c0d08d5482b312c40ac430f82120ef4187490383aa17da427c4f5109d240602d823291f702143cc8041000517fe2ba85fe91e31fbc60f8ba491b7024447d48d98a82172a0ecc1d906d64e0246bc5c515ed23561398988919312c492148a79c6e000a447d0210b95223604982bb227d21fe29f85411e69128e251913d093921f605a86612135219e288813e8dff4cfc3568c968d8b1b142df86fe90ab134433f48538b1e050a127c24f06a5190e2558642907f37c40b98ec0907b025c157483b806e009c0a347dd8122168c25a87dc84e309c44bf48398a1a338a416c98b13d604c4579482586220aba164cc090b022f62162c2c9058a3dd240ac44d0d112046352869d0d561ac49db47ff872645b23fccaaf06fa277213cc61104f10076308801c8fe716644a147ef895a28b23f5c5b525f1031e86680c68faf16d467047d38cb22d123dcc0f1261d1e9e18192e68f3300fc995477582e24a2a3b7c53f25111d9e32d8f60871306dc1c4439783560e5a0ebc1d72129040e081935e8d8f0c846b241eb8d8e07aa3a0c69323411c1618f904487af0f341eb85388c0b08bc119820d119117ae07f8c2e8bd303fc89745cd80be41922e5c1c32635004615380108367076c08d81b3032d169e351917e8b3716bc2cd85f68a9304f409d860a8a130ffc24e44df889a111c269433387ce15fc9a2421d8b0a133a03fc07f1626443426f8b2900fe2c4c10e807f1626178426f87f31651099e26f8b2900fe2c4c1338aef0afe142426684d115be1b9c41487671636137c594807f1626099c577857f0666330c93c91ee8a13137c594807f1626099c577857f0a11099e4c3826715fa137c594807f1626161437388310fea48a45178ade84cf137c594807f162615e436086e110621fd4133922915bd099e26f8b290d8201fc58985790a92099c4f3450986661424566426789be2ca437088310fea01fc58985e300fe13341334549866647b226fc6471642193c26f43878cb62dca0c8c3870321151e1ef8661191d14969db82ae87a71844328433380fe2c4c1e98333043a2ca226fc66d164d0f4e1998b290fe60f4a199c33325a90f4e03f8b13221a1782199c07f1626193c594821d06650e2e32d83030bd63d82199c64f165201fc3b38b130c8a2c8484288310fea31e4565432b8a7a173a133c3fd09a61d9a10ec585130d080e2c085e08347093410e407f80fe2c9c03e832a83230c5c1994155869a0526939837080fb01f42dd888b0292) (ReplayFast.packedGroup 6 0x3ed242bce93037d214608083109097406466a483797624312003c0071379208e003892c901b001c4d045cd800e17322a4c0070a91092e003824a8c17001c305480b800e3f923f4c00722251d4600392c48e8b001c9b64741800e2d3a303c0070c0d1cee003923c8e5f001c96746ed800e4832368c0071f311b2600391588d77001c9594693800e3a7a346c00711851a2e0038bc68c27001c5b845e5800e48ca2d5c0072259167e00391968b37001c8294595800e28da2afc0071b3114860038d428a13001c6d04505800e2cc227bc00718d90e2e003873a86ab001c3a2432d800e413a076c00701d90c2600384f68077001c01d42f1800e3f5a176c5bd24550b8e1db827885bf0cec39942678cc2272211ec3e706661a2c346880b0c2508ee3fe8c84835f160c0d74231816a26b40df84530b5508b633080b5056907ee01a905a835f1ff4663414d8cb207ea072c339260903861fb86e480e70e240db813f0286047c83a404980920a3c10080a30e5e20da038c3bd2739019e08491f8805704640b340299946059a00fc55f1bb5001e43b801f000e191c468401f803e00ac003814d00ce3d8c1aa823f0c9e19b447a401f805601c400f8067000e00a47ac8145029a16547bd82ec80e308f4003402b90a20534033801f005201f40a6802b0b5e06bc29d800701ca038421f85d90b3500ae0d7822d00ce001c1aa814d0052007c0a2802b1f9a01c42bb864705c501c644280068057007c0338007045a00a40a281af06aa0534015807300e207b48888ec304ce443a116c1af000e193c11687e9029908b600386ed0da208ea0d7c2f1000d0536003814d0b76483c449402b800e007c0159122829f0f141f6407180ce01cc03883bf035d001e0038876825f3ee43158f8881c715e481f40759ee6398412e8f96800f01d400386bb110e224a069c25b185101de80f808280eb001c03b80e501c21754462807511d223e447686bd0b7e488203bc8e5000e231403b85851fde20c43fa8cc9117d01de364886b10b248842df885c80eb019c03b807500e6224c52186db196a0eec88e402d8cba1422003c06722c6038c00383030cb64c5c016814f0e823dec133402d80ce192c069801f0b6616c405c838a800f038c3258029045a038c27a85b10b5e04bc2c985e50b662dbc0709337003e00b4207802b046200a40a080e508d601dc039911121263ae47698ed11dae3b5476280031db611ec003422d845a038a133c07500e20b7c1338de904b637b2133c25d04c23b72116c69304ce007c014813f005608b48b1864b0d06424c184911119061bea184d16316f9099e00f80290d2604fc015822d09ea0394070864b21260b7c8888599193a176420940e380ce038c0f6886c829f458c00f802b17f6393a071c14f113e2144184832d00ce14142cf801f0052067c09f826701c60efc16f4267833e425c2cc85af193a264447288df119622e41f086c11482099a071c01f0052067c09f916301a601d4038852101c602e433086fb1832097464340e380ce00a40cf80e100ea01cc0718195063a0e649a5865081c7019c071802b257e0a0c814452180ce067c069801f0df214822cfc01f033e019c8b180d30d6e197c37d85218b6202e428fc3bf056d141600f806700520c248b180e100562fec119865f0df64cdc95f837d11450cb6428832d0612067c015801f17f6458c0398071005204fc11981af0cbe2e2a196c14f113e28c403a806700e60ef41a443098706225216fc07500e23b2c6f3825f1d9d05de76e8ded04ba3b3a0a7cd6101c6034c03a807300e20c242c988510bda053c49381531e2a380c12f825d1e3e3c3418682a70892110c1248e851e5e3ca423d8916829f15c45cd88290f9a16642c9806701c6034c03a807300e2053c0a98f151c06097c12e844908863c7c78681ed1e5e3ca418682a704923a1423d82de829f20c43a888290f9a176c03b80731232148428f814f0a0a3cac196859e829f053c0bb451f80ce04c40f688748a0b176c0338029003e141428f8ef68b3f019c2cf83bd1f41148603b807500e601c478a8f831c5a3e2c0a7816f0a0b12e4282430990461fa443485210cda0c24431452190b6019c03a807103da21cc29086b90b5e212c430880d22122cfa406c8690d86019c8b180e301a601cc16e830d077a1bec40686610556224443288571d0a11ec520487380ce01d403980711c3a3cc41de8890909700a400f813f1951208e43587e980ce007c0398071035e00a403e469383da019a290ca3d10b615d442c451f83da0502171c88112320b8c47442ed80ea3f3477442e380ce01d40398029003e054c78b8fcd00fb07b409f406780fa2dfc03342df92162434290887280cf208c03341159e463bc2033c06710ee01f48b180e301c201c408a93891c4e0b8c8bd8e42822b045443b807d22c6038c070825f04ba1fa43e7917a822b019c43b916301c6038403a8d351eb6451c1718f7c80cf214443b916301c60384411884b0d26451c03387e904be098449b406781c6458c43b80e11046212c349914700ea01cc03880671c0202366fe825b1bf5019e071916310ee0384411884b0d26451c06981f1036e06ac0cf8f1910a222a403b807500e2019c08a8e2b1c5e383c6ea893705da0b7c04881c3011a1c9c3d984ad0a3e17bc718411581c6458c43b80e11046)))) (q (q (ReplayFast.packedGroup 6 0xfc423a88a1044208e4621475d803a1b0c37088310fea20a4402875c8f1f1b0c3708829100a2bbc511475d927e28845148a2315de48a450c4733803a1d7238cc3fd09a5080e09e813b0c0d0076325801c81534c5c58980a91b1507ae2698693002d007600e91f7003a2c2439992c913062bac36186e1104e1f5436f835f03d62be41018b1b161d080e32d86c30dc220c43fa82030bc60de42dd84cd156a185c00b86ef160a2b6c38c847b08ea360447f8ea883d7260c0f58b048e67007458486c30dc2209c7ee86df06be1ccc4fd865b15fa2c3c45f8cd68e67007458486c30dc2209c3c78af91572268c4fd40a9888a05f200ecb09003a02a439986c303ea0e048db91f30dde08ec4ec8593236a298a399c6c30dc220a43fd907307c2082641c81f4815327ec5848733003a1b7c1af8b1b0d861b84414880515de0de410480a915d208ec56c40a98d861b8441487fb100a2bbc83988310fea467c2f185bb01510826556823b155502a630b80a919922b5a054c3e108ea082462180a904d24a8c0fc48d1943608ec50c4733803a1b0c37088290ff641cc1f08784803b1b0c37088290ff62284584801d11a21ccc1c0914a8e671b0c37088290ff6228410f83810e6627740a989488e671b7c1af81f5070246dc8f987330dde08ec53189d891a31ae40fa85af236e3fc440341918702252200ecb090d861b84413878f105225d4468897b149600740c84a4b8dbe0d7c32d8a4b0e062a9c444812b0d112a9e227817c8e67196c65d812b0e660ac24bdc6c30dc220a446888050dbe1684553897b047622b4577897891a323445724aa78dbe0d7c56749758d861b8441487fb20e60f845538af7115906464ba819114924abc50a4af78cb62c4a553cb090b6e1b0c37088271fba1b7c1af88ad106e2bdc5908aa713012bde4138fdd15ee186c66b4b2182a632f41c34b1b8b26292e8da8d8b1111285e50b822314952c4e98b86a911c52c263228c7e96070e044e94afda62e16346c54aa9862e2aa2579c6c30dc220a43fd85b710320f848398ab08e6705a40b58d150e66048c01a80e728192bbe97185fd1eba2b7e10f83e10459234640292e30bfa3d743fe821f07c22b54116801d11a12b3e42d826292ff1664471850f08de3efc4bc845712fd2b362cc88e30a1e11bc7df8ad508ae2bd254ac22d15292ae64c1819115691aee07586ba927f24fc4034193805e064a183c659060d08f62bf823c85c716e4171492581ea24920acc0fb02b1239629588e4829b13bc0a6430f85a60c3a4cec09113391fae28787ea95472a8c8a2452d837214b40a142598de20adc12c82b49547008c8cc86f30dde014402988568e771bbc39d4a9180d234ea547c03722410a2615d828891930b0446446bb81be1aea20cc175083129fe07f933c85970b2c8c64a7984be460a53ac15314ea2bfa41bd2e1106d29d656a922915ed25d61bc897493f72e64456c01d124d08b611688ad1359263e6c1807e92bf0dfc1bc895e8b5b16b44fd498d931a15d42c1898e931b26342be8b7894e7196c98b4a69804e02cc030909a94cf01842074a5b8dae1094286858f09e1019605880649487087c9714a3d884a1b5c2868677195d21b6436803a946f16644d98262921b0f7c486423187c208c2518c3df12550bb658a8aff05da2c2a501cacf06f22aea461c8c3159127d6333807e93ab26641318ba2927b250462b893c938f470403f4313854e0c4a4d9c16925c214448b046278b1e189a2ffc5ff1796160c4d94921924227544e349db92ca0e0c4ed857f13c127561bd89d493db2bfc2be898893d30e044fa49bf8b5e24da233c467262126f679381731c89218637788609377163c65749a38d72196c37787f710c1228e1fe84a6904704fc01d83f310451bb65ed88a2832700dc01186ed0b3e09d40c980ec923315a4215856e8d7f1afc48c4237846e16fc5f349a186f62ad24bec9c50706280a45ccb49117125162db8936927f0f7c493493b95220dec52349378dae10942c7850d0cee4baa496c0370a2613c2495cab506f6295a493cb3914fe292a491d1930acd24861c1837d1491247e1c189c492331b043618b52922f19845c0490d94ba0dec55d480b8d72202a485ca5d070627a247cc11927550406080837691eb29641bd8383156e0f7c4f248ed937e2f442c289a891d32b8403f84571615239608f8b0c91bf039c06a830c89f7035c07584fc89cf13ec2738a8e818f031c04548d195860de455748cb81ae02e2462c6db0a1a0cc2461c379156922fe2df8b04917326ec2bf89a291530fcc34548a397ca2fca214c58f0a1a206421492ea913f28541bd8a02912b035406c85d485eb0c741cc83df05e9224e89b93b285eb4afc67a927305e90cc635c86b30de614d2063c331018d224635c82f10e810e9627284f901d90e8e1d183a501d9221e059909a910b15b415a488185622404159476582561d9243bc161027d21d699685348bbf1af42ef487390e625ec2be8ae490e715d42c1897c829305241a9486d8276208a435c66717551b1e3638e4890d30e84076486592563f02431c3e11073163441c42318b7208c2183c30720b921861c383de90bb15e4176480b8a1a202a135c26b1885216e0e8816a90b32164104c20908ee11d475342099f6611ec754401f803e082423a847b1bb921667558fbd08f2) (q (ReplayFast.packedGroup 6 0x26c04b80d101ba209245dc0310066183a3aac8bb0ea9015e02b900a917b3974717825b1c7d1b3e80c8b868d9b0ee492d431380b60c4a191ca0d140a281c1918a088a0314042b9924a8d971b345aa86cb16c51b3636686cf17dd22ee4b389690afa29f245bc4e9254d21f62dc887c87630ddc1d880d90fa9006e84d8059003602dc24e80d924fd22b64538ecc8bf317e464046c38d860dc2441c4470a6506460c8849c8bff2cd45b443b5a0b217fc1da486b8cb213ac431c3fd25ad17fe073827d27050ebe1b79383075d12162ff8484909f03ac947433f867e0e4c5cb8b64906f4dd41584821937a3ec23eac42708a11e3e2e78be31f890b2616489c28efb1a94358856f8ad210dc2b7475d96ce15aa3abd02d09e200dc91b4741910624d477d473384be3aea38ccde704b637a2384cf4302de3c02165c25d05951b0e80d83488d233e240b98f148cd719ac8938e2704be3da2335cf7d141e3d6a30acf731f5a098473041158c2a097c08a46159dd205bc78b428f9ea63a641478f748c0f035c07381f28b5b07cc073830c8aeb010401f8002844b2f845f485c50449142e08584fc873b181c309908286bf16bc29d8ce309ea29ec427890320f10d6e692860b0e810cbe23a847b1d690c8e2ba823a8463417c3b9812d04610c6e04d8097056908862fe8a4115be228210dc50b18ae310c163877c83234bdc22840a9864609dc040c37527060ed200ec07f003a02044b9401d810200742c180a903222d041c089ee832302a400e85850afa02040c8831b04360c64110431b96862d1c18cc5af26f10646054801d0b0a15f404081910436088441c83e10d7a29044f44221870227ca10dc57d070227c20c8cb43168e26fc5a640a9803a160c0548081152d02a600e80810afa16dc0549379153102a600e85b7010215f42c280a9032220e41f09331153d06462be8a9881532d6c5a889371032086c5ae40818322088404080a9063102061108191063202041bf86730c8225b2040c19104420c6436186e310521fec040837f12d617f4197896304f2257a18cc977044300742c180818102064490b408181020644110897681530e041bf89468103064400e857d0b0a02a418c80810b5e4de400e81910afa0c641bf8a5081030204201878507020dfc4e74319815200742c2857d03220e7433585b70b5902a636186e310521fec1af831b003a15c41af857d063230840cf86df06b61fcc054435f832224fa18cc01d0b0a15f40c88ac70d861b8c41487fb158620e41f0907317310a464a585751299064618c829103210c66148801d0b0647cc18c801d0afa0a442d7835f0c2a4de4320864b15f6199457f46158d861b8c41487fb184220e41f0907323ed0d7e18c801d0afa0d7c1cec5af26f22b0a1afc319003a15f4361835e863300742c2829123f90c5e1c089e085230a443338673131219144c242918c2a00742c1831706f22ab414886b7003a0c5c18c85b30b063fc492f4291803a18541bc83170b061b7c1ad8319155a160c36186e3104e3f7441488050dde2bac2fe8a411fce2b9c1f0821f19ae199c11685bb15e22b4c148888908ae360218cc5850b062ba218bc01d0afa15c42db8317063216dc9bc88bd080632a4471813d0d5a1cbc114812486334de492343178b6e00742be86df06b6067c2b887190d221fcc3ae80a9137e0e72054c6c306322be418b80a88d2300742db87190afa1b0c37188290ff61b7c1ad819f0ae20d8c3f98319063720e44df83e120e619cc58c43198d861b8c414879113662be456a88b7117617f40548a411fce1a4418d831907c2013c1f188e30e12143c57a875708de115c7ef8d4d1e591c662c286c30dc620a43fd8571248e143429983e120e62c3a30ac977003a160c5608615003a16142be86df06b616dc399866b0eba1c62399c61515521b0c399875d015221ac5d6475d8fe61ae44448a7b075249840454733803a16145634615803a160c56086ef003a16142be86df06b61ae42db86150cd6222438cd3790c821c643328b9e8cd74de45ce46158d862b1c1afcac91586218c52040a98dc620a42fe8a4110420f84335401d80fe02a400e9051152502a639980a9003a2c0a054c0a9003a0d7a054c64b003a02a41afc667154902a600e80a9153e1b9c41488050ff617f430a9073152e087c1f087fd152902a636f835f003a196c37388310fea02a454e8cc915351cce00e8a928e3316bc2cc937913662752110c37f12b900764fa8221003a0bb632089c68443088400e8667242506460c889768443007455886c30dc220a43fd88a1003a1c6411182210cce1b84414880514ba0bb457842218d861b8441487fb20e60f8411086df06be1d74399897e8ebb1b0c3708829100a2bbc45647338d861b8436f835f044220a43fd907307c220e451b8acc8e33088436f835f12aa1c64399878f11591cce36188d08e331b0c37088290ff641cc1f08839146e2872335c4ff11c50fc615a9281056d08860fa801d0e66088436186e1105220144aa893f1312260c4c08aef24da13444bc42218eba1ccc36f801d06be24fc11086670d861b84414880515e22c74176c23b15de2b82110c37f06f21b0c37088310fea20a440287fb0a3216dc579883705da49b433284cd0cd61c6453a8f31088610dc2278f291e56380c0228367078a1ea48a8876307da) (ReplayFast.packedGroup 6 0x20c43fa86e1060e128c4908fb712d6276c3bd44a3875620a43fd87b6860f1b8432c85b109de0c1c34484a312420bfc12586168f6f18443c1d14b1142279a3bdccc912991dce5858af1162a15fc664475586ba050c46a8c90874b056c46781d30c0e0e9456545e38b0a178a1afc59906bd1b8618b8579843e1af44c743e98d62238a18bc31712ea47d40d4897515920c5e0d4831725590a0e14183f0862f1d540d491ab063a15e41c091ef0ee6277436087830ef60fa418b45798eaa06a48d5831d0ee62b0c360878323de1dec56383e98af23d7437083e9104e3f7441488050af21704062916d15161edc1c28d0718851dee3c191f30d72201c8d585af1fe2484c33391ee8ee706a40fa81a923de1af452083e107ce20e48f945f9907217e4841475f814e2ff486a47558352007230dc0fd185e11421fdca5107062772038d0bd00e1068e30681a281c3143c07043e3838e1f72199c90d121501c6169807080e701640394289833e09c211dc0f7051100463f08010843716846c441a9835208ec10d83e307f601fc19983ab10521fec83983e10cce2c543c28aff0c33170491a43338666319a1fdc23b035207b410d43e3847606a430c807e85434ae42ef421b875620a414282a100fe186463387fb00fe41cc450804f07c60fec1b18667162a237403f88050f2223a4585821b205d18661d58829100a1e9c134867318864a9422b92f08667199c58a823d15e10a86150833300fe0eac41487fb20e60f8441c866715fe479447186b10ea90cce15083ab10521fec03f866715c24dac57842a18606196c513426393b20df455541a9847625d41318adb03520a8403f8667163a196c1818767070e15b45828d8708ae1dea150c1a912ea2b6c1d588290f22278c1508b0f00fe0df455a92bf160a05ec97642a18d7216bc03f837d156a3fc455841a992ea2b6c1d588290f9a2bac0d48b0f11722c1491885df08ea1dca0d4c1ed12ea278c1d588290ebe06a41be8ab48353278c03f8ab1257e05ec3b3809f213206a2131c263047625d458782a1153e0eac4138fdd0dbe0c0c196838520c62c12131c23b03da25d436f8263054327d458e426394460c0c3d38767260a259a120c8a100fd08ee11d8241075620a43fd826305420ccc30c83231431186630d83ab10621fd430c8a21113e218450f8a290b7e25542c288c68eab0314585461b875620a43fd832312f90cce0f683328c330eac41487fb06450cce4ba824104c608ec15083ab10521fec35e8383138a452c79e8fe707c21a3c41c88e313ba1ac44ef85c513ae2482150c2a114aa21544ae42a183da24842cc82a08477098c4ba823b075620a43fd8899064722bc03f423b8d7a2934527823b0b062572131c24112ea295c4f58263075620a43c889a1257e2b6c575817b160a347403f426383da288c1d5882f0e2e0ccc56d42418646098c120861912fa2864510889f10c225145148a1d09a2038c50f461992ea098c191861b0d7a273c30c461b949a090413183230756209c7ee8a550c36248449d894514a21ffc524461b8482098c19183ab14aa20c43fa86df126e21844a287550c36231c52e493794aa252442ac93714a518665118adb075620bc38b8a5713d60cce58786191342218458e432384c625d41918a231432288411e8a1a864725d413186bd0646273c199461985d22152199c975075620a441887f50ff61af4527833314da15fc6648a6a86670ccc1f38b010c310c8e51889c314ad098e131832291330eac41487fb1446286c50c936b00fd098e120889903da098c35e8975139e27aa131c1ed0b32252436f835d12ea26fc4d982631eda15f4528426384c64c8a44cc97503da0eac41487fb0d7a270c52b889912964b6c4af823a93870eac41487fb13d63cf41c192db07ce276244cd14b13961862120c241138622644be49c38d7a25d44e189c7139f435c03f49c7923e29624e1cb19123f19cc03f424184820c8e0f6897c848325d4191891f0dbe07b44f586510ae20eac414824107c20d7a48fc323123e1b7c1ae89c70446270a4e3c5991ed9270e4ba832303da247c4e186df06ba0eac41486bd0482252468583e125c620e499192e10b32098e1318a5093870eac414824107c2264248fc97503da27aa44cc3df113d0cb61ae83c0864723d40f686df12ea194436f897506ba1af44af891f0b260c8c4e189490b26050c227868302fa0ef419680e902d617c437d8c3513a23242196c89903ce0cb24e1c44f167e095c16c83c0923f25d40a186df06ba3db44e18ef48647247c19149c397ae0e0c8a549bd804a0952120c7fb048218648a5838314b1265607a899493470de455f428380b20a0a4c0d1ef0ce649d24bfc24d06a5080e3568203174d1b0e30393b6881b1b6c36143fb8cce47921cec40d07f60e72150c5af257e079c3cb916110ea0a824bdc5b7004604f442b434983a20d220d1c31f034525e61cc8f5092ef10fc63d41258b6e049410191d091eb01fc33988f492cf03f44b349758c9625b64fa82ec92d7294c1c189de84872a941218aa092d301fc3328a2492cf0d7459f496395e2417c585495f9292160c96d494992ba0e0c4a4494d870629524a5c3831499251e36d86b30ad60cec0454283906e0ddc06b8282926f16fc10e493581aa498a468c5e5094d21263168848917f15b4226849e904b))) (q (ReplayFast.packedGroup 6 0x3e02035c10b1f0e04247bb80d501ae03642828e99020a38b425783c908ee01ac4da872b0e4e44dc3ce92250b7a1172035c0d71151004e7c5806b1f0603fc0098e988f8b11cc23d90db1f010f6e2238f808027004c4ea434789aa11cc86d4013811e01bc0858f87095e03bc06c80d51a3e348416e82c102b21f1c3e287c322ca457c3d9801311b604144ef81cb1efe3d2c71689951e2a00fc7c2812107b611cc23d81651f020d1c74b90190ea1277e7168b3f274a3d4a4ebc4431f1101ae4eb806a93b740b47c249d7858227560848f76939710bc716406b80d60f5607f8e9880d7042c7c38f8b095e03bc04783d51e2a01ac0e587b31395273e2348f84938f10ac7c443d5811e042c7c38f8b095e03bc06c80d701a2041439b8e2d00d200fc4ca8f8507aa273c46d80131e963dfc4ea89c721c927560908e2d007e3ddc0858f8701de034459f89d50f721c748af89c707b527560908d1f1a422ec480d86db0aaa15747c485cd13a305d476f49cf82163e1c07789cb8f8613544e3c47b135b10b47c049959c5a00fc0348f77011e042c7c384af01de035c23b899509aa4394142828b0f862cfc7ba88db0026363c7a5836d1efd22a6142829305163d4c6308f748903456c7ba440b99ce3d2a1ffc4331f050fe62248f8887b7029c052828b033e368c7ba43518aa23c52115c6b50a8d07ae45483c0802f092c1c58016824b184c1a840ed816a16e432f86b701da273c01c8037004e0fe40f589ad1ff617d41ed86ef21ea215a076c0ed21be0ffc2dc80b50d6e151c70c8fed1ebe34dc2059335006e272c42b40ed816a16e44e38125045618844d684d3097e07a40f186c901da404c13a8481037e273c01b83db1395273e092862110f9272e3aa90f493871bbc7f0907c824b271c2dc80b5024a197c35b86fb0d521a7c35386ab04b23be44e18035161a06fa4e3c09d07ff0ffc4d649c584ea0aca277c6610bca13bc0f549c38d6e188c37886b2936f4264370882c936729c43708b368a2b15942b385150e711a86350866a840f081c4ff48ad878e11e41fa92e501491b1e36388ac9333009498e47ff81262992206c99914550e661cc831d081a1ffa4d0c13d05e1266658f8a5e8d1f0eac41488050f2216fc22b888b205e322c1c2868f02f64b641b9497f8d621a8c4bf49919ba6376412d8dd48aeb15d490041278d6640640938750931f03fc60b497d80de0254259913e92f311ec1e9c7310f921cac3d19137078a0d9c31b83ef0c4a19ec1e9496f942e2b224b5c8950acd259e031805d07e1195e71d8538896f3f447cb8fcf1f5a398425b862b8c5629e2140c22f0d6e195c4b387f70501259e1ef828092c3197490a495f8b3204a2451c4e911451c364ae870d21f5257625584751069256e0498f9a928743a4863854509724e1482548bd83f64062366c2ad0d9921fe0b4816b004603548044483917a3eb20cec48303390b9643f82e512c122f64a18f250a7e3c82350c6a112b6257412d88bd0a8637f24aece210a8637ea4adce5d04c2097c7bc44a182ea1284177c1731d750b9617782e512dd25367b98fad04b63e5a43fc2e905ca2662350c94d0a863c2c3508e00840f21fc10343119dde38e40b78f1c81bb0374068903d14760c4241fc9b7107e05d40b88e048cf319e44abc0e712a52556982918b055d254e0848310929b22f47b2494b897a12ec7dd4065827a0192441c44f1105252633e82248d171a8c345493ba43214d249bcf8309723e2a486c8d50cda115247ac1ed03150bae4ad895305d6255a304c59d20d108a632f86090452188a356c6ad24160bc229bc2d70a6d23762858450880f1b6c46e4125880e0492453d09d01d91a0e34186508e5f1ac418f832110ea14d4397813e8d8f000c45382931dd90d261a486c691d34aa44ae48dd864243020c2c16303aa061465a48cf85ae1faa463d0bb08dd22a615982b7041a25e244fc58f0e5e1b5609e8405174d1b1e36a91288d171ab435886c6881303843458409027a14ea44cca5f06f62af2433c219106d064e1d1819280cb102403245c58b8a455a3eac0d909da1f52430d363029d215633082a9062d20f604d80970565209e057897a849302cc20082488fff0e642d447dd813620f2397c8a90e5d1ede83a886702511b860ad801c89df16e405891e2851b13b41464481a50e41ea0adc61702b60ff4056815b0c2e13bc26989ad0eaa12021dcc3fd093d056e05686170b7213bc05a815b077a434480981791c3230ec10683b917f5056e05686170b723d540f184ef0cc202d436f861106ba056c3db82fb0c721b2482385e5002e131437086508f6f16e47aa8611202605e48c4868d041a00ec200887c8ef71a342e647558886112426944ef89de01fc3bd86670ea91dee32284ef11e91d5648680ac8dc331bc34f808b098a18ea346c0392471185e2bc81a889df07b405644a3845e06a2056c0ad00390c1e1fe8306882713a41fe841311c6264492090b5093d0c1e7f188e2815b0c1c37084a3015a16d43309294815b1b841d5830700fe20a43fd88a1043e128c056866710621fd43b983ab105201fc25183070dc216c433090870cce1fec450821f015a1b7c3aa40ad8dde233c3d3876704ea02b456584e1092a1a04346869d101a0dc2251c30700fe199c8f286e109d62b2a183c3071a16199c48543078756) (q (ReplayFast.packedGroup 6 0x4a7c0f4d0b500b206dc1c484d90e1507167168175086e3e22092c0151a3e34840928edf02ea271a092c7cb071100561028f81002a049471684430d21049610283da805f44dc4cd4015802a04940178e2c824b07440b3802303d100be00a91431dbe08147c0817513ad00560e882051f02049439e8edf002a15547c481751395005674c8125059212c407a8f8300de074439e8edf008e2ec47a581a102ca043c01b8023006a00bc7bf81c516be3dd4167859f002900be0e88165005e0ef44278508824b3a641028f8105920dac1cc819f1dbe011c29e80f5011e347c2238e2d00d205d47c485550a9a15447c18f8b126e396c7c2809d079e0f540388f7f024a073416280630f660a3c6a743d5833e3a6476f80470db6347c69082cf04320f5420383bd06da28ca203cf7f0b52073400a43d5859e067c74c8edf008e3d2c0df81c70b662e347bf85a900290e6676f8407064e074400981f107660ef41cc8f7f0e2a066c18f8f4b034237247ba82cf21fd0dae203853d059208147c08e991a3e018422383cd06d602747c289b11c5a03d46ac872b226e10b49128f82879b38b401f80610a7a0f3c1e68f851f064d54815436b80c201c409242c9840a3e0474c801308c238b401f82c9033e0dac7c4869102ea3b7c8a183d50a7a2a3c1e68f851cb63e0a1eac2c9002608147c084611c5a0dac7c481751dbe1a448a187490db614f408c819f1d3200fc2168f831cb63e14472809d1a3e34842b285cd0b7a11cc97743c39ff21dea1b5c20508b90ba608c88f28593004c1028f8108c238b42218f890d2205d49998ede853f23b4164427b81ea4e3405242059d3209ec17484b11c5a01a423d80f5011e347c69080711efe08141428ba50e62457c3e4883509ae176c33d867906d643840e081d123963c5434882c502de0a7c76f852d0df50dae1428ba50e4e3dfc25881e3059a3dfc07a808f0f6607240e28f151e9604845d88715063a3a4a102cd1f00e23dfc2588e2d00d211ec07a808f00260dac0cf8a0b0e4e1cc43e484d70cf60c3446f82b9059e1ecc0e481c51e2a3d2c090820517610dae68f80711efe12c4716806908f603d4009836b0f8612c407a808f059a1ecc0e481c51e2a49cc7a5436b906a135c2ed867b0b590ba674c8f7706d61e8c13d8f771d320ba41b5c47b0f8e466a174cf771c5a01a423d804b07c2023c89b91650f322cfc1748edf00be0f0c1b58f8307aa450c2ae855521e90f5621b869086d73b7c0a787ef0a3214f40a0914303560daa1e1cedf00d2046408d836b9e2a3d2c0e188c885d305d40b78f891e2a09b41e287ef07de14f4308918919c909ee13d8e98852b339478a427b889e10ec7c48c891f0507a6009900883b311ec31941278ada3a6200ac08f04f60a1405182cd239d004e00a8012824740cc5d240ff88f64ba45054015802a1802035c4391f0500ae7c482950d2100560858f870a7a00547c0802b020a38b49ad871b218e43a43f78f830ac23c5403585cb1efe3d2c9ae83971dbd00ae08280151f02042c7c38e2d01fe3e0c01585511f1232241ea402b8a7a00547c0810b1f0e38b407f8f830fde1ea48af8045078a0f2c01586a50d62036406a80d70ad6141474c847b05d103fe2a785610d2100560858f87002a0346256842d1f05005629e802b02163e1c00a80d11f12153c2a88f831e2a03fc2228e2d0106407c2f685cb1e9607641b581e91ebd03fe222802b1c5a05bc76f811d11e5034600a802b0ae203fc71680d10d2205d41a187491dbd03fe2b8802b0d4a1ac407f842f0ad503fe01586a50d620d0c091856109e1034600a8e2d00d714f401580d901aa035c2828e990f721c6c874806b1e2a172c7a581d906d607a4934406b80560d0c0918a80802b14f401586af0d4a1ac40858f8701b2035c0688d1f1a423dfc07f8e99020a157c7168f77057e00547c4806b038a07247a58f150ac23e0c14a87b90e36431c291922507863e14279812708e616f214ac17517623b7c18e884680d738b401f808f005603bc5ab8b3f041e34ba00acf7f01a2036406b855f1eee0afc07f8e99020a38b401f8069011e14f401580ef0a9e15447c18f15039200549138b5702de1ec459f8edf244a083c08e87511f0900ae1ea81051c5a0a547c4801302163e1c06a855b1f0201ac348817519123b7c7c18561005501ae03580d101b2004c06b855f1eee04144098e2c8ab701ac06880d90026035c2af8f77020a38b42ad881391524e622b1c4ab1f09156e03580d101b2004c06b855f020a38b414a8f8902163e1c06a8d1f1a421a440ba8edf005604642b1855b07a217342de406b8026042c7c3847300d50b8668f8d210df50a5622780ff1d3210dc7c180131c5a0b8422e80d101b2035c2af8f7702163e1c14a879905d21f1639887c923350ba606880d901ae157c7bb810b1f0e03bc40982e90c6e1f1c89b8dc10b8714f43f742958e3a457c14a88128b7b3ddc7a989df206633aa170c473002603fc74c810b1f0e01ae23b8f8508f64bbc7c0401382163e1c7c580130bba3e24035826d886e3e0a035c0d501ae03640858f871f16141474c806b1f0a1f1406a80d701b2141474c81091eee22a406a80d701b2042c7c385051d320414716803f00d204247bb85dd1f1212bc07788130e561cc489b91650f921e6426b82e104da170c3f7845d8886) (ReplayFast.packedGroup 6 0x2ec0dc8f8107963e0c0ae82a507323a621e5c015087638b49ad87250f920f2c4ae8f8508d211cc25888348733053c0dc8f8101763e240158f870a3200541cc8f83087638b49ad87210f42161c1e5c5dd1f161324807439983723e040a78f8900563e1c28c801508221fbc22887ad0f42161c2ee8f8b03aa06dc9a041b98176053c7c4802b1f0e14641fe83f3088e10b47168f8303720b260ae80150f721c843d080710b0e3e142ee82ab89e63e2a05dc02b002a14f451780bb1f060aac3c2844707e638b41c48e9900e20b162378f84855700ac0a780bb1f0628bc29e8f891f0e146400a801306ee3a641528f81088e38b404187a10b0e17747c581d503e50a963f7804b08f6218205dca2f1f0e146400a8013087610b47168f810f0a01149ad846906ee1c747c288590ec602ea140c49f0e1628420aec53f0a863e2c47c8f14829f00ac7c38519002614bc7c0815d08e6053c0e2c89d1c59053e00a804526b61c743b1814f04d905762978f8100563e1c28c8015086e3e0c1e281c5040a38b4022815d26b50816009889c838b14bc7c0847b03730e2474c4195a6b611d41e3815d9f1e1c72015c43f00563e140648f81078e146400a853d103206f474c804b08f20fb43cf87a5218e1c9491287b91f0610d471640c9802a173c4d78f8a805700ac92740bf8a361622015c02b07fd02ee1e383ec80932f8c37086ec805700ac690804909222e0204cc54300e34dbc3dc40499f1200547c086e50a1a1c1c1cb91431f163d2c78a8541111e1dba015c4730a320054690844b0a5e38b47c0804508623e0c0a787a50e4a1ee49008e9901ee2e0c7bb4015817e38b406486911f1205d476f87490232074400a8f87002601c4271802b009202640d583a3032901260248f77017e38b4064869103a200547c3807109c6004c01585211eea0aec2f78f8b0bb63e240ba8edf228614f405d8e9901e201a47a583e31f0a2a3c45b402b802a3e1c03885ef1f1613a42ed80491eee02fc71680c90d223e240ba8edf228614f43a4811903a202ec74c80f100d23dfc38a8ba9057e00aa038cd211a3e004c00a8f8701763a6405f8e2d01921a440e88f8902ea3b7c0248f7700e2450c3a486db023207cc0fc819f076606e45b686bb0a1628bc6a88f53167e05720dcc0bf1c5a03247c481751dbe004c34881d103e606ac7a581b9033e07e48a18749023202ec74c803f01e200547c3839f0fd23e147fa8f8b085222b45868f8080e313d40f981b90d01012605f8e2d01923e240ba8edf0d22074400a8f870026347c690804909ea1a1467e81f2809302fc71680c90d22074400a8f870026347c02484e909c6165403880151f0e17bc7c585db017e38b406486911f1205d476f91430a7a1d2408c81d101763a6407880691efe1c545d482c5005700ac2348f4b07c63e12024c0bf1c5a03243488f8902ea3b7c8a187490db604640e880bb1d3203c400a8f87002607cc5c6819f03563dfc5b68f4b0d7616542858f75145e01246a88f5283830a1414582931eea0a047a94125828604fc08f8532817702ec0db8edf017e38b40ba8f89019300542248f86817f00542268f86817700547c380130ada38b405d81f30bea3e24348817505923b7a05dc56d1c5a01a400a8f8702063e0469081c1039e07540e981d11e963e2c7bf8f15012205bc76f8b8307123ddc239848701ee0afc7c283c7096a1e541fa4015802a02ec2b68e2c817702fc05d8015002603240f985f10b623e241bb89d0819302ec00a8d2103a607441cc8f1503ea05bc1e08b831dbd02fe05d81251f0612b400a80131a3e34840e285db073207c41a482051c5a02fc1528013017607141cc81f1040a02fc06483b31a42347c00a8349050a1bec15682ab1eee2cfc90289de873300542b681d11e2a02ec716869102de3b7c1b5c599028508160e285db017604947c184ad002a347c69081e7069238b407c8205054b42d405e925d1dbe11cc011805d02de13547c08f150f8e0f140b391370a7a1052102cd211a3e005405d83491c5a03e41d981251f0612b403782ad0df63d4c15282ab04090d2607e90031421071600a856d024a3e0c00980bb03e6074478a81cf1e9602440e0806f002a3484716816f1dbe0e245c1847311923dda05dc1251f0612b403780150026347c69081b7035a06ec76f8f4b038a38b407c816f02ea3c547c481d1017607e41cc82cf1f020f141b58f8b07963dfc1ea84150a7a05ac34583490a7216821eac091226e47521e5c1bb00821bec5c688d70a7a155c2a683cb167e016c30f82ad12b10e660e38f8b06d715442e742cf876638b407c8d1f1a421bec02e801311fa126c7a98dcb1a020a94102cf77167e4c347ba40bb802a06dc76f81c51c5a05d47c480f9035a3d2c0dd81251f0612b403780131a3e34842f68f8b0df6071c1028f8100ba23f424d8d010176277c7bb82a522ca22347ba4205802a06b47a581b71dbe071471681751f1217b47c581c70bb60104092811301223e0c10282cf1f0a168c38642cf9a4200540dd8d1f0df6071471680f9036e3b7c0d68f4b0226067c0928f83095a01bc2478e410d9a3dd459f8b5f00e23dfa102c3c501f212b40428b5715221c941f287c90cde136a0e2c56d0029049600a856d002a133468f8d211c5a04940e28edf071242d43308205059301648e942058d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3d40238015029e1ee4239847722ca3e141e7869309e608347c58f75095e0c3c7bf81cd0ffd046e044806b023604e67168015103d04de00c806b00563b7c0238015011238b40a787b9103e11cc38e8285214a04dc28c811b0c4208d208dc285013e004c08d8315051d022622380199f0e3e04505872b0e8644dc00a802b1dbe011c00c8f89026a00ac76f811102263c547a58cd92036170c7c1401994161cac3a180f50a3a26e400c81d880d73e1c07a802b1dbe011c00a806b1f1204e47c0851d141607643958019011104e633d8f8700563b7c02381391f0a11dc255827a827304e44e5802b1dbe011c00a8dff029d04e6035867b1f0e00ac76f80471f0612b413d847308ee3e141e784f31f0e3e0c2568f890cf600540098f8b0bba4e4c2308e2c80d704e4035867b1f0e00ac76f8047095a05047c0847b04f5050622281399f0e00547168a8d08b9047e0158edf002a14f42aa93571e29046e7168f53002a3ddc59f866281a300ac76f8f4b034238b407880151f022a3420c83f91f0d02ee0158edf022600542e98f8101071dbc66989b8805310b421b802880c34d6c89d895c805300ac76f80291e2a04447c08f871f12005421d8e2d26b61c7485281388053074417381d11f023e1c2ed80151a3e3484716935b0e4a1f244ae8f8525ee18c43168028805700ac7c1806100ef10cc7c34061840a38b40308f810962061a015c06103723e24041802b0bb6005403b85190b5e14cc08f80bb1e2a150c98987d921d2250c2e5840b1f1502ee015807700c220e48a1407780ee004c01581b900c21044274889d08a101de009808306ee3a6405d8f87082200ac03b8f1501a217bc49b407781763e1c0dc8f8900c23e04041802b002a273471687b90e36431c3b7807681a3020c0dc8f8900c23e0401585db002a150c51687ad203e1e842e5858b1e960c5c08d916e817706e47c480611f02020c01585db002612b40a080f5030e135471687c7101244dc92c8f1480c306e405d8f87088238b404181031d3210b47c180611f1200543dc871b0e4243a43d080d10a32051c08c811b1e2a3d2c2a185ca81a306e47c4802b0bb6005498985871e2a14f48a140bb885a3e0c0418015002603443e3916501763e140de8e990f7207120dec48b06ed03462168f83037a07940dc8f89095a0184041802b0bb600541028e2d01f203440e084d51d323e1423987b9081e1c843d08621062e162c29f82aa83cb020c41d41c18056176c07c80d1054a135205dc1b91f1244dc05d9224837b06e4041801303820f3c0708f85185e3a6423b81bd088e38b20e0c5191f06020c00a80130382111c71681e50f8e45943dc8e9907fa0dda0f2c0f903723e24256802b0bb6034426a8e9908e60b220e0c52b0a323e0c0dc8f89095a00ac2ed80150a7a161c3ec87db218e1f1c9128f85231e131c27990dd08e63a6407a84d4837b00543dc87250f9203c401585db09621352068c08302063e1c00983770056176c07c80d0837300ac041836a830f020c01585db002a05049ad913b1069020e04181b71d3105762208e2c81a311cc245856309a9033e21e8f888107265c716803f01063e040cf802b002a06ac0f281ed1e96033c78a91430a7a03447c383cd029e11cc23b82c481a303c403485db002a17bc2e98f8b1f0a01c41f185a31f060ae442f84c109ed033e00a81c3019e17bc2fa8f8b1f1223643a390cf030e168c2e98f84819f38b40788069011e3e1c06780d10149033e71680150e361ee2052c1c3002a43a406787b30f76353415c838f064e0d8c1d38f7e8107020c07883968107067c01585db01063e24052844b08723e1c7c184ad01fd02960cf80151c5a2a342fa8f868107020c78a819f014a11cc23d84791f0e493c7c240a580960054009814f101238b2041c0830a823e2c0d58f4b005607b4025819f002a05740528727019e45d46a6415d88f617bc7c340838056012c0cf815d0f5a1cb404180a51f0611cc23c89ce82bb005480f85cb03563d2a041d2590ede3e1c03bc5ef1f1500ae68f8d2100ee00ac0ce8082829f1ee40788a848107053c0cf8077005612fc00a801309fa020c74c844d0d0e38b47bb81c1103d020e03b802b097e020a05dc53d02b900ae03b802b07f1020e02c8497037a0b82015c013010620247168f8500ee00542198f8300563a64038853d0a7e3e2c26181df0ba100ae0db805900564014041cf8500ee005478a8449086611347c48f831c5a150c03892251d321eb480f85cb1e9600260e7800880ef00ac05d8f8100c24dfc78a8f8700ee3e2405d8f8103723e0c2a18447010638b2152c4771d3106e605d89ac82af431c87484150032055a05dc01303720ba47c580771f123e1c05d8f150a8212bc2ee8015038e2364152874f1f061fb42e485a313b502ee00981d1101202ea174c997002607547c380bb9c5a02ec0f942a5911e1fba0a0c01308e611ec1bb8e9880ef3e1c015801500260a947c08061088a10ac7168f8305d219d40a090051f16043c78a854500ee412a174cf871c5a03e47c18015033e06dc74c803f0f721c6c38e915f014a35642398f8505d23c544a192ef1f150a961528397932e38b2152c02b028602ee00a819f036e02ea0dccf4b0356468a0a7c02b028502ee5468e9881070054041901f0b960e5c7a5402b829e3e240158f870a32) (q (ReplayFast.packedGroup 6 0x4e02885f50002347c690805d00a217bc009800103a207c401585f50be63b7c93b8c9d17521b6c438839f09ce18ec48640518002074400981f2809b00040e88013009a07cc028804d0a7a00040e88d1f1a4205ac02ec68b00b901860148f8500563b7c00a804101f201849008f810e4a1f2426a847308ee17ac74c405d805645847c481d11dbe005400981f102d6406c95f90691e9620b414885c703022632028c04d0a7a00040e880291f0a00ac76f80150026406c33a81f31e963e2c2d1894f0b320a22026c53d000200a47c2802b1dbe00540cf804d1c5a010402880bf20363d2c06485ed0bea3e2c7c381c70b4603e485840518a7a00047c18f890a7e3e2c0288023275501467c18f890a7e3e2c026853d0192067c00081d10056347c69085b30bde05ac0b3800b08a21a2c01b8e99127629fc47f849b081d013629e939700033e0c0098f15009a00042a285431f163e2433a819f0ada3a64225800a8003000478a80291f0a3e0c912802b1dbe00a47c283c9096600543d487ad08b6407c22f934f0b964d741938f4b1efe30ec59e404d9e2a3e0c0148f8500563b7c00a8e2d008201340419224809b38b40008f151f0614f42a285431f163e240158edf008200a47c28f83079212cc00a804d1f0e03e4900871b0e4a431c3ce87c92622117c33284d6809b17b4808400180563b7c78a811100523e147c184b3002a11cc0008f8700ba3e0423c8e9900a238b40358f8b03aa17bc026853d209101360268a2d01071eb43d8901f0e4a04cc7b8405180563b7c08880291f0a12cc00a805101fa17a4225819f1e963e240e185431372055c39f405d9e2a00047c38f8300ba3a640ae80291f0a005421e80991f11017678a80011f0e00a47c28f83096600ac76f80151a3e348408181ad1e96070c02e8f77088238b402080f7019e150c90081570e350176081805d120a23fa000c47300563b7c08880291f0a3e0c1e4806f012a0054009847708ea3a647c0805d0bd6372c2f4819f03763d2c0e1808301f203ec7168f77088a0a741538f891eea3d4c2a1800104022802041c1c31f0600a47c28083176625f416082c71eee0a747ba4083838600ac76f811100523e147c184b300de025400a8f712096150c7c58f8903aa1114716804124020b3c052871a808f08047a74029805211240148f8704da00540238f81011238b49ad87250f921c6c863916501f201a405d80831d3200a41b380cb1e2a339480d80231e96024406881c7031a3e2a068c4ad227e1ffc33782c11eea18dc7bb84731b4d032e2568029017602fc00a80471f020224716935b0e3643a48b280f900d2004c8258f8b0bda084c1258f4b057202440e1913e817f00ac76f810f02220a5205dc0471f02005405d871b26b6022471640bb8a7a011c7c08029218e43a43f78f830a9e047c7c54089824e020e0238f81005200ac76f80830a7a022405d8f8308963e1c00580f508f61fbc256819f034244dc7a587c72422085205dc089087200a2044c083013e011c7c08029002a38b407880890a9e3e2c08f901f02190226716853d008e3e04014802b1dbe00547c185750e36431c8748a2d019624dc7b88350810700ac01480471dbe020c7a581a10016112c0684083808e3e04014802b1dbe005480d8f15022206347c5808301123e0c49b806a811310c401440838052406c78a818d1f1600ac76f8111008e3e0400a8f8704da12b4035d04b0a8a1d3c3d88a2c808f110c014c047010600a42178f80805300a40cf804701123d2c0908f8b00563b7c089806b1d323e2400a89b901761cfa014c08300d63a64023805102423e2c7c4802b1dbe005400980b9090e122c7c38f810bba147405f85870a7a1504014900d1e2902fe0158edf0fb202ee8748775026d020e0358e99008e01440908f8b1f1200ac76f80131f0614fc04180b908e6121c2458f871f021fbc9b18b3a810704847c58f891f06011c0158edf01123d2c0898015033e020c1ed404782423e2c0448f4b00d63a647c484531c5a011c08d80f71f0e3ddc243938706263e0c05f819f017502fe29f802b1dbe005408183171f02147405f876e826f1ca478a4121a4c201ac74c848f091a0b82044c1371f1602240cf8ce7006e4052044c0891f0e3e240358e99026e3e2c26390dd1f0200ac76f801502423c5408889b90e7e431c92c902d1f05048609b8f8b03b6131c04e80130242075c540831d0746226a09bc06b1d3206b409b806b1d32114c0448f8702363e242ee85bb00563b7c07e848b091a3e04994851d0bee27f209bc0891f0e01ac74c819f08a6046c07e848d14221984170411b9c5a03e4023408980d6428474c406b823638b400a902d1f061ee438d90c708a601ac7c580890ba61c1c7c0853d097628b208dc44d011300ac76f81a7001501ae71680f1008f3e247c2802b1dbe38b4020801500d63e1c2ee84af24024e4c38d8725218e1f2426a847302360224023411ba18e3e142628f830a7e19b44cd40899f1201ac7c385dd1c5a12bc00a802b1dbe010490087250f920d1a035c02b1dbe38b4020801500d6480438d90c70ba63e24023c0471f0101ae68f8d210339011e3b784691f0500669b792008017002c7bb80891c5a006408d8063002a188440f828505161202005c08902720a1471680190236018c0158edf026e002c087806b1f0e) (ReplayFast.packedGroup 6 0x1b4c0d69069195e10b422384f1077e065a002c0c7009a04b4002415d80060a143ac847304ce181401e81271bd237b46f1823f01e61d7a093d39902ba04540b9873281db37a40d08dec800b41a40d6864d02860efc09380ed000906960ae820504be068603688c91be505de0bb878904aa095c09b8735004a232a093c739072a065a002c1ad0776050c834800503aa159c21d81c50381001649086d3000a15ac8348515028649040d0856d088e113409389e50e8206ba0d0c6d320d206b428a83bf028606840bb878904ae04dc7fa873501ae186a0d0c6d320d21454496864d0c9e06845418451098617bc28541a18da615ac354866123be25ac1094005a0d206b43268143077e42e41dd843b085a10cc20f8421034246140c280050466016c0d6814300060eec83481a5038107161be8ab6838325444fb89f9072620fa002c20d1a6e0b6c2828005046906863ac86b502ee1e2412a82570ab2009406b8607042a46ec81681370e821b1c5374197806a462412a8176809b06b40638143025a193436990690d6a03b40d081c1085a10cc20f8421077645a40e28739039e065c0268505000a11a411ac74115b9073e0ea81cf0efa0dc20e0c1ad0c9a0eec36990690d6a45a40e041a1835a0eec0d6864d045e41a40c081430da61ad48b481a102ee10ec0e0c92d038a13c4358837124e6248a0d0c3bf035906063c4915d0cd104b6063812d030232bc22a864f0469060632780c7121a06b483486d3085a10fc22380c70c9e19340e0812d0d6a14642868a2f25a618f42b586f90de612245d892ab049609b40c08175017d06061df85eb03020adc4c881a12295092e06381ad049609b61df866a84971ad436f824b1c4238947118e0d244a1ea48af89250bd6374a125c1750b121e843908d6d01de3fda0e0c12d2312243428681c1195d08d633688d4846305d408a405192e601444e94221948e0e4c5244215816e1cd405c42138da641a435a8ff70a2908167708de91dd23b9c7728eeb02e6177475d870d1762168c76341719c6605c442d8dfc818f193c06341e582e605d475c41bd811a19aa063c0ed03ca1b4c83486b50c8e193458c81bd05c62adc1bd8a591c323fb426f80c6837b191c83481bd15da193458c8b23017e2b7410985810409084e3fe87f1245208160f680fc83cb03b43238afa83af3b9c0018ee311e23b82063c0b50eae031a0e3d16910f5071601a8023209a1cea0dec6d30379070e15b80550c09070621684f0837b4af428683eb037710b40ab41b9a31235420d7c37d16e906b62cb864f24ad069e4fa8b22833b19b457f41959c1239842a28e58831b25d40c689830afa2be20c6c07f0cce491c36f811f10e64cc41f0835e823b00d409d811d0769061e0ae8187031a097c0ba82ee831b34cc1b48e130a8637e20c3c311022a0da470a415d82ba4464721415d91620452046c177094205740b8808c82ef05dc38c826104be3b2a0c2cec71bca097c76441818016384412d8e0e803f152c0b9801e82bb128488c41578a1a19da0a7cc1b01f603cc6ef414991720a82092c1250a75050635c8546827301b44ad4137a30a255209ac1d3030904ce2db8408824f111c45f41218d7e1b2a08fc0291655046e306863a8227129446841118a261d72086c58f1479040e4fa864f162903fe1c2832c81fb471448f8645162103b6327862524ad038e286889e81a30bf44e240cf85ca0baa065c0f501fd03260788d4511f5030e7b383df113102fe48f898500fe199c322898881770c740a440a58db6267a04cd323142502262068cfa810723a44c140778df61a741b7407198324e3c625406b884a1b5c52d858f25950186970926b226501460988a96805325d4014404d84ea0e6c1b9402980a22c5458e804d15e201843f189890b0606bc3738ae110521f343c8802880c32c2c35e804d15e226248d381ed11a900a64c48b0b12c600a41394051809a2bc42bf85db0dce20c43fa8772809b01340308051162a2b8403f91e50d1e2c2a030c06112da2c72030c051162a018457f89890b0a1b9c41887f50bc216ec3c2862707c2422c591406180a22c5442e8b0a80a301444f68061163a20e41f086bd148201fa030c31913da0146585804d0d7a0bb458e90670dc2014450181a9148601fa028c8290ff61bbc18e85f9018a2bfa026c04d00a1017636080e310f21334229904080a316d435c890b076e4792026c3ab105220143fd86bd00fe013458e88a104424b02026c7f301da0cca015c23f000100a6281823080332d9c2b24015943a088c52840138b6216cc18b400b9c1a3d1412f8f48800300044d680131f1200ac76f800b1c5a010400080291f0a005428e819500ed004e21b8000801710ec000c001089a38b40158edf0082004c0cf804d00523e147c183c9002a01c40618e99214a06b47a5811302690006009819f00163a647c3800100a203e400c405180523e140268f83244a1ec43928013033e002c74c800100563b7c00a8d6d00331ca47164013809a00047c180291f0a00ac76f801500263e1c028900d1c5a010407c801880a3004c7c3804d1f0600a47c28d1f1a42176c028805d1d3203d423b8ffe80bb03f41a48499134d01460098f8700523e147c184b300c238b2009c00100a217d42f785f31f16004c0e880291f0a00ac76f816b176232747a585a304e1))) (q (ReplayFast.packedGroup 6 0x1ad40318233041a083c10886e9088e10b40938007055a432442b4015803e00542b6805508e2193430284470249005600f81ad002a000c00580050a7a41a435a805100c61ba43108817231208bc1198169041a082c1078211085a0284359852913920aa4029819b017e0eec41f8187156615ec08a815080a7083c10692a120710146002853d0046000c29b86470c9e408c21388dc803f005400180d700e90056002853d0b9e000e02886f9003e193483480050a7a06b4001887f0ada16bc2d981430c8e002c21d83bf056e005405f401fa372000e00180510b5e16cc3798647000a14f40d690690d6a007c12a915d042e07ec37486b2803f06b483480050a7a216c0a1801f0015000e0d680510b5e16cc32380230016001429e906900a60eec1df85f3230a050c37986b50dd2193c32688bd0d1a08bc8c48ff9150600ec1428169083a016c8a48c23133a24340018741034a4e6407640538b5e179c326868d1506013422840518c9a014c02880be80a707b40d683bf20d2001429e885b0c8e002c4cb82d71332205c12a86a1009a4dc2028c1ad077641a4002853d10b6191c35a805125ee022c0298057009a109c27185f680af002c0d680270d1a402c046405384ae03ac948405183de07b40d683bf20d2001429e885b0c8e008c00580510ada305c05c89bd0d41014605b9069035a0eec0f381ed077e001429e885b0c8e002c09b80510a6a261c02986b10f2e015c3278d2f06e220fc106818700fe2aec3328ab680a3191c0d69069016e04dc0f683bf000a14f442d800b01aa1d9c350807900a2090c0a9890d0179035683481ad0776071c0f383bf000a14f442d80230d1a46e4541812708a2272418482a305b502f675e825b1d750146848805108aa426411f8264816f079c0f681ad077e41a4002853d10b6191c011800b017a08bc0298015845e0054848805108aa42640a9823f04ca05d47874053a0d206b4002853d10b6191c005898700ae25dc2ec808d01d6095a00ad32302a6014c00180151d7a15dc1498a4e8047002c002853d20d202fc06a80230b6203bc42d812d03da02dc2b68057265205343268647237613a42dd828125ee04c48a593232062316a098c90d212102de09681ad017e41a4002853d0046216c1dd883f03de0efc00580d501de023498281ed0c8e060412a8221004a02dc283412d81aa008c0968413028504b60f68023800a14f42e7802280a72f5c111909880471ad402985b90a8e04b42b6899710ae008c805412d81aa19341178075800a06b405f80fd0af6002c29e83bf11ae1852029c005035a02fc07e857b01aa002c83480751332203c02983bf0c0e0944335407580ea035e00281ad017e03f42bd800b0a7a41a41df86072372402c46b9105129901d600280bf01fa15ec06a800b0a7a41a403a812901ad01d60b4816b006a30cc07388d704a201d206ac0050a7a41a409681310b7216d40ab80d510b6035e0a18005017e03f42bd853d20d2235c38480d681ab06b409886610ada035428f4157825a0cac0024131800a02fc09680fd0af614f413388d70b9e373a096c6610b62477c27480050a7a06b42fb89030bb20eec263808a824f1e043ad85430ed903be326822e81af14f42e78e611bea38244d7815300a103562b684710c9a070a063c5770af62ba2050c7870f0215043ad404d8c8e2cb200ac22f1d863b640a98098800b0014005c64f1452191c4b440058c8e005483481ad018e0014326800b153208fc026918902d2461440b80a1017e05c41df82308143005483480c7000a19340058a99047e01348c48169230a205c6f48ee91d7605cc05f404d843e01e454c823f04ca2be200ac00515f5002e0028afb20d2031c026899904aa0014005864d017e216c54c823f002a1d9c0ce401595f2005406b88ef1eb5013683481ad018e0014005804d0c9a02fc42d83bf15f62a644ee8ad515f208fc050813115ca035400a80d703ca05bc78740d5835a41a409b82b7011a1be4223853a8143277400180a114a204dc0bb8447089a10ec0eb404d8c9a06b4002906901aa46240b4822f0cc20a14063881702521a34005804d08e60efc8dc82b30c9e0834119840104921f548118607121a403c4068003030a049c0ae82371bed014e0a180530f6d035e54c8afb14a21dc457c40d5835a002c06a86610a3d035600280c707f501363c48255230a095c8c58137004a00d406b80bf02d240242838a508017031c834864d00161e2412a918504ae462c01280d70429002e2b680c70016205c8c4868d00b608cc1078211131e06b400280c70d6a04a432785170dd224343ac86b2801715b400280c70016013406a812900b21eda06ac0c7035a050c00f408d877e06f2026c1ad0ada41a435a82df02d205ac011803701aa03a405b84271d5a198413386eb092a1142005c00520d2216c06385eb035a15b400280c70016007e1df866b011a02fa005c2d7076100160968005145e01341c49069035a1b4c002850d018e04b40268157085a41540cb86f30df228bc16b842108d6266412a84330876193440b85190d6a1b7c1dd83bf0e9219ac15b856f1fee03bc0d0801f001629341118ada8017002c0d78dfb1c46389470b86431c3d06be0b98f0704be3c2a0d0c58901061f643d0800b21d21c842e58dfb0f7239fa0cbcbb1036615ba026c50d0c9a) (q (ReplayFast.packedGroup 6 0xd7416b841d204636f442c8262807f1e14104403b8f0a20e40fa803b0f0a28bc18b8019021a163c29e800506061d3201dc8190df228bc4dd8389056d008e01d85ab268500862c780190de6206434f850d0d561a9c0dd83308033143436d803f00a625d400c8a2f0b1e00841f980230d4e0cc4237808b009a1b6c40d804b12320d3c2b584c903c2205c2ea81ed06c1012e03186db0095013603186db0332012e0b0900b00f9008e00c86b9007e25d401086db0a1a212a010c81913761e14379805f2106175c2c7850d10ee066200cc975007e1b6c28686b9004600640188097117609643594019804600643c283f30a1a1b54025813b0042014c36d86b900760134781907106c21bc4442817c809b143400c87850b1e015c0108053007e1b6c3e88a2f00321e14977850d0daa0fcc025813b0076008c010858f12ea014c01f86db0d72058c02682190db6267c028837503620ad434182ae80a31ddc9738650809b1bbc03e808b075a2022011c0190f0a0fcc28686d5009604ec026803b049a008a026c02101ba1f7200cc04b0b1e143400c853310ea013200cc04b0b1e28bc4ba803f0db6143435c86f90de616bc298908300aa02a4028860f004e0f640888019260e225492a40518b1e14340cc84250c4e4c1c97f84508097163c5178975007e1b6c28686b925d601444dd88c507d61be4379840500960c6c405805a8043163c5178975007e1b6c28686b9004201e4841808d25d601441f586f900b5023635c80790db600fc286802112ea420c45d85d701c608643d380530ca101e62c78a2f007e1b6c28686f10d4e1bcc18d83310a6621d4668804d011604ec8a983a1073e229c941880900f900862c78a2f007e1b6c28681990c4e058401086a70662498403c8105101100862c7850d03320584517803f0db61ae46928705011a0084071835b24e621d495f86f900a900862c7850d0332058c0b086270042037c88f813e811b4bac4dd86f9080a0c6c01d407d80f20f3c91b405580aa0a0a03cc17d0ed6022a03ac5b514d1014e029840300ea4b4c2c8850d10ea014c01f86db009a01e435387b500fa0fdc05a923720d901f628686b919a210b44a3407980ea4b4c02985910a1a21d401f804d0276001c36d86b926ee4c64412835b24ad0136026813e80eb014c01f86db0a1a1ae437c86f30b6a16dc84183d10c8e016e30786cf00ab009443340538b2200fc36d850d20aa4af43728caf0df21bcc3da908313321874141864d0bae18bc42491d7017500fe18e831f007e01542c7805280ab143433080b30652017c1f840538a1a21d437c85b712ce32bc3cd8282807f015401f858d0b5e1cba01fc31f00aa00fc07181f4807f1aac48b831f063a00fc0298b730c0e2044119883680a7015402d831f064200ec37c8075027e408c02983d7026a1754674407580aa0c7c071405b807e0c7c190805500761aac48b831d0db60efc346805b0df2038c28686b9027e181c29c85eb0a49016e18f831d0d561b6c28686b916e61b0c440403f80aa1aac48b8321063a1abc32f8325073a188c4c7805b077e181c01f405b8d5e197c02a83210d560e743118917064a263c35c81eb02123fdc029877c80ab1aac06d805500b6197c19290e11079016e02a831f00b61be4119831a80b7163c06f80db0a1a20642ea8057885a410a02ac6ab06421ae445a85af0df632e432d807d06421aac36d850d0d720f0c412405382c60d0c19b824480a30fcc4dd404b88861b6c0b0804a809b058436d8853009710b4965403f90220aca011c6d7084a046a00ad14f220e005469f83c0803f324464986fa802b000c1ae400f92f22e92001c6470005002e1058900800706b41df8005000614f42e780050016000c0079069000e02fc06380152012009412a8931129a17040814015820a003e32681ad0dd2193c00380030046002c00290690d6a003c08180bf018e1e0401f801f163a2a7c58c801515b500fe05f8a9715da2b4c00a8af0803f193c0d38005017e000c00380c70046193c2fd81170cda2b8200ac153047e13447a093031f25003e00181030046000c327850b0c9e001c002800f0af615cc4d4866d1349003e261800f000e46246a880050a7a41a401180030c9e24d40b584fb04ae10cc0ca80bf001606b41df8114801f001429e81ad20d2008c001864f126a05ac27d82570866003c0054007802a007c002853d138204f480580070006173c03a401fa0d2007c2238007000a14f4001864704ae03ac8078074803f06b4223800720d2001429e885b001610b4007c3bf0d41001e00a85b7000e003c3108532801f001c00a86a90c3e2dca003c0150b6e1ad4117868d1ff2001c87389c10d52268499d8b73055a083415491b900460054237899321ce1aa41c382850006001429e8647003e013421984270952003c112866d046d003e00a89c120d206b4002853d10b61464005803f0096003c72f8f9504be3eaa007c19f01ea2e941dd81ab03b21c9c611800f078e1ecc7d482bd1f21012e74d8de104be3a9201fce571f1a097c7d2401f802a439c3548387050a000c0118451132600544e09069035a001429e885b033e0eec0d587070a16081c61184a911ae12dc00f8e8d0a863aca00fce07090603cc15f91cb22be028c025803f1cad001e0d68ff90d1a08bc8c4801520d2001429e85b710b6) (ReplayFast.packedGroup 6 0x8e03180110d6e1ae437a822f0d1a2fec20784930045007e35b86990d2a1ad461a8651086611243128d7d1b1218ec0088d5701ee1bdc37a8067003e12ec0ba8bde8173097c15e93b127f502de251840c80ef01140218d0280233a8c008406780be11b2029c6b50d72062a008c0110dee1a5434e86b90dea019c0a1807700a60efc1de80bb003e0d2c1a682d102ce00d41298645235e199c46a40778212035c0f8406780ee019c0cf810900221ad406b8361271207e405c8c690fc21f3c05b8d89086e11246be8d8501f20b2c00082d101a102e635a83610172362405bc0b7017d02e62ed84370892110c2f6894b1b0a032c6bd40b78dee1bd40b981751976450c00f407780221ad435c83bf00ed019e00886f70d6a1ae437a8471088e113c21d844d132e15b40df84a72036291403380b7077e23d46c440b78d6a0d849b0939526a63622033c6b70d6a1bd44c58083035204ac03382b480ef07b447a821a80a703a407386950d3a0efc1de873703c60d3405d40178d6e1ad4024401180ee1a5434e80170022014c0fb407d8f6201f204cc1130351014e1de80768023005c03b869d013202dc31a80170a7a1adc34b86b90dea0cf40b08d7d017233ec008846d045e35446348063050a014c6bd844911e2361205cc21f002e0d1403b833d021202dc6bb816102c602fc12682d10d6a1ae437a8645061a0c6c364874520461bf42778d8d035215446c4829f0cce1c4a04cc3bf077a32ca044c6b70d6a08bc04440178d6e005c11780992202237c03b86b50d720d7467d840d0106056c57585831b12113c05c82d102121b4200bc53d0d6a005c1ae8997089e014a00bc0d5095203a405b8425017a01dc18082fb1d46189429e86f70d6e1a6434a86b50d721bd434d835d131635f461a80bb08361ea486783bd1aee036c65d8199226205bc1aa8459098e005c00f8639250a299c0f440db8176067c37b8bb102ca1cf466e810f037e298414e8d4081ab01dc75186b50d920d740f180bb8dee1adc35a86b90dea050c05d40bd80ee056c35a80d506ba078c05e40d580ee0c0406a81a902b60bec75186b70d6a1ae43a2835d017a22e43aa8d8881ab02dc34c88332691026632280b680ef01dc06a809902561bd405b869905a6214431c934880ef035405b86b506b235dc37b86990d2e1bd400e8a7100ee4c149a4409981ae1ad41ac86b7045e33ec4b7809910020e346bb40d78eca255a06ac6950d3a1ad406882d305a2267a068c9530256415a05bc6b70d6a02dc32840c78d6e1ae445c804b12c902f637b86b70d721bd484c8143003d02de05b81070a7a1a5435a869b089e10ec2b588092392014a05dc9b7003d02de05b80bb0d6a04ac35b822f0f9e0d8420681090d2a1a746a4834b003902ee09580b7017202dc34a869d01760ef41a540bb82560bfc6db40b98d6a1adc117835d186a33ec000840d04ba056c51140b7816e3a8416882570b2615c405c80bd086e02ea05ec33d068a15446bb86fd1b1902ee89885bb099e03f205cc12b0d6e1ad420687cf077e33ea05bc2d10256094c01280351b6e14f435c814500a502a6079829305e5028e07e88c3244608f404940a199f23fe442a831a812b0c149b2409393462aaa048c65d1f3900860108246811f0084464408d80422d5a040c0210e0101f6010922680f3008489f407580422a1a035c021211d014e0298d8880b70f0446f8ffc80af0c1c209405586ca326a029c365192100ae5aa802b147101466528c1902e631f2026c11d12410086010804d0dc61af4010404d93ea013441488051889013641488050c96025404989410caa180c94e402180a222ac01088e700a2014c02688ab06fe225a026c0550456015c86f804d011e02544ce80931d3a0db4757818f011e02542ea86fd1d6d015e86f8a3480ab22ac1bc88a4809b015447080b50122025402683870c92015c4898911121e322c3f2880318ae245202bc8cd01220254047805712522ba461f83e71999015e4608091012a023c64587e50f7e200c23f8c5707ce2472026c055009a02d4081806b00ad0136048809512722424499805b191616fc3f287e71006211466b88f721fa0e1449e86c5009901ae0488095011e313433387bd0fbe24ba02dc90906f2241a02bc667122901560da86b500aa0a6437d405380a6015604a808f01261bbc470805718c6015463a4057a1de238202ad27d1385014e14c8ac480a3239c4608051000616744594051812202540498c3f0fca200c03f8c57119a4644026c63f11a5012e1c182850c22012c1d588290ff61e0a025c28507be0eac414837b0ff60c8c50a403f994219f4646403b873e21a2010c38110dd00268ed8178800f198403a4005800a006452d806b02be189c4df894520461752002c009000e008400c80050cb629cc5b9835d07490016003800508061942011d1d9056d0026002840300763a3c32d8007003210141f9858f0a1a00fc02583eb01c604ec56885ab04ee008c1d7800901a1012e0039265007f006400e403b800e006400e874c800f163c00c80071d1500163c28209000a26ec01d8785102d00162c7853d000a00fc3c289bb0076206400c8839145e0b5c1ae91b9103a01cc20e810b0c96216457180bf01fa047c2c28864807f26ec01d87850f36006441c858f145e14f423881010536020401f80050606)))) (q (q (ReplayFast.packedGroup 6 0x434c09c8239215e0e441938d5b07760d62028c0110d6e1ae40ba81b91919008600f80110d6e1ad4010822f041a47341428bfb007a018c02f80511ad630c46328d5f191a4d445d2847b07a64e646b18175086e35ba028c051004208345fd80630d6e08bc14291cd0016007c038825f1a62317c0338d2680e3007c01091cd041a2fec03186b7045e0a146238c15187a019e5d2847b0f89014601091cd003e08345fd806300be00f435b822f050a002c0088a2900a2053c021867d1a6231dc15e808501921c8c3c68f0480a300446b58c3118ca357c09182268043002c0118020805f002c0118a29003e00bc021c67d188d00be00580231452007c017867d1a6100be027800b004628a401780430c4a169c9b4402f803e19f46864023804600bc612825f19dd00be13080d2804700446188cf704ba346a010c04f0c4a0084005801f002228a433e8c3119ee346c9a88b890e36434c87c40218016007c0088c471a6235ac686935104be118c9b4400b8d6e1ad40058650801f004435b86f504160142005c00f003e1ad401186350016003c00f80210d6e1f8c1d9822f0c4a110c017867d0d2a1ad434d8a2904c233ec68880670ad60cf41ae40678d6a1ae4242402f9b6a343416082610086026c38d8723218e1e3498880a91b7e401c63b40218c6a003c312801f00ce00846da400b801e007c35a800b0047011c623400b801e007c35b8069005e36d433e8a2904c235f46828023001643b405c8da518e23654662847b0392023a017c00f0c4a007c0178021001e019e35a80478cfa047a010c01126a21ad46d582c1004236141ae8339067a366c0e48cca805f004437a8023056e0ac4803802f1a1a36fc0218467013500be98282c10cfa28a41308d0919f60304072833d19fe0724656400f8c4a007c00886f51ad630c431a80f91ac6003c0178c65008e0ac49828d5701ca0cf46ad8cb7059a072401080c100ce357a023c011003e189461886351ac635ac0178c6501f2003c67b84b10d6e1ad43f1840d0352355c239807100e6357c8038d67249a1eac3d48d3d22a2011a039c06901f2004435a8367226e1f1c1ae863706720cf43388d5b196e072403c4071802230c4021801f1ad6358c07c862500e2110c6af83c506ce1ea43d887630e4a0fbc111808480e3007c0088d6b1862358c35b862508a235bc8038d67249a0f243d480d508b61c44333845e805f00446b580f9001e33dc02186f70d6e1ad437a809f056e1f8c20681a908e6129c2218d6f052e029c9cc872b0afa00ba007c0110d6e1ad4011846d001608bc6af803d18ca0a140074067a00e359a011c06308d9007e22486950d36007c26084c309c61594029801f09861a5434d84e30982159446b8dcc803f007c35b86b50046344421980cd0ca1008e0388067003e00440468433087e008c039808100ee1c6c0438cf727f633ba043c0110136346c12e808680ef004437a82b1218e434c05b80990d6a1ae413080f701364da403b87231a4e345c3c691790ede0a1c0c1853d1a72194c2f7818d151102de0088cf719de33cc12f891a8133358c68d8d5f078a097405d4073803e019c038808d086610fc01180730103042c2cd407385b210fc00886f50562020438d80730dee1adc35a86f503a6141420680990fc5026e13088ea8103004437a82b105b210fc863809b0102351c6a583c50179026e6828d0326221dbc6848d13013a0e2a040d0c700d20044100809b1ac6357c1e29179010214f42a1810f196e0d140b6409b84c203dc15d8287010a1c8c3c682f307661f8a046c625009d01c635b86990d2a1ad48f4801f184a019c00886b70d6a1bd403884e9186a039419c82b1016e0d62038c0670d6a1adc3288c4b0d36014c038819923ae30d203bc0111ac64da469440678892013c312801f0866019c6128d051a2210fc0118d03078a032c039c01119ee03dc35a93fb240233bc0b98cfb06ba0cf4656406780ce30e47fa86fd189d019e219804f0c4a004402180671ac6365413080f7057e021438d90d326d234a411d80771a9636ec04d82d50715019e21f8043009e10cc06686250022019c6c88d5f057e098407b80850e36431c0398daf133617bc58b4073839a0232033c62500220f140688d5b01aa09746ab8d1b01ae019c0398c8d271e0d942f7853f1ae5035e16684bb002200845ef81c902ea32dc64681190c51035602186250196021e0088085010e019c0ba8073191903461e280430c4a098407b80cb010903363128011189635bc6dc843f0086098407b8dad010a0f14065c71b218e02f625d8416817707fc066408d8972023203bc1cd097a0232033c01101ee03c4632404f8d6e1ad4328402380ee30f40278c24803f008c219801f00cd02e600886b70dea082c19e930500a32204117401f803e1adc35a86b908923fe48c486510c4a02e40a5835d06c2354419380510d2a1a741dd824f071501460a5934d017601444268ca6817705bc42690271b9902e635b86b903721ad435b801f0ca2189405d8c9918fa01141ae8011191a0c9c19e80b9190d02ee35a86b70ca24624224869b017607440b38ff5258502ee35a86b90d3606646678cc10a3a05d40c689aa80cf1adc62084492312312c0338c1d017630641b2853d0a7e4eac62740bb8d6e1ae40dc40678d6e1ae42a183650372306200fc01f1af6) (q (ReplayFast.packedGroup 6 0x26000800d09da13749bd803b0cba001c2da90811d5a1bea003c001001a0024003844b0b3a0d840be8e190b6a198400f91aa800f0ff40948011000e1eda008c0e110f900262da83fd002e00240088532802f16d41fe8661094a003426e84ed257e064c67a827504ee17940c788cf110e208a004c00d089615c400b86610c1213ac27484cd145e006c05a882700462f8c1128d7505ba0022011c5cf0f0e245a00dc00d0b6a0ff433084a509da137401d88cf1d5a245a00bc00d0b6a19841fe84a504521ab42249074802b03f402e87f880231aa448b400d801a198443180b307fa16d438584d3119e04942cc90231a6d0036006886b216a00042da800d0cb20ff432b400d8002009c017841307fa16d4517801126f6190432e802d0322005432b8c331a6e4404293807b000217343bf800d12921da200ac65d26f60ff42da89611c16080c00d4011804e00bc011841307fa004404e8d3701d619442da87e3045e0bd4490827f00ca068c4364011804e00bc20983fd0b6a28bc24e83b90de200cc00880150846132a00ac511012e1f8c17a8921015602c401d82f112fe078c0b3401180021b641fe8097002e16d4899870500221acc02c8015009a182a019c0230ca1009e3f590b50002143c01380370066008c1fe85b510d6218c048849f0de240b41ee84650ca21b6431d834106b60cd402d87e2805f15b4435802f07fa15b424f8d370b6a143c441402f8ada03ac06c9009004a09f43f18cf512f62482011c609082624fa010c22f061626bc04180cf1ed5007e0009086802f1ac43098059226500560328549112100460008d7f12b1003e03f8673160e19144fa8b0a80170c740aa400180221bd400086b9132e002c344856d001e005c2b886b70d321a5435a869b087619442b5863b090a1c7c01f8a45056e0d94041857d0819003e000869908761a5435a86b700221bd422686890ca218ec38f800f002e15c437b856d094e0adc3f1801509460cf404440178002004437a8815002e00446b780010d6a11340238dc6802f113c000400f888e0002005c44d0003005c00f80430016004434a86b50dea1a6c34484490ad6008c0088c351aae1a5400f80430d36002c00886f50d1211242b580170a7a003c01a804f0001005e00b801f001e1a7435a8021014a00ba010c011002e356c0078d23057a30e407b8021001619ec35b86b907660be43c5916527f62e240208cff0372325200bc0170016004437a8a26802f1a54007869d007a0d4c00b81df0016004437a8ff30d1100f634e805106e2004435a832d0079007e022801e80a3005c0ed800b00221bd434484f51fe6005a027c4bb0c5500d60218db900aa475c6be400f801e002c00f80430d2a1a6c022804f0c8a095401a84f0809f112400f4045801613d48088016807b1adc35a89b2801f002c00f84f5002e1914224800f2092039c01e400f80221bd400586451e06003c158801f089213d402186950d3615ac19e8d89018e022201ec00b003e13d427c80170986010c34a869b03124232017c3591aed008e19d835c802f007c224801f001613d434a869b008615940298dcd002e1bf46cf40178d361a540218565003e002c27a803d005e01a4008802300a637346b78db9097a03dc1608017199e15140e5807d1459005e19d801680471a6c34a80430aca002c00f8023087e36b2021c433003d00f6005801f007a010c0e8810b09ea07e2021c4e509ea004408583c103ba1bdc34a86b90d3607cc7aa803b10b611242198564807b1a5434d8043007a15a2021c01f0016008c005801f0d6a1ae43818d88805f007c00586950d3600bc0218c4b0ad2008a021c01f00161ad435c8703005e00f600f8431226100be00f802f0892312a017c0111862002c35a86b90dea008c29e83651832046493d8d51182a0adc612829309ea25c2011c6b50d7213d40c540218022348c12f8d5a803f002c00886f50d11002e005801f0022013c3128021004600bc6188d3d1a364d4448d90d30e36004435b86b91712021467b803d008246240a28c8c805f008c010804f0016007c017804300224d4437a86b7045e22040fe8025050a462451486250d7201141d98051010a01040a2803e80a31c6c39190d30f1a4d9c17982bb1a2d011635a86f500221adc117888103fa00948c48625008a1c6c869936706c20002022c6b9010a01040a293908087008c514801f0085008e010804f0016007c011804500a2311c6148c35185a0af407d86b7045e0a1431286b527120d741d98327215e45ac3c5867d05ed014637a80110d6e08bc44081fd004a0acc34691890c4a1ad435c806926a2097c69880011a2e01440dc8361190e05d40b78d351962110c21b83bb23ba349c6948d231a7212b41b381cd1125014615d82850c4a1adc35a86b900a2349c9ad871b0e4a1de486387c904de0d9c6948425086e34d433e919b02b206345ec8c0b0a022fc2028c6b70d7210b48038a831a5234b405a924d028e1ec402f8c86808b008437a80110d6e002c011822f110207f401282b30d1a46240278625003e1ae46b58c311a7a346c6ab9351008a357c9b98443200e2a0c6b78d67016a014492681470f62323402fc7251ad9011631280110d6a011402f8d6306ce1ebc84f835d064e42ba02fc2c30d6e08bc142862500221ad421b8d6f09620144900871b0ef2) (ReplayFast.packedGroup 5 0x5c1b0817d0ada2a8c81a82b6803f002400583ab10561844051831d01fa01fc00f80218b4a003a00fcad3243e003a005c61700131b841d58829100a1fec009866100fe09042fe9073043e0f84116801f0016009418187a70ece02541348c430d12114c24a84e1001200ec045400b80421b841d588290ff6090410f880500fe004c2fe907307c208b436f80fd001e46ac4c0923f0db20e141b0800a80430eac41487fb0482087c402807f002617f483983e1045a1b7c2d88667023e00348d5401f80261844050401380fe00841d588290ff6228410f907307c2009440281a90cb2009c02588af00261f4c00f8022804f4b1c012c9f50051008e229826b142900864038021242e249c1d588290ff6210c13c936b1fa5008600783ab10521fec53b893f124e20e43e083e90189000e00186f100420adc2b680030de2008415891c3056e02bc0bc82850ed205f43b0806d057a45f41d983bb0bd2022c3a98a3524c245c45ac84a900d50086378800322a61bbc01083f1004a4a6a010c56d0e1d000e8dc817d07660eec3a5808b077e114c3c9806f050a1da415f91710006493c51a92610efe12a40bf867d00e9000e37986ef000602d47f59012800f196c0038aca803716fc00740018002231a00bc0011111005600087f68023000496e400d80023fc2004c0010d01001e0008ffa8007015c004859d0006001c1ab80090b3a000c003800d02820ea41fe8a2f00c21f5c09e85cf0c9e19342da847d051a191c80481910866004401088211fb20cfc2ff855304ae15ec097400d80121674001907f0d522e043308806801328bc007801b001200340118015002d008e004801b2359005e004801b000e005c8d6400d801a1984209400d92be16d445180590b321edc004c7f300020ff42da80090a7614e4354800d0cba112447f8862801b006c2da83fd001214e4288800710ae02d401140098012000451785cf001a00c400383fd00c216d4320865d0406325c09086dd051a0d741058931041e05f4359852703221334219802717c62c943c78f331f76150c01540278dc620c43fa80bf0bc603f2004ca2f000e01242e7800d00360d740138661045e3dbc004840c804f0ff401c85b5036e426a006c3fd036e16d400684a502661124431400d8036198432e800c8047002444c401b8002006c2a387f30037001c94b865d0cc2006c37089ea80374a5c3308f66802f1b848df400d800e030c004c6e11255001e003800d09d61f8c003800d09d2133451786090012005c0948997001e08bc2e7801b131610345f18e291ee605cc8a18f10803703f405f85850bbd005e224800c8013003400484490dfd))) (q (q (ReplayFast.packedGroup 4 0x5a005c6e1075620a43fd8017001215e418b800b0046439a005c017001215e418b802700160c7409d88f3075620ac00a807f11c6008407e400b802e00242bc8317004e04ec47980130032002c1d588310fea238c07e802b06f201fc3338b09140500ae6558aae804f005c0048579062e0eac41487fb174e008e1f0907300fd00564fa80090046005418b83ab043e20a43fd88a11726005c00980270dde002400a80ad062e087c1d588290ff622845e28a7300324afc0078bbd18922f0200ac0270046005c0048013000a00545ca8bbf02b607b495f8bc31892003a00ac0170026001401380230012196c00a8003005a2b0a013c023002e0024009802700521914001802b172100b630c8b8e805719cc5c9400380060e1a013c009062e087c1d588290ff622845bb800f015a0eac4148791002e004c00c800915aa17144ec4023804e0ecc0114027802e004c377802714e600a2013c009002e004c002818d075620c43fa8027177e48745e140278012005c00980050056222c01386730c8a08da015c009002e004c1d98005003a0eac4148791070a43f40bd802b0ce61bf43228afb20c2003a015cbbd17822ed40074027977a486c5e04017802e1b82011c0090125005e00b8024803f0c5c10f8240802f15e40098009062e002c32d86df003e) (ReplayFast.packedGroup 3 0x3c00e86df01fe48fa001c00b0006002400883ab063a003c41580010b7e031442092f5002600145dd845717d9004e5ea8457176d00260008c030ce6191460040038016002432d800100060c0c07e8149001d002e0008a308013230c000c3ab10521fec004801f075620a43fd82410012087c0d480170016004c2db802116f6149c10f87dd05ba025c3708a3f0d62006432d86a90d460024000850d031a0eac417871710521fec00a807f20e60cbc33f8a028043002c3588017043e004c00c865b0dc20eac41488050f22003c27f80150c221b7c03f85fd1fbe3d1c0bd826906ea209c32881a305e1006600586a916e6)) (q (ReplayFast.packedGroup 2 0x45924003800a01fa000c9f50002192c0144001800e000c00089ea800f01fc36f8005000e000c00540078012000c00091f70dde001a004c00100122c3a005c001237d002605f801b04390016333811e800700940008005118607b40014005800616cc00680110002128c5cc400380160024001801d0606) (ReplayFast.packedGroup 0 0x2000c92b40018c9e0002001c6470003000c03f86450ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42073 : (runProg 6 (evenMask 217) (s42073,get4 s42073 0) p42073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s42073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z5048,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),Z5838,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2516 57),Z6753,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z162,(R Z4150 u84 84),Z162,Z162⟩,⟨(R Z1074 u117 117),(R Z5287 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,Z6108,Z1951,Z1951⟩,⟨(R u116 Z2916 116),Z6905,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4405 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5388 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z6368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z7167,Z3317,Z3317⟩⟩,⟨⟨Z609,(R (R (R Z4792 u26 26) u76 76) u90 90),Z609,Z609⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5561 u109 109),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2255,(R Z6546 u28 28),Z2255,Z2255⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z868,(R (R (R Z5081 u26 26) u84 84) u90 90),Z868,Z868⟩,⟨(R u100 Z1796 100),Z5966,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2602 116),Z6799,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z267,(R (R Z4256 u26 26) u90 90),Z267,Z267⟩,⟨Z1108,(R (R Z5322 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z6987,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4598,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6412 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4861 u76 76),Z657,Z657⟩,⟨Z1585,(R Z5621 u117 117),Z1585,Z1585⟩,⟨(R Z2291 u76 76),Z6588,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3633,(R Z7690 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R Z5183 u84 84) u117 117),Z932,Z932⟩,⟨(R u100 Z1857 100),Z6002,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6833,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5342 u26 26) u90 90),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u71 Z2010 71),Z6202,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7044,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4711 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1378,Z5433,Z1378,Z1378⟩,⟨Z2196,(R Z6454 u28 28),Z2196,Z2196⟩,⟨Z3413,Z7283,Z3413,Z3413⟩⟩,⟨⟨Z705,(R Z4887 u76 76),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5734 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2407 63),Z6656,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3677,(R Z7759 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z5224,Z982,Z982⟩,⟨Z1895,Z6052,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6878,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4303 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,(R (R Z5370 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7099,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4771 u76 76),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5500,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2233,Z6504,Z2233,Z2233⟩,⟨Z3488,(R Z7512 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4945 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5793 u109 109),Z1712,Z1712⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6728,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5064 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6760,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4166 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u30 Z1078 30),Z5296,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1955,Z6120,Z1955,Z1955⟩,⟨(R (R Z2928 u119 119) u128 128),Z6911,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4459,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z6378,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩,⟨⟨Z623,(R (R (R Z4796 u26 26) u76 76) u90 90),Z623,Z623⟩,⟨Z1556,Z5578,Z1556,Z1556⟩,⟨(R Z2266 u36 36),(R Z6554 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R (R (R Z5085 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨(R u100 Z1845 100),Z5978,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u55 Z2630 55),Z6803,(R u55 Z2630 55),(R u55 Z2630 55)⟩⟩,⟨⟨Z287,(R (R Z4262 u26 26) u90 90),Z287,Z287⟩,⟨Z1115,(R (R Z5327 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4623 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨Z2167,Z6422,Z2167,Z2167⟩,⟨Z3373,(R Z7249 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4865 u76 76),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R Z1601 u127 127),(R Z5629 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6608,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3644,Z7720,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R (R Z5194 u26 26) u90 90),Z942,Z942⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6012,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2703 116),(R Z6841 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4288 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5346 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6212,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7057,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨Z2212,Z6464,Z2212,Z2212⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z4923,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z6676,Z2423,Z2423⟩,⟨Z3696,Z7779,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4038 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5240,Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R Z6062 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2828 55),Z6888,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R (R Z5375 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u100 Z2067 100),Z6276,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u116 Z3106 116),Z7103,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4777 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,Z5514,Z1461,Z1461⟩,⟨Z2238,Z6512,Z2238,Z2238⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4949 u26 26) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1731,Z5799,Z1731,Z1731⟩,⟨(R u80 Z2484 80),Z6735,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3820,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z5069 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨Z2560,Z6768,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),(R (R Z5313 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1962,(R Z6130 u28 28),Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R (R Z5398 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z6386,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7212,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z4818 u76 76) u109 109),Z631,Z631⟩,⟨Z1565,Z5603,Z1565,Z1565⟩,⟨Z2271,Z6570,Z2271,Z2271⟩,⟨Z3579,Z7620,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5110 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1849 100),Z5986,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2647 116),Z6813,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z291,(R (R Z4274 u26 26) u90 90),Z291,Z291⟩,⟨(R Z1124 u94 94),(R (R (R Z5332 u26 26) u90 90) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6182,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2963 121),Z7017,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R Z4636 u109 109) u117 117),Z453,Z453⟩,⟨(R Z1363 u28 28),Z5422,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z6430,Z2180,Z2180⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z683,(R (R Z4872 u76 76) u117 117),Z683,Z683⟩,⟨(R Z1605 u127 127),Z5644,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2388 126),Z6620,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,(R Z7737 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R (R Z5199 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1866 100),Z6020,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6852,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4294 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z6220,Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z7087,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z500,(R Z4746 u76 76),Z500,Z500⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,⟨Z3437,Z7489,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4931,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1694 65),Z5771,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u109 109),Z6713,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3712,Z7837,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4060 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5266,Z1047,Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),Z6074,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6892,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4346,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R (R Z5379 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2071,Z6352,Z2071,Z2071⟩,⟨(R u126 Z3197 126),Z7124,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,(R Z4782 u76 76),Z550,Z550⟩,⟨(R Z1496 u94 94),Z5519,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,⟨Z3509,Z7543,Z3509,Z3509⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4957,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1736 u36 36),Z5814,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u80 Z2493 80),Z6739,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),Z5958,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6794,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4192 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1099 u54 54),(R (R Z5318 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R (R Z5403 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨Z3337,Z7224,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u109 109),(R Z4835 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1580,(R Z5613 u117 117),Z1580,Z1580⟩,⟨(R u100 Z2279 100),Z6580,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3613,Z7637,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5163 u84 84),Z917,Z917⟩,⟨(R u100 Z1853 100),Z5994,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2659,Z6825,Z2659,Z2659⟩⟩,⟨⟨Z295,(R (R Z4278 u26 26) u90 90),Z295,Z295⟩,⟨Z1129,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6192,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7039,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z464 u26 26),Z4663,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1372,Z5426,Z1372,Z1372⟩,⟨Z2187,Z6438,Z2187,Z2187⟩,⟨Z3386,Z7262,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1637,(R Z5717 u109 109),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z6638,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,(R Z7750 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5203 u26 26) u90 90),Z969,Z969⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6865,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5366 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z6248,Z2054,Z2054⟩,⟨(R u121 Z3059 121),Z7091,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z517,(R (R (R Z4764 u76 76) u84 84) u117 117),Z517,Z517⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5484 u109 109) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2226,(R Z6496 u28 28),Z2226,Z2226⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4941 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6720,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R (R Z4127 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1060,Z5274,Z1060,Z1060⟩,⟨Z1931,Z6084,Z1931,Z1931⟩,⟨(R u55 Z2848 55),Z6896,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u7 Z341 7),Z4362,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1207,(R (R Z5384 u26 26) u90 90),Z1207,Z1207⟩,⟨(R u100 Z2075 100),Z6360,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3207 126),Z7141,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4788 u26 26) u76 76) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5542,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2248,(R Z6536 u28 28),Z2248,Z2248⟩,⟨Z3517,Z7581,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4974,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1744,(R Z5821 u109 109),Z1744,Z1744⟩,⟨Z2507,Z6748,Z2507,Z2507⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1752 100),(R Z5839 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2518 57),(R Z6754 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4151 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1075 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1952,Z6114,Z1952,Z1952⟩,⟨(R u116 Z2917 116),Z6906,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4408 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩,⟨⟨Z615,(R (R (R Z4793 u26 26) u76 76) u90 90),Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5562 u109 109) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2258,(R Z6548 u28 28),Z2258,Z2258⟩,⟨Z3525,(R Z7590 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R (R (R Z5082 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨(R u100 Z1797 100),Z5968,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2611,Z6800,Z2611,Z2611⟩⟩,⟨⟨Z268,(R (R Z4258 u26 26) u90 90),Z268,Z268⟩,⟨Z1109,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1109,Z1109⟩,⟨Z1974,Z6152,Z1974,Z1974⟩,⟨(R u121 Z2956 121),Z6988,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5409 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2160 u58 58),Z6414,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩,⟨⟨(R u30 Z658 30),(R Z4862 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1590,Z5622,Z1590,Z1590⟩,⟨Z2310,Z6592,Z2310,Z2310⟩,⟨Z3635,(R Z7693 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5184 u84 84),Z935,Z935⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6004,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2697 116),Z6835,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5343 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6204,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7049,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4714 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,Z5434,Z1379,Z1379⟩,⟨Z2198,(R Z6456 u28 28),Z2198,Z2198⟩,⟨Z3415,Z7287,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R Z4901 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨Z2408,Z6660,Z2408,Z2408⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5227 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨(R Z2821 u117 117),Z6884,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4304 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R (R Z5371 u26 26) u90 90),Z1191,Z1191⟩,⟨(R u100 Z2061 100),Z6264,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7100,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z538,(R Z4773 u76 76),Z538,Z538⟩,⟨Z1447,Z5501,Z1447,Z1447⟩,⟨Z2234,Z6506,Z2234,Z2234⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4946 u26 26) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1718,(R Z5794 u109 109),Z1718,Z1718⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6731,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z5065 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5860,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6761,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4170 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z5298,Z1079,Z1079⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4514,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1230 u84 84),(R (R (R Z5394 u26 26) u90 90) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2102 57),Z6380,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,Z7204,Z3322,Z3322⟩⟩,⟨⟨Z625,(R (R (R Z4797 u26 26) u76 76) u90 90),Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z5581 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2267 u36 36),(R Z6556 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R (R (R Z5086 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨(R u100 Z1846 100),Z5980,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u55 Z2632 55),Z6807,(R u55 Z2632 55),(R u55 Z2632 55)⟩⟩,⟨⟨Z288,(R (R Z4263 u26 26) u90 90),Z288,Z288⟩,⟨Z1118,(R (R Z5329 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6172,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,(R Z4630 u109 109),Z436,Z436⟩,⟨Z1353,(R (R Z5415 u26 26) u90 90),Z1353,Z1353⟩,⟨Z2171,Z6424,Z2171,Z2171⟩,⟨Z3375,(R Z7250 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z679 80),(R Z4866 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1602 u127 127),(R Z5639 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6610,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3645,Z7724,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3911 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5195 u26 26) u90 90),Z943,Z943⟩,⟨(R u100 Z1862 100),Z6014,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6843 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4290 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5347 u26 26) u90 90),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R Z2024 u119 119),Z6214,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z3032 57),Z7082,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4741 u76 76),Z493,Z493⟩,⟨Z1389,Z5438,Z1389,Z1389⟩,⟨Z2217,Z6466,Z2217,Z2217⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4926,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5758,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2432,Z6680,Z2432,Z2432⟩,⟨Z3707,Z7791,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5260 u109 109),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z6064 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2829 55),Z6889,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u71 Z332 71),Z4334,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5376 u26 26) u90 90),Z1197,Z1197⟩,⟨(R u100 Z2068 100),Z6280,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z3117 116),Z7104,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4778 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1485,Z5515,Z1485,Z1485⟩,⟨Z2239,Z6514,Z2239,Z2239⟩,⟨Z3503,Z7519,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4950 u26 26) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1732,Z5800,Z1732,Z1732⟩,⟨Z2485,Z6736,Z2485,Z2485⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z5869 u117 117),Z1779,Z1779⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6772,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5314 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1963,(R Z6132 u28 28),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6951,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4531,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2123 121),Z6390,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3327,Z7216,Z3327,Z3327⟩⟩,⟨⟨Z637,(R Z4821 u76 76),Z637,Z637⟩,⟨(R u63 Z1566 63),(R Z5604 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2273 100),Z6572,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3608,Z7623,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5111 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5988,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2648 116),Z6814,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z292,(R (R Z4275 u26 26) u90 90),Z292,Z292⟩,⟨(R Z1126 u94 94),(R (R Z5333 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6184,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z7019,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z455,(R Z4639 u109 109),Z455,Z455⟩,⟨(R Z1364 u28 28),(R Z5423 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2183,Z6432,Z2183,Z2183⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z685,(R Z4873 u76 76),Z685,Z685⟩,⟨Z1606,(R Z5647 u117 117),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,(R Z7742 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u55 Z2735 55),Z6857,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4295 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5363 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2050,Z6224,Z2050,Z2050⟩,⟨(R u121 Z3047 121),Z7088,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z503,(R (R Z4751 u76 76) u84 84),Z503,Z503⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2223,Z6480,Z2223,Z2223⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4937 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6717,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6893,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5380 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2072,Z6354,Z2072,Z2072⟩,⟨(R u126 Z3198 126),(R Z7132 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z555,(R (R (R Z4784 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨(R Z1497 u94 94),(R Z5534 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2243,Z6522,Z2243,Z2243⟩,⟨Z3510,Z7561,Z3510,Z3510⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4959,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1740 100),(R Z5817 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u80 Z2495 80),Z6743,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z5960,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2587 116),Z6795,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4197,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1103,Z1103⟩,⟨Z1969,Z6142,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z6968,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2140,Z6406,Z2140,Z2140⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u109 109),(R Z4856 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1581,Z5614,Z1581,Z1581⟩,⟨Z2280,Z6582,Z2280,Z2280⟩,⟨Z3616,Z7638,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R (R Z5167 u84 84) u109 109),Z921,Z921⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5996,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2665 u119 119),(R Z6829 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z296,(R (R Z4279 u26 26) u90 90),Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5337 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6194 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3018,Z7040,Z3018,Z3018⟩⟩,⟨⟨Z473,Z4674,Z473,Z473⟩,⟨Z1373,(R Z5427 u117 117),Z1373,Z1373⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,⟨Z3388,Z7266,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z693 80),(R Z4883 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1638 80),Z5719,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,⟨Z3670,(R Z7751 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R (R Z5204 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨(R u126 Z2813 126),Z6866,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1177 u119 119),(R (R Z5367 u26 26) u90 90),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2055 u36 36),Z6252,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3060 121),Z7092,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R (R Z4765 u76 76) u84 84),Z518,Z518⟩,⟨(R (R Z1443 u76 76) u90 90),Z5488,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2228,Z6498,Z2228,Z2228⟩,⟨Z3447,Z7497,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4942 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5790 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,Z3727⟩⟩,⟨⟨⟨Z153,(R (R (R Z4128 u26 26) u84 84) u90 90),Z153,Z153⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨Z2878,Z6897,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4390 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R (R Z5385 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2076,(R Z6362 u28 28),Z2076,Z2076⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7146,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4789 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5543 u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2249,(R Z6538 u28 28),Z2249,Z2249⟩,⟨Z3519,Z7583,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4984,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1746,(R (R Z5828 u109 109) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6750,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5062 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),(R Z5847 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2535 121),Z6755,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4154 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1076,(R Z5289 u109 109),Z1076,Z1076⟩,⟨Z1953,Z6116,Z1953,Z1953⟩,⟨Z2920,(R Z6907 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4409,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1224,Z1224⟩,⟨(R u57 Z2091 57),Z6374,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R (R Z4794 u26 26) u76 76) u90 90),Z620,Z620⟩,⟨Z1553,(R Z5563 u109 109),Z1553,Z1553⟩,⟨Z2261,(R Z6550 u28 28),Z2261,Z2261⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1799 100),Z5974,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2613,Z6801,Z2613,Z2613⟩⟩,⟨⟨Z269,(R (R Z4259 u26 26) u90 90),Z269,Z269⟩,⟨Z1112,(R (R Z5324 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z6989,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4603,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5410 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6416,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨(R u30 Z660 30),(R Z4863 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1591,(R Z5627 u109 109),Z1591,Z1591⟩,⟨(R (R Z2316 u46 46) u61 61),Z6602,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3641,Z7709,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5187 u84 84) u117 117),Z938,Z938⟩,⟨(R u100 Z1859 100),Z6008,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6839 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4286 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6206,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7054,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4716 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R Z5435 u109 109),Z1384,Z1384⟩,⟨Z2207,Z6460,Z2207,Z2207⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5747 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2413 63),Z6664,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3690,(R Z7763 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4034 u76 76) u117 117),Z87,Z87⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5231 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1898,Z6058,Z1898,Z1898⟩,⟨(R u55 Z2826 55),Z6885,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4306 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5373 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u100 Z2062 100),Z6268,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7101,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4774 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1450 30),Z5512,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2236,Z6508,Z2236,Z2236⟩,⟨Z3498,Z7515,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4947 u26 26) u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1720,Z5796,Z1720,Z1720⟩,⟨Z2481,Z6732,Z2481,Z2481⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3809,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z5067 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5863 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6765,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,(R Z4171 u84 84),Z194,Z194⟩,⟨(R u30 Z1081 30),Z5304,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1959,Z6126,Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z6914,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4518,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2112 121),Z6382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,(R Z7205 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z626,(R Z4816 u76 76),Z626,Z626⟩,⟨(R u63 Z1560 63),(R Z5582 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2269,(R Z6558 u28 28),Z2269,Z2269⟩,⟨Z3550,Z7609,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5088 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5982,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2642 116),(R Z6808 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,(R (R Z4271 u26 26) u90 90),Z289,Z289⟩,⟨Z1121,(R (R Z5330 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z6178,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6997 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4632 u109 109),Z440,Z440⟩,⟨Z1358,Z5418,Z1358,Z1358⟩,⟨Z2175,Z6426,Z2175,Z2175⟩,⟨Z3376,(R Z7251 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4868 u76 76) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1603 u127 127),Z5640,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2321 u61 61),Z6614,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3915,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R (R Z5197 u26 26) u90 90),Z958,Z958⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6016,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6844 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4291 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2030,Z6216,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7083,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z497,(R Z4742 u76 76),Z497,Z497⟩,⟨Z1390,(R Z5439 u117 117),Z1390,Z1390⟩,⟨Z2219,Z6468,Z2219,Z2219⟩,⟨Z3428,(R Z7358 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z6690,Z2434,Z2434⟩,⟨Z3708,Z7824,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4058 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5261,Z1044,Z1044⟩,⟨(R (R Z1921 u109 109) u117 117),Z6068,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6890,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4338 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1199,(R (R Z5377 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u100 Z2069 100),Z6284,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3120 u128 128),Z7107,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z545,(R Z4779 u76 76),Z545,Z545⟩,⟨Z1487,Z5516,Z1487,Z1487⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨Z3505,(R Z7527 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z800 80),Z4953,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1734 u36 36),(R Z5803 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u80 Z2487 80),Z6737,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6775,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4190 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1090 30),(R (R Z5316 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1965,Z6134,Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4539 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5400 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z646,(R (R Z4822 u76 76) u117 117),Z646,Z646⟩,⟨(R u63 Z1569 63),Z5605,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2274,Z6574,Z2274,Z2274⟩,⟨Z3610,Z7624,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z5112 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1851 100),(R Z5990 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2649 116),Z6815,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z293,(R (R Z4276 u26 26) u90 90),Z293,Z293⟩,⟨(R Z1127 u94 94),(R (R Z5334 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6188,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7023,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4640 u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1369,Z5424,Z1369,Z1369⟩,⟨Z2185,Z6434,Z2185,Z2185⟩,⟨Z3384,Z7258,Z3384,Z3384⟩⟩,⟨⟨Z687,(R Z4874 u76 76),Z687,Z687⟩,⟨(R u30 Z1608 30),(R Z5648 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2391 126),Z6634,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,(R Z7743 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3990 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R Z5201 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,Z6032,Z1876,Z1876⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5364 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),Z6240,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3048 121),Z7089,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z514,Z514⟩,⟨Z1427,Z5479,Z1427,Z1427⟩,⟨Z2224,Z6484,Z2224,Z2224⟩,⟨Z3443,Z7492,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4938 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1698 65),(R Z5775 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6718,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5272,Z1051,Z1051⟩,⟨Z1925,Z6080,Z1925,Z1925⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6894,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4358,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1205,Z1205⟩,⟨(R u100 Z2073 100),Z6356,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z3204 126),(R Z7133 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,(R (R (R Z4785 u26 26) u76 76) u90 90),Z561,Z561⟩,⟨(R Z1498 u94 94),Z5537,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,⟨Z3512,(R Z7568 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4960,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1741 100),(R Z5818 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u80 Z2498 80),Z6744,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R (R Z5079 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨Z1791,Z5962,Z1791,Z1791⟩,⟨(R u116 Z2590 116),(R Z6796 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5320 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1971,Z6144,Z1971,Z1971⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z5405 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6408,Z2151,Z2151⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u109 109),(R Z4859 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1582,Z5618,Z1582,Z1582⟩,⟨(R u100 Z2282 100),Z6584,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3620,Z7639,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z924,(R (R (R Z5168 u84 84) u109 109) u117 117),Z924,Z924⟩,⟨(R u100 Z1855 100),Z5998,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2693 116),Z6830,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z297,(R (R Z4280 u26 26) u90 90),Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z6196 u28 28),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7042,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z484,Z4683,Z484,Z484⟩,⟨Z1375,Z5428,Z1375,Z1375⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨Z696,(R (R Z4885 u76 76) u117 117),Z696,Z696⟩,⟨(R u80 Z1640 80),(R Z5721 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2402,Z6644,Z2402,Z2402⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4018 u76 76) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R (R Z5205 u26 26) u90 90),Z973,Z973⟩,⟨Z1893,Z6048,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6869,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4301 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5368 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u100 Z2057 100),(R Z6254 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3069 u127 127),Z7096,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z519,(R (R (R Z4768 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,⟨Z3449,Z7503,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4943 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5791 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6725,Z2459,Z2459⟩,Z3729⟩⟩,⟨⟨⟨Z155,(R Z4130 u84 84),Z155,Z155⟩,⟨(R Z1072 u117 117),Z5278,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6102,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u55 Z2888 55),Z6898,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1212,Z1212⟩,⟨Z2080,(R Z6364 u28 28),Z2080,Z2080⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7147,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z602,(R (R (R Z4790 u26 26) u76 76) u90 90),Z602,Z602⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5551 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2252,(R Z6542 u28 28),Z2252,Z2252⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨(R u100 Z1749 100),(R Z5829 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6751,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5063 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5848 u117 117),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4162 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1077,Z5295,Z1077,Z1077⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨(R u116 Z2923 116),Z6909,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4411,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1228,Z1228⟩,⟨(R u57 Z2093 57),Z6376,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3320,Z7202,Z3320,Z3320⟩⟩,⟨⟨Z621,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z621,Z621⟩,⟨Z1554,(R Z5577 u117 117),Z1554,Z1554⟩,⟨(R Z2264 u36 36),(R Z6552 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z887,Z887⟩,⟨Z1817,Z5976,Z1817,Z1817⟩,⟨(R u55 Z2625 55),Z6802,(R u55 Z2625 55),(R u55 Z2625 55)⟩⟩,⟨⟨Z270,(R (R Z4260 u26 26) u90 90),Z270,Z270⟩,⟨Z1114,(R (R Z5325 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1976,Z6158,Z1976,Z1976⟩,⟨(R u121 Z2958 121),(R Z6993 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1341,Z1341⟩,⟨Z2166,Z6418,Z2166,Z2166⟩,⟨Z3372,(R Z7248 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4864 u76 76) u117 117),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1600,(R (R Z5628 u109 109) u117 117),Z1600,Z1600⟩,⟨(R (R Z2318 u46 46) u61 61),Z6604,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5193 u26 26) u90 90),Z940,Z940⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6010,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6840 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4287 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5345 u26 26) u90 90),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u71 Z2018 71),Z6208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7055,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4734 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4921 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5753 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2417 63),Z6674,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3691,Z7778,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u76 76) u117 117),Z88,Z88⟩,⟨(R (R Z995 u28 28) u52 52),Z5232,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6060,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6887,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4307 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1194,Z1194⟩,⟨Z2064,Z6272,Z2064,Z2064⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7102,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4775 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1455 30),(R Z5513 u109 109),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨Z3500,Z7516,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1729,Z5797,Z1729,Z1729⟩,⟨Z2482,Z6734,Z2482,Z2482⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z5068 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z5864 u117 117),Z1763,Z1763⟩,⟨(R Z2556 u117 117),Z6766,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5307 u117 117),Z1082,Z1082⟩,⟨Z1960,Z6128,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4523 u109 109),Z387,Z387⟩,⟨Z1232,(R (R Z5397 u26 26) u90 90),Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z6384,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z7211,Z3325,Z3325⟩⟩,⟨⟨Z628,(R Z4817 u76 76),Z628,Z628⟩,⟨Z1564,Z5601,Z1564,Z1564⟩,⟨(R u100 Z2270 100),(R Z6560 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3572,Z7615,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5107 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),Z5984,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2643 116),Z6811,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z290,(R (R Z4272 u26 26) u90 90),Z290,Z290⟩,⟨(R Z1123 u94 94),(R (R Z5331 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6180,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z444,(R (R Z4635 u109 109) u117 117),Z444,Z444⟩,⟨Z1359,Z5420,Z1359,Z1359⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z682 80),(R Z4869 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1604 u127 127),(R Z5643 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),Z6618,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3978 u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R (R Z5198 u26 26) u90 90),Z961,Z961⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6018,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6845 u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4292 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z5349 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z6218,Z2038,Z2038⟩,⟨(R u57 Z3034 57),Z7084,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z499,(R (R Z4743 u76 76) u109 109),Z499,Z499⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨Z2220,Z6472,Z2220,Z2220⟩,⟨Z3430,Z7367,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4930,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6692,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3710,Z7827,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4059 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5263,Z1046,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),Z6072,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2832 55),(R Z6891 u28 28),(R u55 Z2832 55),(R u55 Z2832 55)⟩⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨Z1200,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1200,Z1200⟩,⟨Z2070,Z6350,Z2070,Z2070⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7114,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z548,(R Z4781 u76 76),Z548,Z548⟩,⟨(R Z1495 u94 94),(R Z5517 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3506,(R Z7528 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z804 80),Z4956,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1735 u36 36),Z5809,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u80 Z2489 80),(R Z6738 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),Z5956,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4191 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1093 30),(R (R Z5317 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1966,Z6136,Z1966,Z1966⟩,⟨(R u121 Z2950 121),Z6956,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4546,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R (R Z5401 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),Z6402,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3335,Z7223,Z3335,Z3335⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4834 u76 76) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1574,Z5606,Z1574,Z1574⟩,⟨(R u100 Z2276 100),Z6576,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3611,Z7627,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5119 u84 84) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5992 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2655,Z6818,Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R Z4277 u26 26) u90 90),Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R Z5335 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6190,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7024,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4654,Z462,Z462⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨Z2186,Z6436,Z2186,Z2186⟩,⟨Z3385,Z7261,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4876 u76 76) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5711,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2393 126),Z6636,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3665,(R Z7749 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R (R Z5202 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z6036,Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z6860,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u36 36),Z6244,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3058 121),Z7090,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z515,(R (R Z4755 u76 76) u84 84),Z515,Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5481 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2225,(R Z6494 u28 28),Z2225,Z2225⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4939 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5784 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u127 127),Z6719,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5273 u117 117),Z1054,Z1054⟩,⟨Z1928,Z6082,Z1928,Z1928⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6895,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4359,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R (R Z5383 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u100 Z2074 100),Z6358,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3205 126),(R Z7134 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1499,(R Z5538 u117 117),Z1499,Z1499⟩,⟨Z2246,(R Z6534 u28 28),Z2246,Z2246⟩,⟨Z3515,(R Z7578 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z808 80),Z4961,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1743,(R Z5820 u109 109),Z1743,Z1743⟩,⟨(R Z2501 u128 128),Z6745,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z864,Z864⟩,⟨(R u100 Z1793 100),Z5964,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2599 116),Z6797,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z247,(R (R Z4254 u26 26) u90 90),Z247,Z247⟩,⟨Z1106,(R (R Z5321 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨(R u121 Z2954 121),Z6978,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4590 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5406 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6410 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,(R Z7238 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z4860 u76 76) u109 109),Z652,Z652⟩,⟨Z1584,Z5620,Z1584,Z1584⟩,⟨(R u100 Z2285 100),Z6586,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3632,(R Z7688 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z5169 u84 84) u109 109),Z926,Z926⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6000,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2694 116),Z6832,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6200,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4698,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨Z2194,Z6452,Z2194,Z2194⟩,⟨Z3412,Z7278,Z3412,Z3412⟩⟩,⟨⟨(R Z703 u94 94),(R Z4886 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u80 Z1649 80),Z5722,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u63 Z2404 63),Z6654,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3675,(R Z7755 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4020 u76 76) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5206 u26 26) u90 90),Z976,Z976⟩,⟨Z1894,Z6050,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6875,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4302 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1187,Z1187⟩,⟨Z2058,(R Z6256 u28 28),Z2058,Z2058⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z532,(R Z4770 u76 76),Z532,Z532⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5499 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2232,Z6502,Z2232,Z2232⟩,⟨Z3452,Z7508,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R (R Z5792 u109 109) u117 117),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z6726,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨Z158,(R Z4131 u84 84),Z158,Z158⟩,⟨(R Z1073 u117 117),Z5283,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6104,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6903,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4402,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1217,(R (R Z5387 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z606,Z606⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5555 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2254,(R Z6544 u28 28),Z2254,Z2254⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z5047 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2515 57),Z6752,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42073 ok42073)
