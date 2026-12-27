import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s40881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 882806692772347936) (lf 90117)) (node (lf 14966579351) (lf 8265123215508996046876) (lf 14966579351) (lf 14966579351)) (node (lf 6912794691) (lf 131948912148544) (lf 6912794691) (lf 6912794691)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 9060220939) (lf 882806693175001126) (lf 106507)) (node (lf 22542605918217) (lf 1053959967663112232) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107839632) (lf 8043744303011894837332) (lf 16107839632) (lf 16107839632)) (node (lf 62129856716849) (lf 8191246158425383026700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 128652189450292) (lf 8191291214212866113584) (lf 7674638256168252833928)) (node (lf 35737416622121) (lf 8486484153190006341676) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 6493884492663606050824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 7305793440084505690132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563942537) (lf 1117019160754192486) (lf 8191291228506517274698) (lf 14563942537)) (node (lf 12819194011) (lf 1035951066443415604) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621479638) (lf 7674593206973476683784) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227941) (lf 972891878788300822) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3490145) (lf 7674737335355692335136) (lf 1138823)) (node (lf 15100813457) (lf 954857684640038952) (lf 15100813457) (lf 15100813457)) (node (lf 180325276237832) (lf 1117010363385823296) (lf 180325276237832) (lf 180325276237832)) (node (lf 13355938164155175485482) (lf 7674539165976971395084) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293082253) (lf 1008892087498440732) (lf 8781541983078813581350) (lf 95118293082253)) (node (lf 15772016811) (lf 1117024657037197352) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 8634112170965712289876) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7305586274501646270484) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 5100797959) (lf 1071964475802632260) (lf 14161240211)) (node (lf 131953275027628) (lf 963870381587218484) (lf 131953275027628) (lf 131953275027628)) (node (lf 50033349713947) (lf 7231790284410349322248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 8781587009179482718228) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 774704902110019612) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956079) (lf 954863182198341686) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025113761) (lf 8781442887394336833544) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 6272640667264605274138) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 972870989006585892) (lf 1409392645)) (node (lf 12013887651) (lf 131948911951912) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1144040757645852736) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 972868788372684812) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 126452897726504) (lf 999900283755282474) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 8043600165833586163756) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 9150639020528540401750) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 828750302298767380) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 128652189450304) (lf 972885284402790462) (lf 954848892909928580)) (node (lf 1499191) (lf 136347495432244) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 7674521149379438624776) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 972868789043773462) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1144000075715215388) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 8043735279319965663286) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 972885280778911752) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 118759605092378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3449251) (lf 972885282657959972) (lf 1105927)) (node (lf 56628003266595) (lf 139646432968744) (lf 56628003266595) (lf 56628003266595)) (node (lf 1712209) (lf 1035947767908483148) (lf 1712209) (lf 1712209)) (node (lf 110621361574202983892762670) (lf 882806691430170636) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 100064886702132) (lf 118759605272624) (lf 2214731785)) (node (lf 7449468967) (lf 981879282807177260) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 9150621011627589025888) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7674611227969055965204) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764245) (lf 1144030862041055243) (lf 972891881875308612) (lf 10805764245)) (node (lf 135802102669479) (lf 1080980466318344244) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 828750301493461000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 936849887629803542) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 954848888547278876) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 8855446061760190873654) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 5682263784414951669772) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 7674584212968361459744) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 118759605141536) (lf 155659)) (node (lf 35736342749213) (lf 8855446047466539712540) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 981901273039798336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040039) (lf 7453160222693544607756) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 136348502523915) (lf 118759605190694) (lf 1155211)) (node (lf 1333091880732508168) (lf 1035947767908483112) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792661942320) (lf 8191264172823892541452) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3422724115) (lf 136348770959412) (lf 8781650074967428808752) (lf 3422724115)) (node (lf 62125695672361) (lf 9371927868729675431980) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 7453115184498247565320) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310388927) (lf 8191237155624174780436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972865490509791368) (lf 1144050654123114616) (lf 8781650092559614853200) (lf 972865490509791368)) (node (lf 12752076954) (lf 1144037459110920244) (lf 12752076954) (lf 12752076954)) (node (lf 1144036915530088606) (lf 7231889363602151653384) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227943) (lf 8781650060673777647638) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3424615) (lf 7674755349754201849888) (lf 1204363)) (node (lf 2885984291) (lf 1053936877918584872) (lf 2885984291) (lf 2885984291)) (node (lf 58829174300739) (lf 1053962166686400576) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411765419) (lf 828750301761896460) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774698310208405636) (lf 9060122664) (lf 999917875672891430) (lf 774698310208405636)) (node (lf 26941055131685) (lf 94562295382060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8855491114249139077204) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987))) (node (node (lf 46731190509573) (lf 116553870213131) (lf 999907981276201030) (lf 46731190509573)) (node (lf 131953275011216) (lf 1053942375476805684) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558295504352788506) (lf 972858892499451912) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 972862191973908502) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 9371720694350722990108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 1035927976698970166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 909828288926007304) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 972868789312208922) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7674638258362913259556) (lf 4630683653)) (node (lf 29140078370853) (lf 981884780365135912) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 1117024657037197376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 7453250294686092181516) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433745) (lf 128652189450280) (lf 7674737340853250474026) (lf 1433745)) (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972894631594852500) (lf 8486511200076538052698) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 972865490374623252) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238822162438) (lf 139646432968711) (lf 8191246185913173721150) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 119852807847988) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 5903651732698609958920) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 7674611229068567592982) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 8486322014807327686684) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 8855392018564662329398) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7453376403172240179226) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3187075) (lf 8191246171619522560036) (lf 581639)) (node (lf 88859811084653856798556166) (lf 128649974612008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223437) (lf 1035951066443415628) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 118759604977676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 9328754740) (lf 972881984928333872) (lf 5436088337)) (node (lf 12819243183) (lf 1116987273641558060) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 9150666047623862812768) (lf 135804250415303) (lf 135804250415303)) (node (lf 25233924214) (lf 7231916391796985692180) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805764233) (lf 1053962166686400523) (lf 1071975471724216388) (lf 10805764233)) (node (lf 100617327796375) (lf 1008923970718318644) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 972865489569316872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1080949679992700956) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 6272559594774731063308) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457357) (lf 7674593220167616217120) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 7674701306558673305632) (lf 548883)) (node (lf 10625756950164884652048) (lf 9371981903129110954012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200121478) (lf 1080980466318344256) (lf 126458200121478) (lf 126458200121478)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 85766202163207) (lf 8191210143922015158310) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 8634058127770183745620) (lf 5839151171) (lf 5839151171)) (node (lf 16175194321) (lf 8781587004781436207116) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 100064886784054) (lf 936853188446388286) (lf 10134659219)) (node (lf 62126769446953) (lf 9150638997438796218412) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 5534689829625983565832) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271870) (lf 8191246162823429537812) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 972878685320413320) (lf 85767007567900) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 532525) (lf 1144040757645852724) (lf 532525) (lf 532525)) (node (lf 193520556818464) (lf 972870987127537672) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424553) (lf 828750302701420570) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3441003) (lf 8781587015776552484896) (lf 1597587)) (node (lf 3422904355) (lf 4295393320) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 1035951066443415616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458493610) (lf 7674566187574735667212) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253969) (lf 100059182333963) (lf 7010555475006696325162) (lf 253969)) (node (lf 3020251149) (lf 981879282806980652) (lf 3020251149) (lf 3020251149)) (node (lf 1531270608053633044) (lf 9372026969911710318676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 6272586620770541846548) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 117657073008704) (lf 1071967774337515594) (lf 10182981046450943836164)) (node (lf 1499315) (lf 5100798004) (lf 1499315) (lf 1499315)) (node (lf 121510733373595) (lf 6051207670890045292552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 972865490508840982) (lf 3383707) (lf 3383707))) (node (node (lf 2214830107) (lf 954848888547082268) (lf 2214830107) (lf 2214830107)) (node (lf 17114325175) (lf 1144014369366474806) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976446263456) (lf 1071957875511640072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424567) (lf 972870988335497242) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 891813892295540772) (lf 13221568645)) (node (lf 11611185315) (lf 116553870213160) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 1053958868151468108) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 828759097855049740) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 136348770959400) (lf 972891880130478122) (lf 1433735)) (node (lf 3288719403) (lf 981879282807078956) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 9371954915616207143002) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 8781388850795878055956) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 128649974611979) (lf 1071975471321563198) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 131948912148532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927827197329564) (lf 6493947543058389352456) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293455) (lf 7010555464011580047382) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 963856087936139292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 9150548930943806783542) (lf 6644359235) (lf 6644359235)) (node (lf 1859749) (lf 7674755336560062316552) (lf 1859749) (lf 1859749)) (node (lf 3342663) (lf 7674755346455666966554) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3383707) (lf 828755801064947750) (lf 1630343)) (node (lf 127005875298467) (lf 981901273039798312) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096337) (lf 1080990361923141708) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 7674701295563557027852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879456909) (lf 117653515960331) (lf 7453376415266868084784) (lf 11879456909)) (node (lf 16040452267) (lf 8265096202707324796972) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 9372063008604333998182) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130745) (lf 8781442893991406600212) (lf 16712130745) (lf 16712130745))) (node (node (lf 14563860617) (lf 1053965465221333003) (lf 8781560015069509140550) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 1117010363385823284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 7674584199774221926408) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 8191237156723686408214) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 8486457122796149047324) (lf 10805829787) (lf 10805829787)) (node (lf 5704884293) (lf 9150666024534118629430) (lf 5704884293) (lf 5704884293)) (node (lf 15504007335) (lf 7231790286609372577804) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 7453250305681208459296) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 972885282389524512) (lf 1138821)) (node (lf 15100813471) (lf 9372062967922403770396) (lf 15100813471) (lf 15100813471)) (node (lf 5436399625) (lf 1008923970718318656) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 828747003226963980) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 963856091224653852) (lf 7453376409769309945894) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 1144040757645852712) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 8634085149367948017748) (lf 14295916739) (lf 14295916739)) (node (lf 16175177905) (lf 6124994653782087483412) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 1053942375476805643) (lf 909834889216999492) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 9372062976718496792620) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711950553) (lf 6272559592575707807752) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 8191264177221939052564) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 1116978477548240924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 368669) (lf 1117024657037197364) (lf 368669) (lf 368669)) (node (lf 123710025212113) (lf 7305703361494888349704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 7674566195271317061658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3244399) (lf 7305658340891777351716) (lf 872488965)) (node (lf 15235063971) (lf 119852807651368) (lf 15235063971) (lf 15235063971)) (node (lf 128657491845258) (lf 1144037459110920256) (lf 128657491845258) (lf 128657491845258)) (node (lf 1941739) (lf 828753600296828940) (lf 1941739) (lf 1941739))) (node (node (lf 385035) (lf 116557292929064) (lf 882806693443436586) (lf 385035)) (node (lf 95119232770189) (lf 1080958476085526572) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 8855446079352376918102) (lf 119311307530437) (lf 119311307530437)) (node (lf 135255098540210) (lf 7674539170375017906196) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312389) (lf 123151745286155) (lf 122060287705182) (lf 10537312389)) (node (lf 1466515) (lf 123151745286196) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 828744803935240200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833759) (lf 1008906378532192310) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181459523) (lf 972881982243979272) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 7674638252865355120666) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 999900283352629284) (lf 11074183301)) (node (lf 30239321546787) (lf 126450682822696) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 981902372551442508) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567834670) (lf 7674638245168773726220) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1140957193) (lf 94567328546860) (lf 882806693846089776) (lf 1140957193)) (node (lf 3154468903) (lf 1080958476085624876) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 9371999951612480929882) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429905047) (lf 139646433067019) (lf 8191246189211708604484) (lf 14429905047)) (node (lf 105015777091751) (lf 981901273039798324) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034719) (lf 7453178234893030866952) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277077) (lf 972874286601994262) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489035404) (lf 1053928081825726492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 8855419040162426601526) (lf 13624713411) (lf 13624713411)) (node (lf 1613989) (lf 999917873659625480) (lf 1613989) (lf 1613989)) (node (lf 3162443) (lf 8781587012478017601562) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 7453277330577507614758) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 1117009263874179112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298487312) (lf 1144042956669141068) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1144046262788374702) (lf 8781532961585907662860) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14026940553) (lf 126453166161972) (lf 8781541988576371720240) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8265105209906579554348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 5460866824533992112136) (lf 135804653068439) (lf 135804653068439)) (node (lf 1933532) (lf 936849887495585812) (lf 1933532) (lf 1933532))) (node (node (lf 12416360585) (lf 1144037459715145824) (lf 999917877820375110) (lf 12416360585)) (node (lf 16711622839) (lf 1053962166686400564) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 828753600028393480) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 8191246163922941165590) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 8043744272225569259548) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 119852807848000) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577781959) (lf 972858892767887372) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 7305703374689027883040) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 891813892027105312) (lf 155653)) (node (lf 14966841503) (lf 8486484144393913319452) (lf 14966841503) (lf 14966841503)) (node (lf 5839118407) (lf 136347495530560) (lf 5839118407) (lf 5839118407)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 9060319243) (lf 891813892429758502) (lf 221195)) (node (lf 26940786663433) (lf 1080981565829988392) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429430928) (lf 8265105231896812109908) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723713616) (lf 8781541968785162420236) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1204243) (lf 131948911951883) (lf 8781587024572645507120) (lf 1204243)) (node (lf 62126769446959) (lf 8634058105779951190060) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 828739306377019400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563509310) (lf 7453367392674450538516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14564139169) (lf 1080992560946429963) (lf 999917878088810570) (lf 14564139169)) (node (lf 12013887643) (lf 1053965465221333044) (lf 12013887643) (lf 12013887643)) (node (lf 1008928926708973726) (lf 972868788104249352) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3309861) (lf 8191291199919214952470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3514795) (lf 972886381901168672) (lf 1204359)) (node (lf 1008894837821505680) (lf 963864884028997672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 180325276221448) (lf 1144031961552699456) (lf 180325276221448) (lf 180325276221448)) (node (lf 131407546245323) (lf 8781343810401557757964) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293049477) (lf 1080949679992307723) (lf 972888581327110182) (lf 95118293049477)) (node (lf 15771984035) (lf 1144046255204073512) (lf 15771984035) (lf 15771984035)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7453160227091591118868) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 5100797963) (lf 909835988728627270) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 981884780365135924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275530) (lf 7305577260705321746440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 999917874464931860) (lf 3318163) (lf 3318163))) (node (node (lf 10671579283) (lf 8486276978811053899804) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 963870381587300406) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890961617) (lf 855785093397463048) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211569) (lf 828753601236353050) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 828759099465662500) (lf 2483134469)) (node (lf 15235113123) (lf 136347495333928) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1080992560946430016) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6494019602851450667020) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 126453166161960) (lf 7453340383171314171946) (lf 1187979)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 9371999949413457674326) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 7231844334202947633172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 131948912050187) (lf 7453376422963449479230) (lf 1237015)) (node (lf 34638307680279) (lf 139646432968756) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 972859992011096072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 8781397859094644441110) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682651) (lf 819740898383806492) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362477601) (lf 8265096208204882935862) (lf 4362477601) (lf 4362477601)) (node (lf 1859747) (lf 8191237149027105013768) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7674701303260138422298) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3473785) (lf 7453376408669798318116) (lf 73735)) (node (lf 56628540137507) (lf 116553870311464) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465229) (lf 1080983764853276748) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090855) (lf 891813890684928012) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 4295393287) (lf 999900284157935664) (lf 3288473609)) (node (lf 7449600047) (lf 1008900880974053420) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 9371981940512506298464) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 972870987932844052) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 1008923973335646294) (lf 8191291225207982391364) (lf 10134659209)) (node (lf 135802102669463) (lf 1117009263874179124) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 7231844327605877866504) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 118759605059606) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 963856087936237596) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 972867690203217952) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 999900283084193824) (lf 286731)) (node (lf 53330676293661) (lf 9150593952646429409308) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 1008922871206674496) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081639) (lf 7674521151578461880332) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269899) (lf 85770967089180) (lf 999900283486847014) (lf 1269899)) (node (lf 1333091880732491784) (lf 1080983764853276712) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107603027) (lf 9371909876321398472788) (lf 6107603027) (lf 6107603027)) (node (lf 202317723467824) (lf 8781559983183671934988) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5570207763) (lf 139646432870411) (lf 882809992917844030) (lf 5570207763)) (node (lf 35737416605713) (lf 8855446056262632734764) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564384981) (lf 7674476113383164837896) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 8781532965983954173972) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878685320429716) (lf 774704900767809564) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11946770586) (lf 1053968763756265524) (lf 11946770586) (lf 11946770586)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 6051252716781923729434) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3457383) (lf 972888580924456992) (lf 1335435)) (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1080983764853276736) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 7231844329804901122060) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774704907479523466) (lf 3489988619) (lf 1071975469710950438) (lf 774704907479523466)) (node (lf 3288703019) (lf 94563100688428) (lf 3288703019) (lf 3288703019)) (node (lf 46734814781461) (lf 9150639019429028773972) (lf 46734814781461) (lf 46734814781461)) (node (lf 1666396739890462770) (lf 8781325800401094754324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 116557561364544) (lf 1071965575314260038) (lf 46732801187861)) (node (lf 1466419) (lf 1080963973643681844) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 8191020976244990836744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 8781343815899115896854) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 819740897712701468) (lf 1286173) (lf 1286173)) (node (lf 11732696719070564040734) (lf 1053942375476887606) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976714764496) (lf 936849886690279432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473717) (lf 8781397861293667696666) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 972874287541518372) (lf 9463472261)) (node (lf 29139809902597) (lf 1008906378532012072) (lf 29139809902597) (lf 29139809902597)) (node (lf 1495239061920055308) (lf 1144046255204073536) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929839) (lf 7674611223571009454092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 131950455947304) (lf 972886382572257322) (lf 1302667)) (node (lf 1062944631225090188) (lf 94563100786732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 8634085152666482901082) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965446) (lf 139646432968715) (lf 8781541996272953114686) (lf 10256777044239291965446)) (node (lf 11437260579116744491030) (lf 123151745384500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 6051225685288554807304) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 972870988067061782) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 972886380290555912) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 7674737332057157451802) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3219847) (lf 8781541981979301953572) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 131948912148520) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965261) (lf 1080987063388209228) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 999900281742016524) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 116553870114827) (lf 7305793455477668479024) (lf 5436219409)) (node (lf 16040468655) (lf 1144008871808434220) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 9372026976508780085344) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924214) (lf 7305703368091958116372) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416458903) (lf 1080983764853276683) (lf 7674755370644922777670) (lf 12416458903)) (node (lf 105015642742935) (lf 1035945568885194804) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424395685918) (lf 828752500516749320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 7453367393773962166294) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1116978477548535836) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9371981917422762115126) (lf 1613893) (lf 1613893)) (node (lf 13208400242012120989734) (lf 6493920523659648335884) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 972868789714862112) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 972881983854592032) (lf 548899)) (node (lf 10625756967207516225552) (lf 9150638988642703196188) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575395639430) (lf 1117009263874179136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 85770967187484) (lf 7305793449980110340134) (lf 42334217805837)) (node (lf 10994736874783114616842) (lf 1053968763756265512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839151123) (lf 8855419056655101018196) (lf 5839151123) (lf 5839151123)) (node (lf 16175194289) (lf 999917873928060940) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 100060658843659) (lf 118760007991358) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 9371999926323713490988) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 5682263782215928414216) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 8781541973183208931348) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 981870486713860124) (lf 1269787) (lf 1269787)) (node (lf 532509) (lf 1080992560946430004) (lf 532509) (lf 532509)) (node (lf 1585320401457250336) (lf 8781415865796572561416) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 7231844337501482516506) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3457387) (lf 999917875270238240) (lf 1597603)) (node (lf 11208532131) (lf 5100699688) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 1053965465221333056) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 828752500785184780) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385041) (lf 9060220968) (lf 7305703380186586021930) (lf 385041)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 9372062998708729348180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 119852807749639) (lf 118761215950928) (lf 10537312403)) (node (lf 12282388643) (lf 116553870213172) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 6124994647185017716744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 963856087936040988) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 954863182198439990) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 7231979435594699227144) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473719) (lf 8191120065332397817882) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3473779) (lf 909828290805055524) (lf 10000375941)) (node (lf 11611185285) (lf 117653516058664) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 1080980466318344268) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 7010555458514021908492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 139646432772103) (lf 8191291210914331230250) (lf 1433759)) (node (lf 3288719399) (lf 1008900880973955116) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 131950455947340) (lf 8781650082664010203198) (lf 14429642899)) (node (lf 105015777091763) (lf 136347495530548) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 828747002958528520) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 981870486714056732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5570650179) (lf 9371909859828724056118) (lf 5570650179) (lf 5570650179)) (node (lf 15235326117) (lf 972891877848776712) (lf 15235326117) (lf 15235326117)) (node (lf 3408201) (lf 972888580521803802) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 3408255) (lf 7305676356389798494246) (lf 1122313)) (node (lf 127005875364007) (lf 1008922871206674472) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223377) (lf 1117019159478976588) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 7305793435686459179020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 119852807651339) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 12819226791) (lf 8855392013067104190508) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 9150666053121420951658) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 855785094202769428) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139159) (lf 1080987064931844192) (lf 972891882009526342) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 1144031961552699444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 972867688592605192) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 8781532967083465801750) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 8855392004271011168284) (lf 10805829783) (lf 10805829783)) (node (lf 5167947781) (lf 9372026953419035902006) (lf 5167947781) (lf 5167947781)) (node (lf 16577847527) (lf 7305577262904345001996) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 8781415878990712094752) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8191237162221244547104) (lf 1204357)) (node (lf 10805813393) (lf 94561490010152) (lf 10805813393) (lf 10805813393)) (node (lf 5436383241) (lf 1035945568885194816) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098538) (lf 7231817308207136849932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017453136398098442) (lf 963856087935844363) (lf 7674737338654227218470) (lf 81000834017453136398098442)) (node (lf 11611234467) (lf 1080992560946429992) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 8855446078252865290324) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 6272568606372032331796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 936856486981271620) (lf 12013723795)) (node (lf 132503030849709) (lf 100059853537332) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867454570708) (lf 6493920521460625080328) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195139) (lf 8781559987581718446100) (lf 3195139) (lf 3195139))) (node (node (lf 10671595675) (lf 1144000075715117084) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 1144046255204073524) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 7453277314084833198088) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260715) (lf 6125057707475405668378) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7674593222366639472676) (lf 1409359877)) (node (lf 11476983971) (lf 123151745187880) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173196812426) (lf 1053968763756265536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726061) (lf 7305658327697637818380) (lf 15906726061) (lf 15906726061))) (node (node (lf 385055) (lf 117656804573224) (lf 891813892698193962) (lf 385055)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330785989) (lf 9150593984532266614870) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 972862191839690772) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 126450682822667) (lf 130856380727406) (lf 14295474325)) (node (lf 3557187605) (lf 126450682822708) (lf 3557187605) (lf 3557187605)) (node (lf 999920078253867210) (lf 7231799291609604079624) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 2214830101) (lf 1053928081825628188) (lf 2214830101) (lf 2214830101)) (node (lf 1144019320927797406) (lf 1080963973643862070) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7181459491) (lf 7305793433487435923464) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 972874286870429722) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1071957877390688292) (lf 13221666949)) (node (lf 30239724216359) (lf 128649974513704) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 1117010363385823308) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 972874285930905612) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 94562295316491) (lf 891813893100847152) (lf 2214731789)) (node (lf 4228243499) (lf 1116987273641459756) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 9150666044325327929434) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 972868788909555732) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488019) (lf 1008922873824018516) (lf 8781541999571487998020) (lf 100615985488019)) (node (lf 105015777091735) (lf 1008922871206674484) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001999) (lf 7674539163777948139528) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293461) (lf 8781442895090918227990) (lf 3293461) (lf 3293461))) (node (node (lf 1302559) (lf 1080949679992602652) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 129757540286628) (lf 1071975467697684488) (lf 129757540286628) (lf 129757540286628)) (node (lf 3195211) (lf 1071975468905644058) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907717) (lf 85770966892555) (lf 7674638259462424887334) (lf 9731907717)) (node (lf 1035927981531652230) (lf 1144030862041055272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 1117024657037197388) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341934) (lf 7453376395475658784780) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11879587985) (lf 128649974415367) (lf 7674755358550294872112) (lf 11879587985)) (node (lf 1450033) (lf 8855401020266358947884) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 5534653800828964536328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 118759605043220) (lf 2089087) (lf 2089087))) (node (node (lf 14563844233) (lf 1144037459110920203) (lf 1071975471858434118) (lf 14563844233)) (node (lf 16644513974) (lf 1080983764853276724) (lf 16644513974) (lf 16644513974)) (node (lf 140202699612375) (lf 7231871349203642138632) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 8781541974282720559126) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 8265105201110486532124) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 123151745384512) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8191020978444014092300) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 7674638256163890004000) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 909828290536620064) (lf 286725)) (node (lf 8191210140627843104918) (lf 9150566931048665137180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 139646433067072) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 7231799293808627335180) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 123154362793995) (lf 909828290939273254) (lf 352267)) (node (lf 26940786647049) (lf 1117010363385823272) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430928) (lf 8634040113371674230868) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723713584) (lf 7674755338759085572108) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1543675923) (lf 131950724382772) (lf 999917876343980080) (lf 1543675923)) (node (lf 35737416605737) (lf 8855419034664868462636) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 7231754255613330292744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884026638398) (lf 7674728321559367811092) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14564139145) (lf 1117021359777448042) (lf 999917878491463760) (lf 14564139145)) (node (lf 12752142506) (lf 1080987063388209204) (lf 12752142506) (lf 12752142506)) (node (lf 1144037465621479582) (lf 6494019600652427411464) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162407) (lf 8781587010278994346006) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3359079) (lf 8191246169420499304480) (lf 1335431)) (node (lf 1335331) (lf 981879282806915112) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1008926169741606976) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 6051252709085342334988) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 972891879862042662) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 1144050653250650152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7674521155976508391444) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 9328754752) (lf 936857586492899398) (lf 1220629)) (node (lf 1080961229026328720) (lf 1008906378532012084) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275482) (lf 7453151213295266594824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326211) (lf 1071975468502990868) (lf 3326211) (lf 3326211))) (node (node (lf 14698143899) (lf 8855211860285916020764) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672799) (lf 981884780365217846) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890961569) (lf 882806691161735176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 7453232287984164061210) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 7305703376888051138596) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 139646432870440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 1117021358502264896) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 828755799320117260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 128649974317063) (lf 972885283060613162) (lf 1187975)) (node (lf 792728653582860428) (lf 8633895976193365557292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217476) (lf 9150666042126304673878) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800679) (lf 7305631310497920057364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 136348502523968) (lf 7674737351848366751806) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 116553870311476) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 8191029983444245594120) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 819740899189112860) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 8486457137089800208438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 8781532959386884407304) (lf 15772475619) (lf 15772475619)) (node (lf 3457347) (lf 7674728324857902694426) (lf 3457347) (lf 3457347)))) (node (node (node (lf 188423) (lf 3506553) (lf 7674737337554715590692) (lf 188423)) (node (lf 56628540203047) (lf 119852807847976) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1117012562409111628) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 909828289194442764) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957257) (lf 9060220980) (lf 1071957878195994672) (lf 5435957257)) (node (lf 11879702699) (lf 1053936877918847020) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 9150639026026098540640) (lf 135804653084887) (lf 135804653084887)) (node (lf 9372063017957162926262) (lf 8781415872393642328084) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416376981) (lf 1053959967663112203) (lf 8781587035567761784900) (lf 12416376981)) (node (lf 105015642841255) (lf 1144030862041055284) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 7305631303900850290696) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 999900282413105174) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1008892084881031196) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9371954895824997842998) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 6051198665889813790732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391821) (lf 828753601639006240) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 7231979448788838760480) (lf 548875)) (node (lf 53330676293649) (lf 9371954881531346681884) (lf 53330676293649) (lf 53330676293649)) (node (lf 117661100425350) (lf 1035944469373550656) (lf 117661100425350) (lf 117661100425350)) (node (lf 2040049) (lf 972859992279531532) (lf 2040049) (lf 2040049))) (node (node (lf 1400971) (lf 85765396856843) (lf 1071957877524906022) (lf 1400971)) (node (lf 1400875) (lf 1117012562409111592) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 8265123246295321624660) (lf 5704933395) (lf 5704933395)) (node (lf 16175194349) (lf 972891878117212172) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812127763) (lf 100059853537287) (lf 891817192172601406) (lf 1812127763)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930391) (lf 972854494452875272) (lf 136904298930391) (lf 136904298930391)) (node (lf 140203773386943) (lf 7674737328758622568468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878684649324680) (lf 85765396955164) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104465551409306) (lf 1080990361923141684) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332689952801) (lf 7453250292487068925960) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3359083) (lf 972891879459389472) (lf 1597579)) (node (lf 3422871587) (lf 1144008871808172072) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 1117012562409111616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 7305631306099873546252) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 774704907278172292) (lf 9328558120) (lf 8781650069469870669862) (lf 774704907278172292)) (node (lf 26941055131661) (lf 954857684640104492) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647172) (lf 9371999948313946046548) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023651) (lf 6051225691885624573972) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 117653516058631) (lf 936859785516154954) (lf 46732801122309)) (node (lf 3691421747) (lf 1116992771199516724) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 8781316786604770230280) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 6493974572352735019030) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 85766202359836) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292335) (lf 1080963973643763766) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764448) (lf 118759604944904) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 855785095276511268) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1035927976698888232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 1144050653250650176) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 972870987395973132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 136348502523944) (lf 8781541985277836836906) (lf 1433739)) (node (lf 1062946280693858444) (lf 954857684640202796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573102740) (lf 8855446081551400173658) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 7674584206371291693076) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 119852807847947) (lf 972891881472655422) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 126450682921012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 6125012661583527231496) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 8781415873493153955862) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 85767007764508) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 9371900852629469298742) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 8191246156226359771144) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 972886381498515482) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3416479) (lf 972891879727824932) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 136347495530536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448785) (lf 1117015860944044108) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485287) (lf 7305766414088694906892) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 116557561364532) (lf 7674728336952530599984) (lf 9731940489)) (node (lf 11745452199) (lf 7896161321232462676012) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 9372063005305799114848) (lf 135804250415255) (lf 135804250415255)) (node (lf 25233924214) (lf 7674638249566820237332) (lf 25233924214) (lf 25233924214))) (node (node (lf 14563942551) (lf 1144034160575987723) (lf 972888583474593862) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 1053959967663112244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 7305649318299359805448) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 7674728322658879438870) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1144000075715411996) (lf 6375596055) (lf 6375596055)) (node (lf 5167947843) (lf 9150639002936354357302) (lf 5167947843) (lf 5167947843)) (node (lf 16040911075) (lf 828743704692031500) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 6494019613846566944800) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 9371999917527620468764) (lf 10805829789) (lf 10805829789)) (node (lf 5436399685) (lf 1144030862041055296) (lf 5436399685) (lf 5436399685)) (node (lf 61030076801067) (lf 6272586616372495335436) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 85766202163211) (lf 7674728331454972461094) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 1080990361923141672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430150867) (lf 9150566961834990714964) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 5682272796012252938260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 999903583229689918) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272277) (lf 5903624711100845686792) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 7674755343157132083220) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10404098780955983101962) (lf 1008892084880736284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 434221) (lf 1117021358502264884) (lf 434221) (lf 434221)) (node (lf 193520556703776) (lf 828759097586614280) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162411) (lf 7305631313796454940698) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 8781650066171335786528) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 116553870114856) (lf 11476967587) (lf 11476967587)) (node (lf 119860392116362) (lf 1080987063388209216) (lf 119860392116362) (lf 119860392116362)) (node (lf 1071985919098699946) (lf 7674584201973245181964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647185) (lf 5100601351) (lf 7453277332776530870314) (lf 647185)) (node (lf 97318390292645) (lf 1035922479140732972) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681532436) (lf 9150566962934502342742) (lf 186922681532436) (lf 186922681532436)) (node (lf 1859763) (lf 7231817312605183361044) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 119852807749643) (lf 999913478834339920) (lf 14295408787)) (node (lf 12282388627) (lf 117653516058676) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 6272568599774962565128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7453223278585886048278) (lf 3211529) (lf 3211529))) (node (node (lf 1946378261) (lf 981870486713958428) (lf 1946378261) (lf 1946378261)) (node (lf 17114325151) (lf 963870381587398710) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 828759098794573850) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 936849888569327652) (lf 11074117765)) (node (lf 94569074278532) (lf 119852807749672) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 1117009263874179148) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 7305703363693911605260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206245867654) (lf 139646432772107) (lf 1071975469979385898) (lf 783713206245867654)) (node (lf 4228259887) (lf 1035922479140831276) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 9150621008329054142554) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 7231871355800711905300) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282224791) (lf 131948912148491) (lf 7453376426261984362564) (lf 12282224791)) (node (lf 101717107957927) (lf 139646433067060) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 7231817306008113594376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 7453277321781414592534) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 1008892084880932892) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97322144410151951708749891) (lf 8265123229802647207990) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1941701) (lf 8191291192222633558024) (lf 1941701) (lf 1941701)) (node (lf 3457353) (lf 972891879056736282) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2751537157) (lf 3441023) (lf 828759099599880230) (lf 2751537157)) (node (lf 819750800901554310) (lf 1035944469373550632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583965201) (lf 1144040757645852748) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374758) (lf 7674728317161321299980) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10805715081) (lf 123154362794036) (lf 972886382974910512) (lf 10805715081)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 9372026982006338224234) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708208312) (lf 882806691967041556) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12416458901) (lf 1080987063388209163) (lf 8191291226307494019142) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 1008926169741606964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 8781388844198808289288) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178785) (lf 7674737329858134196246) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 116553870311488) (lf 14295802051) (lf 14295802051)) (node (lf 16040911047) (lf 7453151215494289850380) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 828759099197227040) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 8781532972581023940640) (lf 1335429)) (node (lf 15100813469) (lf 819749693805658152) (lf 15100813469) (lf 15100813469)) (node (lf 180325276237892) (lf 1053959967663112256) (lf 180325276237892) (lf 180325276237892)) (node (lf 1630363545428901930) (lf 7305604284502109274124) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136196747268) (lf 981870486713761803) (lf 972886382303821862) (lf 81000834017453136196747268)) (node (lf 15772000427) (lf 1117021358502264872) (lf 15772000427) (lf 15772000427)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 16174948529) (lf 6493929535256949604372) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 1080963973643681803) (lf 118760410644548) (lf 14161207443)) (node (lf 132503030833297) (lf 100060658843700) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 828743704423596040) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 972891878654083092) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 774704901304713244) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 1144050653250650164) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179345) (lf 7674638242969750470664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 7453223280784909303834) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 972868789983297572) (lf 2483101701)) (node (lf 12013854883) (lf 126450682724392) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1080990361923141696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 7453232280287582666764) (lf 1974509) (lf 1974509))) (node (node (lf 647199) (lf 119855827861544) (lf 936849888971980842) (lf 647199)) (node (lf 97318390243469) (lf 1144008871808237612) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 9371954913417183887446) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 6051252713483388846100) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 128649974513671) (lf 7305793463174249873470) (lf 14295408773)) (node (lf 3557072917) (lf 128649974513716) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867162) (lf 7305586267904576503816) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 7453232285785140805654) (lf 3178765) (lf 3178765))) (node (node (lf 2214830093) (lf 1080949679992504348) (lf 2214830093) (lf 2214830093)) (node (lf 4362592305) (lf 1116992771199696950) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 7453367386077380771848) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 891813891624452122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 56628003282983) (lf 131948912050216) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731143) (lf 1144031961552699468) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 8781442889593360089100) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 94567328645164) (lf 909828291610361904) (lf 3288473613)) (node (lf 7449468971) (lf 1144008871808335916) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 9372063002007264231514) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783927) (lf 8781397857995132813332) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 1053958868151468043) (lf 7674755369545411149892) (lf 118209782145171)) (node (lf 135802505339063) (lf 1035944469373550644) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 972862191034384392) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 882806692101259286) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1116978477548437532) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 9371927874227233570870) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 828752502127362080) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79174032212100) (lf 9060024331) (lf 972874287675736102) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 981902372551442472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107962577) (lf 1144046255204073548) (lf 16107962577) (lf 16107962577)) (node (lf 1144045712696983726) (lf 7674737324360576057356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14027071633) (lf 128651921014836) (lf 972888581998198832) (lf 14027071633)) (node (lf 26941189365801) (lf 9371909854331165917228) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 5682227753418909384712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 999900282278887444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14564139157) (lf 1080990363466727526) (lf 8781650087062056714310) (lf 14564139157)) (node (lf 12819259563) (lf 1117012562409111604) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612319) (lf 7305658325498614562824) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326241) (lf 7674755344256643710998) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 9150548916650155622428) (lf 14966579355) (lf 14966579355)) (node (lf 5302181955) (lf 126450682921024) (lf 5302181955) (lf 5302181955)) (node (lf 15503777959) (lf 8781316788803793485836) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 972874287273082912) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 936849888300892192) (lf 548869)) (node (lf 1318945) (lf 9371927859933582409756) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 963886874261880896) (lf 6912925767) (lf 6912925767)) (node (lf 1974503) (lf 7305586270103599759372) (lf 1974503) (lf 1974503))) (node (node (lf 614411) (lf 126452897726475) (lf 936849888703545382) (lf 614411)) (node (lf 1333091880732508196) (lf 1008926169741606952) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 972888579582279692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812111379) (lf 136347495333899) (lf 1071975470382039088) (lf 1812111379)) (node (lf 26941055115281) (lf 9150566939844758159404) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709622509781) (lf 7305541231908302716936) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388959) (lf 972885281584218132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828750302433935496) (lf 1144046255204073483) (lf 1071975472529522768) (lf 828750302433935496)) (node (lf 12752142490) (lf 1117015860944044084) (lf 12752142490) (lf 12752142490)) (node (lf 1144037465621446814) (lf 828755799051681800) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211559) (lf 1071975468637208598) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3408231) (lf 8781541979780278698016) (lf 1597575)) (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1035947767908483136) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 6125039685380314759180) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 702640716170477700) (lf 94567328481320) (lf 8191291208715307974694) (lf 702640716170477700)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 9371981933915436531796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 972859992816402452) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 116553870213127) (lf 118760544862278) (lf 46732801122323)) (node (lf 131953275027600) (lf 1035927976698888244) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558297154224209946) (lf 7674512142180183867400) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 9150359765465805717532) (lf 14698111123) (lf 14698111123)) (node (lf 11732417495893667069982) (lf 1008906378532094006) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890896033) (lf 891813890416492552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 7674593216869081333786) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 7453277329477995986980) (lf 2483200005)) (node (lf 1351717) (lf 100059853537320) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 1144042956669141056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574827) (lf 7305676342096147333132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302673) (lf 128651921014824) (lf 7453376411968333201450) (lf 1302673)) (node (lf 1062946280693907620) (lf 8855256905078282829868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 9372062999808240975958) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800663) (lf 7674566191972782178324) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777031044682629126) (lf 136347495432203) (lf 972886383914434622) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 117653516156980) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 8781325793804024987656) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 7453250300183650320406) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 8043600157037493141532) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 8634031089679745056822) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 972885281986871322) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3539321) (lf 972886382169604132) (lf 319495)) (node (lf 88858040197222780681601030) (lf 123151745384488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965263) (lf 1144034160575987788) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 936849886958714892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288604689) (lf 4295393291) (lf 7305766433879904206896) (lf 3288604689)) (node (lf 11879702695) (lf 1080958476085723180) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 9371999954911015813216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 7010555462912068419604) (lf 2039929) (lf 2039929))) (node (node (lf 14563860629) (lf 1144031961552699403) (lf 999917877686157380) (lf 14563860629)) (node (lf 105015642841239) (lf 981902372551442484) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 7674566185375712411656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 1071957876451164182) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1035913683047907356) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8855473083357955145782) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 6124985642184786214924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440973) (lf 7305658338692754096160) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 7305766425083811184672) (lf 286739)) (node (lf 10625612834976808796176) (lf 8855473069064303984668) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457193447558) (lf 1053958868151468096) (lf 126457193447558) (lf 126457193447558)) (node (lf 16644964582) (lf 8781325796003048243212) (lf 16644964582) (lf 16644964582))) (node (node (lf 1663115) (lf 85771235524636) (lf 7305766428382346068006) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1080987063388209192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 8486484175180238897236) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 8191291194421656813580) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570256915) (lf 100059853537291) (lf 909831590682116158) (lf 5570256915)) (node (lf 62125695672337) (lf 8855473077860397006892) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272279) (lf 8781280757807751200776) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271902) (lf 972886381095862292) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 972878685320429704) (lf 85766202261532) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 532533) (lf 1117019159478976564) (lf 532533) (lf 532533)) (node (lf 193520556818512) (lf 7674611221371986198536) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 6272613645666841002010) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3391851) (lf 8191291205416773091360) (lf 1335443)) (node (lf 6644097059) (lf 100059182432296) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 1144034160575987776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 7453205258689818394636) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 139275) (lf 100064618266664) (lf 828759099868315690) (lf 139275)) (node (lf 24741897609229) (lf 963864884029063212) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647124) (lf 9150666041026793046100) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 117656804573248) (lf 118760813297738) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 1144014369366392884) (lf 3557187619) (lf 3557187619)) (node (lf 121510733439179) (lf 5682272789415183171592) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 85767007666204) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292319) (lf 1116992771199598646) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714698912) (lf 999900281473581064) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 7674611231267590848538) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 882806693040783396) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 5100797992) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465223) (lf 981901273039798348) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 8781415867995595816972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302663) (lf 136347495235595) (lf 972888581595545642) (lf 1302663)) (node (lf 1433647) (lf 963864884029161516) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 972867689397911572) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546515) (lf 123154362794060) (lf 999917877283504190) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 128649974612020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 6272586614173472079880) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 954848888547180572) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 1859781) (lf 8781541966586139164680) (lf 1859781) (lf 1859781)) (node (lf 3293511) (lf 8781541976481743814682) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1071975469576732708) (lf 1368199)) (node (lf 100617059360931) (lf 139646433067048) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192781) (lf 1144037459110920268) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 7453340366678639755276) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 117656804573236) (lf 972885283463266352) (lf 10805715085)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 9372026979807314968678) (lf 122609976631495) (lf 122609976631495)) (node (lf 3080313) (lf 972874286467776532) (lf 3080313) (lf 3080313))) (node (node (lf 12416376969) (lf 1035951068658057312) (lf 8191264204709729747014) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 1080981565829988404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195735) (lf 7453223270889304653832) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 972885281718435862) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 8043735265026314502172) (lf 6375858207) (lf 6375858207)) (node (lf 5704818755) (lf 9371999931821271629878) (lf 5704818755) (lf 5704818755)) (node (lf 15504007367) (lf 7010429357724455305228) (lf 15504007367) (lf 15504007367)) (node (lf 3244369) (lf 7305676353091263610912) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7674728328156437577760) (lf 1106053)) (node (lf 123705863954589) (lf 9150666010240467468316) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 981902372551442496) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 6493947545257412608012) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 954848891969896476) (lf 972885282792177702) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 1117019159478976552) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 16175177937) (lf 6051207677487115059220) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161191059) (lf 1008906378532012043) (lf 891820490707484740) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 9372026947921477763116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885013) (lf 6124985639985762959368) (lf 16711885013) (lf 16711885013)) (node (lf 1148553160883421374) (lf 972888580119150612) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590831888008332066826) (lf 1035913683047612444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434205) (lf 1144042956669141044) (lf 434205) (lf 434205)) (node (lf 123710025212121) (lf 7231916385199915925512) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 7453205266386399789082) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3162479) (lf 828753601907441700) (lf 1089541)) (node (lf 12013838499) (lf 117653515960360) (lf 12013838499) (lf 12013838499)) (node (lf 128656485138570) (lf 1117015860944044096) (lf 128656485138570) (lf 128656485138570)) (node (lf 16175177963) (lf 972867688861040652) (lf 16175177963) (lf 16175177963))) (node (node (lf 253963) (lf 9060319272) (lf 972874287944171562) (lf 253963)) (node (lf 97318390292621) (lf 1053936877918650412) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237843) (lf 8634085150467459645526) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 7305604288900155785236) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 123154362794048) (lf 1071971072872398928) (lf 117108525670547)) (node (lf 1466531) (lf 119852807749684) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 6493929528659879837704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 6272640665065582018582) (lf 3227913) (lf 3227913))) (node (node (lf 1946378253) (lf 1008892084880834588) (lf 1946378253) (lf 1946378253)) (node (lf 140200551833775) (lf 981884780365316150) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 7674701293364533772296) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7453277323980437848090) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 118759605174308) (lf 13221601413)) (node (lf 1368103) (lf 123151745286184) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1144030862041055308) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 7453277316283856453644) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 94561490010123) (lf 855785096081817648) (lf 1187857)) (node (lf 7449485359) (lf 1053936877918748716) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 9150639022727563657306) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429708439) (lf 136347495530503) (lf 972886384317087812) (lf 14429708439)) (node (lf 101717107957911) (lf 963886874261880884) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 7305604282303086018568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 7674638250666331865110) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 1035913683047809052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 8486484158687564480566) (lf 13356277955) (lf 13356277955)) (node (lf 1941669) (lf 8781587002582412951560) (lf 1941669) (lf 1941669)) (node (lf 3490121) (lf 8191291202118238208026) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2751602697) (lf 3473791) (lf 7305703377987562766374) (lf 2751602697)) (node (lf 1035923583015338118) (lf 1053958868151468072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 1117021358502264908) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796782) (lf 972885281047347212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456905) (lf 126450682724363) (lf 8191246178216592326704) (lf 11879456905)) (node (lf 16040583343) (lf 8043744281021662281772) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 9372063010803357253738) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 891813891221798932) (lf 1941725) (lf 1941725))) (node (node (lf 14563942549) (lf 1117015861950873696) (lf 8781587036667273412678) (lf 14563942549)) (node (lf 9076653868811560468630) (lf 1035947767908483124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 6494001586253917896712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 972886381230080022) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 9371900838335818137628) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 117653516156992) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 7674512144379207122956) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 7010555469509138186272) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 7453376406470775062560) (lf 1597573)) (node (lf 123705863938193) (lf 94562295316520) (lf 123705863938193) (lf 123705863938193)) (node (lf 180324605132808) (lf 1080981565829988416) (lf 180324605132808) (lf 180324605132808)) (node (lf 1630361895557480490) (lf 7453178237092054122508) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95117487743109) (lf 981870490002604060) (lf 8191246172719034187814) (lf 95117487743109)) (node (lf 11745452195) (lf 1144042956669141032) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 9371954912317672259668) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 7231799298206673846292) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 999906881764573252) (lf 12013756563)) (node (lf 97318457409680) (lf 954863182198259764) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 7010429355525432049672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8191291198819703324692) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 100060658925622) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179297) (lf 972874285662470152) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326251) (lf 972867689800564762) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 828755800930730020) (lf 4630585349)) (node (lf 15235080355) (lf 128649974415400) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1117019159478976576) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7674593209172499939340) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 123154362794024) (lf 118759605223466) (lf 647215)) (node (lf 130304007577765) (lf 819749694476828716) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 9371981935014948159574) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 6125039689778361270292) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 128649974513675) (lf 7674728344649111994430) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 131948912050228) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 7453160220494521352200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 1946329101) (lf 1116978477548339228) (lf 1946329101) (lf 1946329101)) (node (lf 4362592289) (lf 1144014369366573110) (lf 4362592289) (lf 4362592289)) (node (lf 1925347) (lf 7674728314962298044424) (lf 1925347) (lf 1925347)) (node (lf 3440961) (lf 936849887898239002) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7674728330355460833316) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 136347495432232) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 1008926169741606988) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 855785093665898508) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 936849889374634032) (lf 5435957261)) (node (lf 4228243495) (lf 954857684640301100) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 8855473106447699329120) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 6494019607249497178132) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 1080980466318344203) (lf 972888583340376132) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1053958868151468084) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690001951) (lf 8781343808202534502408) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 891813891356016662) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 1144000075715313692) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 5534689831825006821388) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 7305649331493499338784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 100064618266635) (lf 855785095410728998) (lf 1138699)) (node (lf 26940786663461) (lf 1008923970718318632) (lf 26940786663461) (lf 26940786663461)) (node (lf 15034097808) (lf 1144050653250650188) (lf 15034097808) (lf 15034097808)) (node (lf 1974385) (lf 972886380558991372) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 128649974415371) (lf 972891880533131312) (lf 14027202705)) (node (lf 35737416622125) (lf 8265123224305089069100) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 5903588682303826657288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640414) (lf 1071957876316946452) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416458889) (lf 1117019160485757030) (lf 972891882277961802) (lf 12416458889)) (node (lf 12819259547) (lf 1144034160575987764) (lf 12819259547) (lf 12819259547)) (node (lf 140202699579551) (lf 7453232278088559411208) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195173) (lf 972888580253368342) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 9371909845535072895004) (lf 12819095703) (lf 12819095703)) (node (lf 5839052867) (lf 128649974612032) (lf 5839052867) (lf 5839052867)) (node (lf 131407143526567) (lf 6124994649384040972300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 8781442900588476366880) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p40881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c01a527f81c606b4955927ea623038c93f530f85aa039c1e08312a61b16a4242441380e2104a985d2610f6d4c262c28587093a1502983c63b05914a7e33287148edf4a7c3b7530581fa12023ddc8150f751f863de87e0a6071cf43b4c8690ed148f691e826ca603020406e82b30086025297fc10502894bf604581fd25d14bee0dd8210a5f3044c01a52f78d260c8a97ac23325e70bd4971c06f25c54bc60f980d4a5df054409152ed85e219f23a7c58b042503063a780c0a5d705bc1bb407d804a007403e52e981fe0352973c4d318b14b1e93b80988ec30bac959475990761d623a6c0630182018c3a688590ec24b1c0a252e58782083a971c5f704ed4b8604292808f931dac3e452cd80de4b3296fc5e525bb213c41352a1a542084a964c3cd2591497692e80c0a4770b6491d52db81fe4b5a96cc7c90fb721ac3ed52d7811a0b9406a4439811e10e292fc31d01a92a6e060925f028d2a5654a8a9b0ca22a8a96ac06f05ce03523c6c3470f194b4e1a39280a5a300e404c52cf8e6e1e62966c5fd08211d4e3a980c0a597018c0a352c98c2e10c2963c34104e91d263a480c0a58b48f4134484f90da213c35552c38d3a0c9a960c063050200f403c52bf8e6e1e9295ec0e105060b4c3c6431987820c62935c0c701a61bf432f92498cfe0c9a3c6c06324d620543c68267001e0014924526b80c61cec3b2926aa4bb497413547b990761ee295dc69d06454ae6153831ea56f49843b65253802a0304929871a8f3b20543ce52b58d2646ca3e8c7bd0fa14ace3498326a4ef49dc06052b180aa0ae4957c23504a91d2e3a580c0a4ab030492a8194a55b03c418f52aba506083a954c23324894a9e39b8740a54b123c2aa8524a46301bc91852a3891612b2147c085051d4a869308778a53f20ec3cd529d8fe21ef43a3529b8f3a20543a2529981e20af418f527d811203c415e927ca52f217c3df47278e4e1fc294ac2e704e91e4e42487928e5b1cb43fd523185ce48c2949d1e50b214a46439880790da201a947c59123ca1bb242fc86110bd1d463a880c0a3a7200c41188788feb21b43fa47958f2a474c189528d8d8e1574381486f90e221bc90d528b846609523cbc2910182494c3cb528990d21e52943c59d0a014a1611585e304d91e2642c8788a5071de439bc8590e6d49fe033828324fd4a0603280c124be053293fc03b00f11cfe435873ea46f48dc18a527d80aa029293dc86b0f2d497692e8788a4e3019c938527983ba06bc060809724ef1d24434873ca4eb037415983148e4f03043938752a4e71d3406047cb90b21f2a938c22b04d149be1e684d3081149b60868720a4d701e40018144a4d3013c8da47a78f4e0302933c09506261cfc43587a2a4cb023c06a5263a4be0302390c7210181498642c8760a4bf1d8492ec8590e991c86390874e8f4f1d4418b87238e461e9a3aec8690eb9496e032803d01c248d603c80c1246a1cca922c2f300de0d6413a476390761dba390c7210ec605123c2d2450f0949660f28144a4af21a43c2476b90d61daa3e3c8690f8d49563b5925390d61d2a928c7750421493e073820f018248d43ba524d818e0c7a925c76310761e2a924c14500f2491e3ae924590d21cca921c7770eab21ac3aa443b811e10ea920c7230f1948fe439882f90da20ba91ec78d01821c8c3a8523b8456099a91cc313246f03043d0923590d21d22919c06f05e648c61198274a45f01bc179823304ed211e43b86850e571cac423522d8aae163a915c01f00660952914c051234d467e35e919ea44f19a438847b588e247a2397c72f0f69489628486f4a44708f411f86b8a4431fec376872d8e5a2192398c73110dd487e0ac8372a43b1afc374521b8d7a1c0a3d4c86d0f511cc6398885b0dd9486607e8222a42f1b2c20384d6a42b1af43765213847200d2908c6c90e051eb643887aca41f097c852520d8b1e482e3fa886d1035482610d813b03a5481e2478524a40b125428592038a9e04ec2635201891612ba8ffc32d23fb097c1a6485190a21aaa3fbc8610fed47ee3688710a3f31fcc402c871100947de07d831e8e531ca43d8834ea3eb135c3f987fd90e21ff28f9c38707120cdc152468d8d1a1be28f8c24305e20a928f7c2ed054947b637f868323d721bc4388840a3d31ba48f3c58f23cb217c430881ca3c71b241cf834ca3c3122425651df803600c41fc51dd9cee0acc87751db846e08d41c551d9870e0e2c046823505de0a928ebc3df0869475604783df0875474e43487a0a393031c2c285830db61402207d1c123921402206c071081e1b7c20651d18f9a473e41d8762a39b103c8e5c5ef0bf21ae28e4c1f723821b6c2c24239846e08e435c44fd8dbe13f48e3c071081d4716038840ca3871b4436a8580a38307dc2c1480f90d2203a8dfc6d10de946f62d08484a3770c9c8dcc0d3044546de03580f700f946d6035807ca36703ec19351b185d619ea21ac08f0869140e28186af09f946be2d386f8a35b166437c51ab811e0f6421a51a980e20f5c20751a780d603e403e51a583ee16842c251a3884e18728d0c4270a51467e375870110b64676438886ea33704840d451998d861bb28a9c499093600d2848d1532292178c848519784760bb413e51958aaa464e2478522a32311a48c5518f84be0a1a8c6c46b08e231b28c5c4070839) (q (ReplayFast.packedGroup 6 0x505e40d858ea82b155c293541390ca1bb2a08c549281f068429e540d903620743fa885f095e502e35186eca813170c2e08034a80f125c29d54058d5e14eaa01c6ad0bb5497e18d925ea80311ec2d7421f8cd6035210bc21f042e03529ffc2f70ced4ff633b86230df14fee14e862ea7f305f40e9493b853a0e1247bc8f7071e24ea9fbc7e910154fd6043808127d94fce30f93f18dd24fbe42f8830a7db11bc22353eb8e160e1a9f4d2a527cf20249f2c85f0dd94f8e23d80d4a7c3122c29447cf80ce1f3c3e5924127bf49cc0058268a7bb021c22c8748a7b7022407780d4a7b3006c12a53d787ae471296ed2dd0bcd4d8e107936301294f5607993d380ae029a794c1831e514dde07e9376a7a3039406c80e31cb1394e16b82e31ca54f3e0fb93cd81fa03529e5c04100ca036c9e3885327931d7439e53c7837202529e2c2d507820e9a9e1c5c50c594f0616a83c10ea24efe3dd83a6a77b0374220804501314eee06e8441008a47329dcc54d03b14ede87a93b5882e43ba9d9c04b014d4ec624e853aa75f14d48cd53ad8db61c429d5c09526c608429d4c0f7274f01448da52ab8782078495553a583d60d1c0a2527981c60a0c16c822b24f14e8e24e85450ade14ea9d0c15f09ce064297fc2d904564bfa9afc63926bd4c4e2d186f88b9b1734989539f8cfe19729ced39d08a2116c8b5539da302113c8b7539b8df616229ccc54f0df10d5e1ab8363272f0f8c1f086b8a72b021416d9254a72707340535391902615aa9c7c2e925854e361ee83f8a7170b0405453898916148a3c2c22725821e1413352c381fe4b0a9c3c5f5238d4e162288748a70701b40ff80d4a7031b6c2ba8712a4a31d74928537f8c6e199431852f785d64bda978c06d25e14df634e84808d371a6c37c537b85ba49ca9bcc0fb08fe120434d91aea6ef1684111537587764dce198838aa6e31dac3bb820ea6df18fc165536d85d2080c974536b8cf619e42e28632a6d318ec16541118222057a9b3c05d07f14c760ff806d26394d96108809726c71cfc3bb43d587aa1f129b0c4f708214d7e2df8632a6bb04bc9adc7570e814a0e9418210a6b3110c04b5357807201e29aac147249609b29a9c147239e1c7a9a8d34f01de12029a7c6970df14d3607981cf014d4d2e1eb83f8a66f08ac168933685570aac1485349809603b48da534789a605329a2c74924a14d0e17b867aa683476c12a533f828e4adc0cb4f199e2a11442298f191e364cf6101931ca677009412a5339854e02a293cc2ad007249e23b7c1950ede0a52161c2c30df14cde988873325120a5299ac22b05a20aa402382910f321e0419e824ca6671b6c38753318e1a0bdc1dd532f839e1be2996c80310994cae3b59314a65304340ee93278e7a1da40ca526f812a49bc3a0532581e602a297fc09525a34a6c1484795810a0aa41148794a597073437c43dd87ba0f6c35c52c980aa0b0c05452c7854e0292962c079248e496295ec6db0aea1c3a942c0e305a200f4154822924f30a443cc926f8e6e01e292dc8210b1d010e169827f01ba010c159925aa4d703f423f526789161ee61f884ac86eb1e1c93d829486db0db435883748f371e6c3dc83a68e9b01bc3a6525d88be49aa3cac2d10f29496e0409266a39b020496351bb80ce4b12438c06724b921b606d927890d701c48e6486983be496a27ec4fd09fd0c6616a831890c3021c964485980d24a1242bc45724dd215607d91ba90a7077c97f485180e24ba2424c1df259520fe0ef92bc907b0204968483b80b2095203cc06300f10656041819484cf019c13340998102026204ec08101390a460428290832f020c0cb41998106066204ac081012910be043842e881301a4204426d80ce09b2134c06704d109ae033826a829b01940a6414780ca051a0a4c0650291052e032814a828b01940a2442d810e10b204bc081012d026e040809a906f11bc2224295810a0a52218c08708610a4e042829290532184428482390c220a2400c86110011ec643087b08f2321843c847e590da1f9238ec8590e391e0642c87808eaf21643ab474990d21d2238cc8690e311f6643488368f8721a43ec47c18f861f02410c82310412036411880c9007208c40147fb90461fea3f5c8230fd51f5e41187d687ab21241ea4833909220ca415c84910551fa642487e88fab21243ea472590e21c92416c8711059209643888248f7b1ef441f48178f7a205a3f8c7bd0fe1205640a883c8f0720543c148139076204a3bdc83b0ef51c6e435871a8eff21ac3bf46ab90ae1aaa426c8550d551f1642986aa8e4b213435543d58f8a0f5200ac72500291c7e38f80148e3b1c7400a471b8e36005238cc71900294aae070806325554c8e0f382db074d48ee033923aa4b304340329258a413153c904531583ba4c5294ac06f2529489636a9224a3e302348f851ef811a47ba8dec0fd237902b604480ac81530224054427580de09d221bc08f086d09f6037827c84f301bc13c427780de09da13dc06f04f50a9604682a482bf01b40af40a78112029a052c089014902ae04480aaa337022c8cd41a9811606a2208c07108214c861ef91c4a36f013c8db531f81f249a28cbc06f232d4c7617b80d4a6371de410747958f2a0a4293fc1dd078649fa98cc5c107d14aae9558078a62f0a9c12a53158106041c0d68194a627) (ReplayFast.packedGroup 6 0x3ac7118d811b1e375c115861705220c1c1858a5a9c4701c40fa93db1b270ecc8d24d7583ea01c4707933108b210ac2268dd71b2651ac2f08d749c2f185c32e4e0f811a0bbc06a4d0f899e04340f280831a1e38060d5947a9a1f133c0fa933104464ddc2ba83bb059e0bcc1748e5b028e473c39c8e011a1e342c07594729c034f44a3f93111c8133ee1e983410d6e060c358816b09fe3404280817502fe0cdc67d8d3385e609d267dc37d068207d41bf933100e234cc6a58e0f05d233ea6a5c56f044615240eb4d33866e0ce41be81f506fe4cc4038808927b60b3c17483b30d5634cc01b8fbb1c02353c6a68d4b045609fc154828f0f321e041274e0180e24f6c16780e31c2e380410e8e23050601e439992891f6208ac14782a70155388e7d08fab1f4a3e6c30b82852509385e6ff86111f520a0c70b8eb1250a3ab270bd3371f61383e70a8e171bc233f47118e1328f24cda67dc34103ea4cc435a84cf077603542ba837d06fe023c1118635035633ec698c105021a378267dc08f28f638547118d371c3d0f4e1a081f50d6e060c358816b09fe4cc4680850100e21ad41e98cfb1c1e380c17480d506fa392a67dc6b10d6e060c0b5850100e207d49ed82e91eb117860fa85e100aa0b0c99246ab80aa1adc3588239011207d419c8d328bc3166c0e6822287a70d040fa86b703061ac40b584ff26623404280807102ea05fc195839b1a620b3c17982ef07a63a646ef8e9b1a223aac14180e30d56088c2cd837f0bc11aae1a081f526623aac195839b038207342f0ce95021e178437c410f80f2043c39a45e1807a4b2474b410f810a08ac03380790e66495c93885dd0d9a17841a787af109e043c38d83c7238d0f4e1a08d0119f50aae01d806305064c4411587332512495c93886cd069e1cbc15580850c2216dc8ea8f7f0c2e3cac355810707a61c6267dc16b0d6e060c35884ff03ea4cc467d4d3183ea4cc435a837d1d7533ee19b833906fe0df435886b7030605ac280807109fe05d40bf86b503ea3aec06682cf05e60ecc67d8f4b0d6e1ac427f85011a663c6c6984d3380e200d41ef8e01043a029a698c0551e4e1e6439b8f331a6634c413f93349e674c447a04f27852a51ac1158f329e371ac435b850109fe18446ff8e01043a029c055803700ae01541538f1b1a7e3cd479e822928ed3c6e04286171a8e3d0c7958f7300c64c44115810707963b8638d87349c03088c0e693089bff0f7c21b4cfb99f6383c7008dff262208ac3999289052a184430b8e0923aa14ac2b781d704453aee0fa93db01aa383c725ce01011e18d47048d378c2e25041c789009a031adc0c186b102d613fc2a9850102ea05fc0fa83410192035c07e80ef01f60eec37d857b0e1a0df41bf83371a02392c69b8ddf1c0233ec7058e0f05a2520434084530e661f6432e86110c2e47547044d3787f63a847c08f4b0527010416882ad1d760a4c3cc879d0e6e1d1469b8095036634ba75dc2ad0c22475475d8d470c2e34fa75dc0411a6e1cd439f883d012a10fc0d98f269c97133c725947f01023aec7708eb91e420b4415681e5021a051c54d875f08b249eca418f149d77020475d8eb11dca079408682d728e53aee04082d1055a3aec0f2810d028e2a6c3af8453089a49ec78d9483852618448ea547f9bd237f46f08df7010a0b440f2810d28e7114c54d4e4b899e0d04082947328fe393c7258e1505ae114c04181e5153551fe082808505a251fc0f281471536473c39c94811a16114c687548180764c4469b82751c7d51fe1688cfd1c42388c01d8d370d02114c39987d90cba51e6308861723aa387aa39c4cf068251cca3c947d1a9e357c16882ad0d02114ca3f879f24f61ef43d1865f062a177412f82771a9951fe147822b04ea353254dc065153551f608281b328f707940ca92b7028d51e602081051b1e51e46ad54738082041426794731faa4344a3cc1b303ca0ab40ca9303012951de98892cfa59e0a3aa39c041020a34dc399873b25121d743918147017607947cf5255855a3f6e115828e9f3f3f6c7d88681055a51cc18a8f9f05064aa47d44d37a62201e420d828504ea40f42ec90969a033bbc6808063220e3d6485b8e5b21fe3eec22982dd020a02140d981e524a934066a88d011b3a34dc6d08d85010606cc08381e500ca114c16e9254a8eb017401a547384520abc14754718b8e51be37086b8a8db03243868678a8d70b4411482a9052151a603e8276a8cf07e408c815e9d53138c2084ea19d4e3aa42718ea0a4c7077c931814aa81b50342c754658c360e6c14683848d43203443c880b1066191c30c86a10dfd518e1bf9374865303c4054432186520324190546186620e12a2fc64d0d09517632691eca8b71224257545589125152a2cc55d251a1644a2bc82110f1515694684af0fee21d2a29c5190a9a16b2a28c54b0df1513e2a584c4a89b127429e544b8c8e1c02a24c54d0df1511e17783baa88b125c26254438c6e1be2a20c0f3090550fe1ef91c6a87b190437c543b8c761be2a1cc72b0d1550de02b943587b20fe2a19c5570b2150c62a38497098d50be24b84caa85b06840eb542b8fca206aa14c1590dc61412a13c6e306e120b6416941ca84b12542645423892a131aa10c6e302b20dc2a0fc29d07155076323861ca83716fc316482d905a1f8aa0cc7f50aba))) (q (ReplayFast.packedGroup 6 0x1a0a755c0cd01860c9a397c49d0af6150a1a7c6c3069d1ca63948874869f0d3c376872f10cd3a9643291989d4715d42d64ea18aae149274dc0890116153410e81d49d331b5437a4e21837206b47104e978cca1a7a74ac6d50a221bd2725c2ed047609da711d247028938061738d9a8487015c05442418482090c35c4da1810a0b443a84d9b846609da6c9c587018e120a6c6c455079a102496c84309b0b167c2c34d7f81fe120a6bbc067044e1c626bac459079a178c2044d6f821a2a6a6afc08708ae1d22126c281044e09326acd1670b1a40626a8d1830b1a40aa6a7c0f1056e02a26a6c6110549352e36287009a8f03ec69fc1f501a934de07d8d3583ee0352697d11d083644ca437c86f10b5349624f84f507c61ae2215c06d0855346624e940e9a1f383c06a808b0715340621f843d1be133ee9f7861a92831a1446ec72b10c523663fb88308f7f4a4429245e1886a18d2215c0710a050f4e07e80ef1bed0d2e16982d71db90c2e01c843f012d0c1e28f842c85270ab414942b1855a4eea155c22b0527025494d828e852307940868194821f1ac435b81f5068205fc0c1817502d613fc28080711a024cc41bf8e0f052202441e991d7021e0a4c6ac8d131a9e357c02082dd0c2e0aac68782f305d235346a8822b01ba0ab49688098855710fc1838d5a852705fc0c1817502d61adc35884ff0a0234041a081f526620dfc148809107a6475c08782ab099e07d40388e0f06824cc4158829328fa3492149d47d03ca04340a3875f0fb649ec68c8d2d05ba185c22c8292856351f4692843f060e349a155c1f500e2383c69f8d111a8e34d4697804103660aac1838d408557116430b82dd01be10fc04b873d25121f0c149c42f00260a52087c6b10d6e060c0b58501068207d427f933100e23404707817506fe0a4404883d323ae05fc01c80d9061610ac155810f1e963dfc21f844d1d4e3e1c7ac81b305ba185c1748327012e0eec33f873d0df61f6432e410f9e9603641a086b70d6213fc998850106560e6c08782f3047a0a4a087c2ad05a2036401c82b11d563a64141810e8563036401c81b319f63cca149c6b70d6213fc1bf93310a020fec2a982931d410aae1a08d0105220c2c0fa86b703061ac40b584ff0a0201c4707817506fe02441e982ab077603542ba822303ae1bdc15882fb05920d2c15688dd071e23621a5c47f1e910ac60fa8d010d6e060c358816b0a020c2c0388e0f05623d149c78f48856307d468086b703061ac40b584ff068214041bf829102ea02441e9830b05560eec2ba822303560cdc03880d52662383c35a91d70c6a0cac103839b05620d2c3d887bf0bc2250430b8f55252a3cf24a0cf5b252a3d0a2f0c3c512810ac615885e11eaa4e3c7be45e18c2e3d6c9bc8f848563036401c82b125fd0aae1a081f5266201c470791d702d605d40c1832b07360b3c17982e90556364c7ab42ab9a6e4ddc6a585e11d463d1c1558f3c9a973d3475582ab1e8534de7528f4905563cfa2f0c45901b200e40d5821d0b0a1bec2f087410e7a1cdc3ec807905063cdc79f91bd0c2e4e7a2f0c0d90072025415683071e9110ae0b5837f1e510c2e14880d9007207d435886b7030605ac28084ff00e23404707834106fe4cc40ba830b0856178421f8d0f059e0bcc1748d370e661cec94487231f3e3eea69bc0791f760a0c7d44d0f8d6e060c358816b03ea140403880d5124a0e3c47445e186160dfc04883d323ae3f4a215c341030605d435b86b102d613fc2808d0105220c2c0fa80711c1e0dfc04883d323ae10ac2f04cfba54e02522f0c1f52662088c9bb85751fa23ebc7ec83bb0c2e0bcc1748fa724f23ee2215c1f5266201c470786b523ae18d410e85850766035423f8fd11f5e34dc7ec43d383ea352a185c0d900c602040fa80711c1e4cc426781e5021a051c3af91cf0ed6066428e91d7060e0c2c1e9842b077615d4700822288570b3c17480c121f6116488143d3821a079404083d2861704340f2808106160f4ea3e8f171dc63c9416e86aa861700e406c810d03ca051c8e7873900f20a14141947d1db24aa476643078b4211fa148c1f50d621adc0c1816b0a0213fc0388d011c1e0d041bf933102ea05fc26783d319f6020c0f2810d028e1d7c3b2927b0ed6205468793db059e066428e8291060e1aac1858d6f01c62a6c22c842b1dca3c84a3585e11da135be03881f527b60ba41678e0f26623bc476f8eed08b2185c2d091a50df6197433f8482861701c40fa93db059e1aac1748147239e1ce418593111c4643fa355c0e5089a2a6a185c07103ea4f6c17482f3059e4cc483e90ab01c6116454d430785221ac435b818302d614041a081f509fe01c46808e0f19f60f4c0f2810d099e051c3af876b033214740ba817f06fe343c0fa807123ae4f6c17482f3059e022408681e5028e473c39c808307661aac8d2830701c62a6c78c931121450c1e83c904721f603949604291868207d435b81830d6205ac27f93310a0201c46808e0f0d6a33ec1e981e5021a133c0a3875f0ed6066428e91d70c6a05d40bf837f1a1e4f6c17482f3059e49ec93082911b3636346bf822b07660a3c35582a91add0a4603881f527b60ba417982cf03ca020c0328e0f06824cc40bf82911aee36146d0822b0c2e0a52148c07103ea4f6c17982cf1c1e4cc40bf8d7524e6) (q (ReplayFast.packedGroup 6 0x1c4036806b0a161254a5581892862103a82ed05d2987009c00b83f8a0bb133c20d807100de01b400b802522ae52b47b490930306041480a88490ebe473c39f873925824c4482e90eb04aa0a9c15e883d1ce5530635e86fe9f9b52cc20d887f08ca11cc7e654bf868e0b7c9314fcd899e01c40be817522ae408c03680711eee077c037909d0bb2419c14092c10e661d74424814b001204341a388691f9a451c16c8381219552ce238846910fe01ac0388dcd110601bc6be806d1a7a119423980cf00c2009c6e5817d0306348c6b2810503be52cc26785830b0e147437d94bf0e421d2c3a98345068e1f6c3de8db50e1a373c32e865f0c2216dc9968491085a10dc6e354bf80de01c40358d7d05c20b7c6e7870d1b6952ce035807100da34f40ef810500de35f40678a9b05c20b6416f8dcf1b1636d438685850a3a0e049428d56a93f125c2c14d498972146a43fc41508321194234847308e222a4067806b1a9237046d28dc310fe527c2858582a93f125c2a3817d099521fe035841500da106469d8dc10a36060c0be84cf09ca358ca5681df020a051c3af87650fb6205443f851d250a355429b8dbd079a10b243fc06b00da34ec0378d7b019e161437d949f10fe36cc9988dc505c2178c32f4d49804e005c6a483f8a93707946b74d498baa033c6a494ab293652cc9ad8582a9671b6ca59549b819e16149adc5470df121fe030834705be21fc9314d498baa33fe25f86f899fb33f468a8cf9035e344a67eccfd19fe06cc6a44cfd837206b467e48cb812e4d6c09848af85c20b4c6d886931b2922a645788a90de652f406880c500e201bca4d90830c1a232c1939490a9370344062806f00d6106420a8d791b4a183446585d9064e526aa5ec6f30c1a22fc49b80d1018a01c40358973064e0c446ca841921b552eea548da6a973077c3a454ad80e252b420c841b1e0152b6038806b1a43348c20a8d20a953106420d91169237246c46588be915322bca5694a906f252e445448cb8c1a11c446554b980e201bca5c841912364272a5cc06f00d6246c6c154ad915e52ae038806b12fb376420c91789237182430694ab08e2246c12f897ca91301c4037806b1afa40e681c828520ed24be037806b1b0240ec142907a915f52b41bc892f291222baa5bc27f0502367a457c60d115d52d6038806b1bb6178c6e5548b819e01c40368f8122e60d1c2f1914d2662461a457c0d1019e0314038806f00da01ac19384851ba63e04852917321fe0a0c4578347229a4cc48c385e3291552ce038806d092a1402a55c91504be25ba497d48900de42a48c294af01a252cca44807122f224bca55860b080e2302a59c28325864412a58c91512de097c45f54af80d63762497c06d291201c428188ef925e0e3c47754ada91252a489c54ab818a12148c254a9819e1bd474c86d10b0d5236062847ea9131bcca4480cf0a22161c062948d2269529e381925ba4b621e2a52c5490342074aa51c7f5096922ce2a783f8915322cc1c788a8a943152437c549f80de01b41d8833106ed527612f909aa93735ac13f8d94a92b01bc0358d7920ea0a1481b548f85060a0482154898da2145c28886f32912033c2c180c500e2523c3068485224a5254a458407117552668929497882e446aa4ac06b1b5601c4892806d1ec203440628061004e005c141828121be415419182b5057a0a9c15f90bd1cce1be416c803901b214ac29683f9225a3efc88d8455088207948e6549380e201ac6d3828120a15246038806b1b4e0a0c86d548f818a01bc843948d8c1a1212996c6cb265a485aa45c6091181522638791351eab03147aa53c583c24f12a43c2d32375521635986b7048951ce1988386a607037c0f481b30a3e4d649819472a907089ca40c2e104d151fe2a784c4a8fb007c013802d0066454c26454798bfa366aa3bc0fb0446167c0c65473820e06cc0cb53d18dba1c429cfd22304e94de628f8198a6ef02140418d8f267f0e046ad429385a20a4a99ac1e5021a053296cc06503da1d42968c3e70d714b2629b91d6a54f0b64136529b823a13cc0af528583ca04340d6933ea4f31ef432d4f299e52196a923c3f700b2176a312c6250d713d1e5d6838f16551896312850787ce10da0b0c5071e663a8c0b08f46a44f20cc30c51d59066202a8d2c06f04ee00ac06a46698cd2440e36c870ea1f71254851c6e30d7141e62a685ae8d43155c35086a50d46411e30c923f0dfd1a862ab86a11fa540ae37b81d503a6014c0544fd98dc613ea7e9c5570a453ee632285b70c313ec602b80ac9f5744846d8841722553ea66bc90811f43105c8414f9fa0e2421430b908c9f37049419f4f858a2e1bd27bfc6d9244d39161598e449ee710fc88d4f5788d61a0a705c08f0116152429f4e059eae382c21e8e049eaf10fc2208f6c9eab1a442424f4b88d20fc488d4f498a1a3a627a3c4950aea1b6c27f4f43a33a1c027a0c84d0ff612b279fc42723293b0631986350c6e19ea759cec11d6606bc6f64f258a8a3c9279ec6430e213cde37b82c89e6b0224045854f0276075a799c54b0a0e508a795c65f1e5320543a84f279d7a06bc6f24f25811e022c2b8853e9e37109c30c4f19884e148a78bc08f0116151c76e4ee3884e187a76ec4970a813b4637b81d49d77006401582548b2721e441085928bdb17b435c4eb18e56) (ReplayFast.packedGroup 6 0x142c4ad497991ea0f440be88b9115225dc4b9896f11ea1afc374885d0fea21fc1e8806f00d635e42f18db11eaa36ac20a8da50982256e25a895a92e723d443f88b9115225dc44283d1018a01c4037806d00d6018468b8f2302fa1304a668daf1a72146c0bb84cf0dbe358430385cf090a25cc3028dab08ea190c22794bf1b46467c38689789e4722e41e8887f11ea345c062806b1e46369420a8dab0c0e1212791c3d102fa23d268bc419018a01bc68b817d0bb2181c24288bf210e3b5e14090549a2f105c20c80c500e2345c2428ecb82fa526268bc07100de22fc0be949921021a7494c48f591ea345a696c97308d6253a68bc87f11720314037806b1a5a360c68b8dc1082a3b2c6e94d17917222a44bb895b07d6345c3774ecb890a3d5430394b512dd34b645c887f083234b4062806f0bb23b2c24290a51a3f347c8364ecb80de3b2a696c417083203140379161212e121434e8d6f276921fe45c83d1018a01c4037806b1a5a21fc6e5909d22ae106c8b984850d3a35bc87a487f80e201ac0be8da7295221fa766c07100d605f46d34d2d91720f44038806b1d9a34b46894ecd80e201bc0be90830bb2524c45f4ecba96622fa47ac8b907a204ec450839711e934b66e58d2b8bb2347c8334d1380e201bc84e43d1917201c4037806b07a23b5c6918d131e1a52b469585d91a3e3b2a695c3d100e2344c7868f0f295a34ac7884d17a9462172689c06b00e20f44788806d1a2622e41e8806b00e2348c0378ed7018a121434e8d6f1dd50f461e888b91a2e52346964d6f850622fa696c41708323c1469685d91d9934b60378ed91a3f0a0445f4d1787a2105c20c8d1f1a2e3c1478e8d2b8b2e3f3268fcf231e12346e01380170a2a0fe268bc06b00da344e2ce85a103110f4645c806b1a5648f46968885099e01bc68b806d1a22347403083d11a36349ca56844f1a52060c26e84e51a2a173c35c81df01d252fc6b78d1f06fe344a696c06d00d6532428781889a37133c035806f1a2e01c40368f55069634b468a85e3030625bc36f86050d6614021e8c06b00de345c06880c505c20b4c69692b31a3508b6117822d0e490f3e2f182e124e61f2c204801107a20f3c9408349068a533e374872510b553262cf8d28a47b01ac68e923d1a2a060c694523d80d634ac0368207031248f42cb859d1a4e3f34a56523d80da01ac68881df00de345c69588b9019e01c403088a9110a258c2c3858312ee146c20384d109aa100c24b854712de132c36c948d1a4e03a4374885d0b9e1ae4302832b0e1a213c68f822f05be0d1c91e48b9818a01ac2c5840f1172532423f8d26869701b40358d1103be0314242806f1a2e01c469180610d3a3d5468d8d2d0696039c22e85e30f9a1024006801115351f363e687cb239e49cc0048146a993162ca6454cd80de01ac6c1817d1af1532e35986ad0a01532645c948d29911f5e3eb8864a993103c0358dd300d6103ca62c17d1b55525637c88cd81a2031434c8641064522e645c949502fa2332436c08310d923362079477119952ae3ed8786a9230b7c3c648cda922105c20788a9018a01bca558485214a45842ec906d05022332a55d491082e103c454806f0c0e25fca5594c90bb25312a64d1611eaa45a2a62c8cd296752cc1408285214a1a7483e54b3a07a41b4141869d209552ae062806f0bc611fc8525491881e22a4062807100de45cc84e84850d3a524487a5495881e0314038949508fe3c32a48c283292152562078417291a3c140378ed911521764766828129232334a3bd1e70ddd50366f181df1bbd4ce601c92349173103c06288b908fe3be245cc8b902ee103c062847f226522e6036806b031e22e4454851b098201c4207948d293122e6207806f00da133c285887f082e22e489a90871ec2401c88d84e509ba03840ef85d90b9e415435c92c10e661d74424814b021a0d1c7df837f222122e620b80c500de121445c869d12a617648409299850643624a9d48f292922e620788a9119a503445c487f818a01c423f9124881f22a4038806f00da01ac239887f081e369c8418f5f225252a489389531dee130428d8177099e139426e90030b9e17640ef86b920a24b04399875d1092052c08683471f7a0dfc8864953881e01c443f806b1b4e449ca54912900da3d7c037908308d211cc23888a9019e049401d810512a61ccc39a873b0eba1cfc3aa8723274a443494c8e632672061ca3b81c103563ef409881e50952051c267851aa67301c40379083018a005c86d949105a64ce418a529980d601c46d3803b024a033c0368097107a06ac0dc81b320063ef41c0947721760ab486d495380d601c46d3806f21061d6696085d920a1103e43f807100da103ca648f78881f103c454847108d221fca5994c52956146c3ac94ad097e254a740c0c5002e029a3acc40f115211cc234887f296652ac28d84a903060314038801700760414a64902511963a043ac81ab014d1d660378071213e00ec06881310eb21ce4960931120d24a6487b48cb8372232aa64d4b3081e22a4238846910fe52ac28d80cf0b06151c4a94e1d9c3a3e540d98e2c9c3b06e40d68e1ca98f1bbc39691e0a98b52cc0be846910fe52ae038841b22ae01c4037909d0bb2419c14088b6a0bb1d740a249538df218f44a94fcd8baa1be2207d4b310fe11a42398fcd20ba)))) (q (q (ReplayFast.packedGroup 6 0x1c6a688c0db012d232e038806b0306372a444c6e306ed08be0358071045e372a20fc7570ed90f4601380170a960fe2117c06b00e2107c6e483d11b4e0d2c06780c5004e008c00b85150a32060c11785970a8a15346e681a907f210d40538d571b76371c6838049260508be1a5806b00e20f446b2841f018a005c2d786f90aa617546dd822f0fff06ac0dc80a71a0d08be1a5804900d601c420f8dc901d201b469e81df07a2162c082806f1afa018410887790eae4984098885309120fbc1a2834909ae1ffc401884f10ca08bc37788890e3922be0dc9364883f107ca6b487f8082036c465441f86960f44092841f0faf168c9a7441f883e01ac0368188883f01ac03885a91b950f46062847f00d601c46e4834b1b4e01b469e8dcb030635941e8858d08a203a40ef810500de35f4696888500c2181c4b794b1117e0d0412e872087a301c40358dcb099e0d2c09280cf1b9a22a420785830a3625dc24b85470d82132c1f586e90fae107a1a5c07100d60f4443f8e9f115e52b469c834b02fa348a1a5c06d00d6060c0be8d111a2a134c1a54d39915e0314a5684851d3e53b41e8807100de01b40358061002e34746d38d791a72369422d81ed09a60f247aa869d1f5636542f184090fa253bc681934d269d52b674f94ed00e201aca568da71b4a10546d554ada9da3a7ca7294acaa0301c40358d639ac6359c20a8d64a9ff10546c054fd9a16105468254f39b2e10546ce48af9d3e53b443f83d1115e53f42d494ff0df2154c79146998d3246caa77c08105a603743a948af915e3a7ca76887f00e201ac6d38da51ac210542d48daa915f53bc2c58e9f29da21fc1e8807100d6078ca808da71b4a116c20a83c91b56168ca7988af2966340a457c0c500d6018404080db0ea622bc24054f380d601c46d3806d1a72134c22d80d10fa2205c204856b0bba178c37d94f31b61540e68394b3818a52cc240550187a2154c103887f29da3a7ca7f8f230df153fe2d194fd82fa52b2a7dc06d00d634ec6a0c4151a8152b603594ad1a4d3c8e37b8f230b5d53e646e8682a9e71a4433d54ef9d3e53b443f807100de01ac6be8d7b082a53746c04e9f90fe53cc74f9313291a3a7ea77841b1d3e21fc038912502fa3c32a7bc347107d4a0e9418078a9eb1b7c28254f3a9de106c74f94f329ca01c47918f0ca9e753bc20d94ed018a01c47659498a9e316a4a4654ef9d3e53b443f8071222e05f478054c58ace205c3b34ed5890e1ae274fc3d110fe53b420b84191d3e05f4a624e9f80da3a7c2698ed4a98b53bc20c841729da0f44062807100de01b4a4c8f5d21021204a62869d21b153be20c841729da21fc1e880c500e2133c76a817d0a1e11fca4c4ed588b60314037806d00c23c1474f8ed5291a12040f685a30d3a52cc7748df101025332a76c87f29d7005c01394e98baa33fc1fc47278e4e11e2a73c693253153960be887ea9c719342f2472d8e5a1bbaa70c07100da1acc3568504a9bf5234a6ec5a324794ace3eb841c91731ac4282487fa9ba009c011801710fe15342a583f9028222e2695c6c10dd934a639684ac90ff523443f48b980e201ac6948f0f082e3c1a43fc3d10aa601c44ad92b329be05d445c887f1a2645cc811841b0b1a34ac8ab48b98aa6537c0ba8553085601bc03688b9082e10648b090a51f021764269906d050222eaa6fc1750b6153761e88553292a48f44ad92b329ba21fc2d58175117153764ad94dd00e2344c2a9806d22e643d47bb841b08a20a0c16991570bb2419c2d58175204616344428868a9bb154c215806f00da10648528f81298a43faa66c0e305060b4c3a48a9b0e66000c03c54c98e6601e2a62c4d3050622ea959c07125663c3c20c8f1ca56701ac694495b80e253248938419226522e62a9842b00da01ac6b48dd31a861634269896290ff01c40358dca87a30f4443f895b298a22e420c841725665332a6dc0c526f94ace95991670b324582a66d4c511720f4443f895b2999534611591baa99b48f420c94cd226522e61e8887f12b6531445c8071224e45cc20d94d122ad534e16c9270917353144ad807110fe0f44a6985a120460384037909d0b3222e401294db2582419ca1e883aa9b701b40388f770b42408c0ef80e100de427406880cf00c2009c39987390ef6084c96190f505a620fc1e08341228e0eec998857122f64f7421a916ca9b30a043c254d7818a1202a6ac2fb05065222a69c07122f153164ad887f07a201c403594c51b9653240358dd3082a53446e0486f90de4852a68d2b3299b05d42d954c980d636b2a62c87f12b652bc0628481296b16649a754b3802e4c94a51c63f0df1524e13f9486a76b19b438852b3804e005c26183f892e74d3c240495b90fe0f44035895b12e61674959497392b60f440358973256705f46d7529981a20314193497387a221fc4ad897300d6165c94c841502fa3f346d2529992b601aca6283d09ba337442208d0a9d9b0684a39497392b63b341e8495b90fe0f444b9895aa47b1be4791c0c51d971a5c2404973882e106c1f580711d9616744b94ecb80e23b2a4adc87f07a201c44ad859d0b2e05f47e694a92235345e8038419200525e680a8419202d25ce0be912892b71454a61817d223d23d688d859d223d21fe45c88a912ee21fc47a897312de101c35f89630dd221743fa8979082e) (q (ReplayFast.packedGroup 6 0x1ffe2d4847e86930d2c03682c100d604940c642c1821208bc1a5807106921ffc87a87ff05820d2c117803b1106041445b8d13262222f639a8755092303140138017014e0fe40d58490916f00ec0388d1305064c4439a877f0bb2419c73f82270566093a441c07100da3dda43dc0c5002e4e4c9a847ff830604223ccc2b301290d3e0f68144858304241178071069e060c160434f818a3b2c06291af08fd0d261a480d10d310d2609280d1256a4b0c0c18071004e005c68982c107f250c42ec85cf086a419c3168281118e22dc45e842722d90b068ab841b22e50aae0f59490821308bc1a5807100de04247f382ab1ff20d241a782c1057a3f7c14080c5002e029c03886f9116e153423f88bf08d240821a7c0c5002e02a21a4c07100da3cbc082806f1fce00ec0308027002e38b404080d906920d3c3a08095012e0a9c4658fdf2582089c39a871b0eaa0fb4098901507ab12a41fc434f80e238b406c806d1e5e04140378fe70e6e498496093a51fbe403c2ec938f202a106c810434980e238b406c806d1e5e04140378fe7007603440628e1d069e403c0f582df0f1a0a047ef831f054e0ad41a48fee869f0344062807107023fbc95c834980de01c47f3822b05b203640408061051e1e643ce87370e3a1d14960883d1fbe0fb42ec901485570d2c038806d02123cbc082806f1fce08bc98882d30e664a243ae93a5201e0aac1a48e2d1c3a0e0492a8fee86930d2c117810900e20aac0d5806f1fce4c4439d872305a60a0c07180c5002e0294153839306250aae038806d1e5e04140378fe726221ccc39a87550e7e038c01d8061026212a4a61901507e20fbc04b8d151c5a3fbc9588fdf110635da084c34b045e00ec038806f00da1ffc1a482ab07aa02ec0ef81e11ebe3cec7ba8f530836225c98882831ed23ddc39987350de6495c3aa94c3095204c4007810904ce0d3c28a897687ab08bc1a5807100de01b443d909b1eea43cc988828305a645cc43e83d490f708bc1a580e1007601c4037841b112e08443bc873700f23a7c43d93110bb2424a43dc0710bb243aa248c4a902610aae99d82ab112e08bc20d849106920d2c070803b00e20184013801710f604140ef82110ef21d5c930813110a612a41a083f906f6455c28c94bc912f162c69c487b80e201b401380171ed222cca4a42ab89220d243ff822f069601c40368f75112e01c443d8fcb1cda0344062831f064e18fc037807121361a4c37c917703920b8473e8081055539b6038917290f701b403882911ee912461a487ff045e0d2c092807100da01ac0c4849110f63dd47e58291112f077c08280e100761db43b487570eea04bc1c7820e90f708bc20d934d0a2a143c28c88971132531c452449190f608bc1a580e100c2124420d8e811cda4d342c5936503c611449a24e8180e201bc70390929cdb01c416f8e6d0702539c7914e6d80e244f4703d4892929124643d807100de426c15582df05b24514214c38121910aae03680711eea01bc84d80e10076005c01283d52582419412a82a7057a0ad473e82ab21910f560ef810501c200ec03087330e6a1ce43ae87490eaa1dec42481310422133c254858b0ab622a428d43498ffe08bc1a580e1018a01c4037806d002e06ac0dc81ad0692426c7ba8e7d1f96077c05282a707aa49f415b906521924b0411382d9259d0f5603680711eea01bc84d90f321ce4c44141878d0e66451494483811fb643221a4c34b037206ac03880c500da005c1a480a71c0d0d260d5834b037201c4062806f002e0d240538e3a8693077c1a58105035608bc20d94130372038401d807100c23a047398e7f2912525472a90e726220a0c41f878d0e661cd41a483451cda1d741c088491c8e021499b8d150e92124421485b907a952260138017097f12fc1fc50e780e20b4c16f82d921ce0e048595413835601c40628017014e38729b2c5150a1e146444b8899114a122436084d71006504a9a6cd3911414cee1a5812500da01ac0c347ff8ffe077c036807103c63de41a5806b024a5234981c59d03111ffe06287ff08fd4116930810510a6096438e4f2385c20b648664e9fa9aa01c4a448885850241123ffc34b110a1ffc035812500da06242d194b28fff08bc1a5803b0eee1cfc230812500e201bc036806b00c24ee43ff887b031214542878519112e226445284890d821ba4431885b0faa1ff420e84db07e20fbc0828d110e3608b471d48cb802e4cea442c58b045e038410887ff819e06ac011807106961ffc70e81a90a8a06e437c8e7f0b3a3c8a3ffc1ab1d0108be038806b069601b46d38d3d020a08bc6e588cb1aca077c0a392610ef222143ff8dc90b463a7c06d95029d3f168c2c5806b00e201b469e81df042206e4a8147ff8b1601ac038806d1a7a077c082814724c21de4062801701d21ffc108488580d601c40368d3d0696369c11788cb1aca077c082814724c21de4a468dc901d234e410881ab037222146834d398b1a103a442c0e900d601c40368d3d03be04140a387650e46473c0378d7d018a018400b80a5054e3a7c6c58d39056e11c42338d99110a0b4c0604e9f80d601c40368d3d03be04140a3875f24f601bc6be82d91fb534e60628017014a0a9c037807100d635f469682b71ada366413f82d301ce0c52688c1b91a2134b606280170572029268ac0850456) (ReplayFast.packedGroup 6 0xf4434984bf0cfe525430384908d33474420444bf9bae10546e244918212096c1a5822f05220f4423686f3030654040ef806b05f60414030845d0bc60b8444388c112fe12446df80e9112e2a6c4b784d30b2e370a248c2e10bc6117408283c90092411441c865f242a218c3c9828b044e1c7c8e782c1274a21ba236c06f00d653fc6bd43d1818a0f42207c59d08fd0f4634e88cd0eb1096e12d94df0521098604080871c79096e0848419082e0d2c01d8291045e060c03783d104c2103c070825b08da42542488079292a176449744918832105c03784bf212911b6070841708320184248846d0d3212fca4a90ec8d334b0434c44bf8076041445e449183be0384082931105060b4c39987370eba495c424840708064f7a236c1df01c2105c20c810500c21764a4a90ed26220a0c16987330e6e21f4939875d0806212212dc417083211b412d85d91ce9096e20c841700de12440dc808101c200ec0308017004a12fc03c825b0ebe1cfc98b809484b7077c070803b020a214c424825b04b20ffc201925288db041423680e10832033c0378e3f1c6a0a0496087330eba495c1608849274a3a3c26784071ce2161ca41870d1d2111b637980e1083200ec08281b908da1d6c03c87330e6a1d743aa88490262133c254851a8eb75254497446d81c2106401d810500c211b425f93110d33525482444bf8372077c070803b0e6a1ce439f877b012a0e44107446d810211b2207c417083200ec082807100de01844bc8fe9081e38c404080d90bb23f84236c22708da4b041ff8ee0881f103c2ec8fe0881f01bc7f4803b0502089c207446d844e0a0404080d925821ccc3ae92571aee051c20080bb04d109861a58109045e0a441e88417030601c4013801704c212fc4bc42618522522413043cf891634a2130c291045e042420b84190de601bc84a81df01c20d2c01d810500c2009c1e785490a9e10d428d915d099e021c22a83cd10922a6c3af87670e361f441308408879f0a441178109082e1064379806f212a077c070834b018a018400b80a71cea02040dc88a1114a1bbc43288210b1e116c26994cd079e43b4a73916487a3106420b8183019e009c011846d0a8a0f442a68597035210d480b91631f8a4574269851f250911b62c584170832060c23694950076031403780171ff643b483d80e103be176482482812582089c9418735035606e43bf8e59258e093a236c419082e11b417d806f050624bc248c5d9212911b6071803b00f21ccc28785150832105c0c1806f00c211b42ec887d1176425480b840305a652e2236c0e3007601e439992570eba041403794c30832105c84a901720be0b4c4248227080e09a2215c4a70d710a461a5810502120494037806d00d60a4420b841908561244852916107a2062423690ff01c64c4414182d30e661d7492b85d920da1e14113834104d20b04a45918489230d2c092806d00d6062421585a7247910ae08484910aa6134c21588ee8923042434c8291082e0d2c20c803b020a049406780c500de01b403588a9031252348529161128a088c3ad81ab292a43fc98884910e691d6e06780c5004e005c45982228d33031423f82910212106420b807100da458434c85030aa651dc03790a50bb2347a34cc1090522106420b916100de429434c84d309aa1ba443288210bb241b4140858f117d1a661a5829102121064092806d00d6258c377818910ca081c1a4c8210b290a461a5812500da01ac0c4806b02120d246e984151b820a441e88fcc88db034434c86f8852304241a487d9069604140358dd3089e033c0628061044606ac3ad846d0ffe030454d8763099e134ca578291238206846ae47ff819e01ac08483491ba610546e080c5044607946ae81c31f991f66037806b1b06034416982e11b3e4ad46ed446d88e611b44a7475b8102020c68681c11ab90d26084834b018a0d2423f44918eaa0e3c0974349820a033c062806b0046005c2c585a1085637640f6845b09a60b043b3821d102e22642b3851d035235740d980a71a1908be035822f0692256c6d58109082a53ac6d2422f845e038407180d90212106424890df1ca221ec7fa4491818a4df4084841900e2256c7039498881f031400b80a909220a9c3ad8783049d08be084841900e201bc117840f2932421c96085d920a9103e1a5822f0212105c06880c500de103c88e908125824c4482790d925761a7415fc2bf0eb34c4c242440f869600ec117807929b617644a9422f845e0d24a75895a86934cec06287ff00d60d2c092806d03190b060f684d3028d08be399875d0212106420b834b00da447488d8f5d020a08bc2d488f52002134c424422f8212105c03790810832446c39d87230e661f6492b80d1018a01c40358025090a3d5433f869d1f56436422e85e305ae0a0c18a92710cb60a9c6a690b882130314038822f02120b041a4840f29521ffc892440f82120d2420785a51f99103e160834b00da01c47af810502120d24a789125081e44a40f6806f210617543ac8147028a133c1a08cff1236146a3acc22f058201c4084834929e24494072806f2106473c39c8758881f0b04038810900da3d7c1a494f1224a01bc84185531152103c4bb8883118e0e6c1a3836d1229231e1038937116f0f1494b86ee910708bc03882c102120d24a7891250aa6103c0378d6f2105))) (q (ReplayFast.packedGroup 6 0xe3c61454e58d920e7c38054e3842a0352a6ac3b129a9537e43c86fea9bb1b7c27d54db8b6e1afca6754d78daa13eaa6ac6dd0e2d531e36c85bd0c0949be2db86c524dd530e8ea8528a97b1b6430253e796b24f9c5af54b993720e4c59d54b3a7de49f693e8874a963143c27d54af83f204640d454ad873e2ca2a4cc6a9095d52561f585daa927050c281548b872e52261c789dca90726fc1c98b40a78b4f1494b49f3872e27ca50bc397142d52061cb8a12a7cf4f9c5b253f1a83a1af49f8547b96fa1a845ce547790be1bbaa2cc85d0ddd51569d59282a8a70e6c0c98386a863064c1cd882906560e1aa0dc82f10861a0aa09c6f31ac1503e2388682a7df1b1432686fea7cf2d843508b5aa7674ecc65453df81fe0c9a9e3c393166d27661d783709127276444953af872e4eba9e2c397071e276a9d9c64d19414ebe1c789d29f5719447d553ab872e0e3c4ef53a5a1be3fd42c690e2a743097c1a84ef3867a3bca9cac6470ca2337a651c6470ca2328a640c5570aba32029c9c6470ca22e329c5c48b1fa54de62458fd30d7a4f9a9bbc4ad09ae10542c75365806a0ce49b1c4a10d7147e624593e123f212b29acc39b10dd4d461cb89c2a69b467473a533f872626da99dcd2f1b5920664028818a66f0dec0c35331900a4f8298bd22109694c3e4a2818ea3cb16548f286eea4df49bc95d52cf8c8a329a963c4070bc94aee2db86510c414ae63238730a56f15742c852b5846a176a955d2150dd21b045b952a78ff6219490a52998c8e467a94bc9bd07262cfa945d41d0c8e20cc43b870091cb23948cc5285967226b459a945503765162941c9c107262d0a77fc2530bb53bce7798eff0dfa3bf293ec85f242949c650b812b195d49be4148830a4c719346a5525583e2035291ec397071e27528f8c06524c547be1cb89fca3a31af432885b727e218828b2d3ef2439439e1728326a19341ec1cb838f139d41ee4d883931665224e4dd83931679222e449888aa0cb1b44389505f83e2088a449c397071e224a4ecc38f072e2762827c2f10cf123969f7861e9117222c1c988e4a093036c9d5504584024e8281cc1e727291e6607387988eb7036c3ad50178d8a538a149c0dd05253f8635a838689b71b0426d487d8c7621f2350c6470d413f6e0f493789f8b0874a29424d807a09327aac0df26b13cee07f937c9a8f0ba46a34d8583ee3612770c10d28f53b2e07f92ba9d3f01049e34e8f85b60a3a18cc0e70631218622a886090b30b7442c485780d2215a6c7c5491b1d34a62a38d2892ff08f44bf488783fa221a25fc1fd097d029607880a49a2301046884e8185d64ad273ac39f242139c610193309a33152468c4e6d81e64e2a429c06510a520f606c883c9cb318e4a0d47ff8be21ffa71fc1fd275d38f631391f09ae335c46eb80a89c6b10e421b849707b2132a703c439086e0f94a074dd7803e10da6e2c5b70c3d363e0d0853e9b1306846bbc53d0d6e0e2a6b8c0c9054a00cc21b4d6f85e203526aec4e327ad355624b8d4d8276132a696c46f0b1d344e6968d1291b70e3c1ca88da9a731ac41c24d2d871e0e5432088da9a5306844574d1f846609d268dc33106dd34563f5884a9a27239c320839111ad33fe30488f699e30b9c13d497f86aa09e24bbc23304f125be21a935e92c71a2c46e86ee92b71adc1b9495380764aaa4a7c04f251525160888190926f03cc055492f85524c3a48dc2030e1a161248ac22b254d23d636d849d0af613ea477c57b2899233602c814089b7122426d48cb8a96131a463c6cb0d821b1c67848c181fe03ec2d848bf81ee0c9a45ec38b056a476244bc039112d22ee11382df04cd22ce07693b2915f125c29e48a981be114c8e648a58b9200d2398c6bd0e6122863148436913308ec8f7489781b249ba442d03905062212443c5370b09220e2a694a2910307fc1dd487d853a0b1a43dc64d0e0221d43d88823069a1a9c2f347ff8d5a1acc911834b85ce09da084d2b70331029615b8057014903162f1948080c30314036810900c21ffc43d84191f0211fc3ff806102120d2c036806b024a062443d806d08323e0420b8f6f0baa46ba43dc06d00d6350a3ffc061021221ec0628027002e11fca7487fe8f3306e43cc487ba9ba04240308d1b0fff01b4a7d841708323db23ecc4151ba91cc639886fe8eb701044574291844e524a030c29129d601823acc59d0e3f14742c1471b83b206a225fc537035111b6282851a87a3162c23f425b83be039c54d422f84aa176a030c29129be042412d846d00d60f44a7982d3052208bc0c1950101ce077c1a5810500c21d6c6df83c900921d64440871f097e083c68a871b035606e46c7822729fa34b46b8475988da0b4c073806b078236dc9bb806b1b7e01241e481df08da041403084bf0e7e1d5468a871b1b1e089c3ac8d7102620fc468892b129f912fe3af84bf0e951d6e084825b08da01ac1e894f305a60a4411781832a02039c0ef834b020a031400b8415112e1f641e08db30eb608440d581b9014e53f23ecc2d301ce077c035806104261de438f9261010a020c9d28d891aaa0e046d947858eca1eec9e2477f851e1e746d0475b83be041403580610e3e02140418d89070235523acc06b035a4cfa38fc7790eea49843a484bf8806051a1e8c3d12531124606d936287a30424035825b0522) (q (ReplayFast.packedGroup 6 0x18f411755c387b210daae0c6472981568e1ca8b1495fb2bf49028580a3030cdc2e186b89627109c3504afda3022bf4ad24b098a9e568a57ecb132b5e0e5458b8b0915d611bc2139417240a2bf2a0bc555282e4652936c06524d9562ea7c9214a8cb16dc32894651a954606aa495a52b1656bc1c7839523a2460435095bf884e2b2aadec6470d0556ee2ae925b29814606573842715ce155c23e8469230156e62ae8c16ab6f4f9442255b58aca53024a0c941242956ce24a8509098956c63268682ab5f153cad6c63d0df1562e047958b110e1614ad5c0d3040647caac5cd292b1556a62b286feab4f08e412a55a5872a0e3c569558f8dae0cc41c288992b1d568e28b9592ab43049410381d2ab3f064cacec33107620e1aacdc28d2b330cc41d883849c0f152470346258da241949f9837f0c49565e1ec843aa9af1254a6b559589ae20044044bef8d7a1b0c5f75163a2c645d420b8dd4a3a30e3c8e8559382761332ac8c25304a200d2ac7c3791a3556361cf928ca9af1424a6b558b88760f941ec958495772aec5a0558997b630b41cf8cdcab0f1b842e486b8997715942ab8cbaaa6354c455a55858a9e3532ac1c899070955d635986af2ae954ee198953b02260e2aac0c38b070e0bbc152452f8a5e10e2abfc6ed10ba0e544038ad315a24654567557d88d2163aabdd087050636aaabcc39515a955de19890faaaeb09c430255738d6a0e12ab7c29b0595268635e86bf18e91fae36f86b88a5f55bc2978d29134255bc2978d290fd555c619883ad070955be297863f26b555b641888230bcd55ae2a3849700ba016426554538aae202443a94152437514c90d43e78c7a0f9a91fc6512a1248fc6a5556986621b5c35c52b5a56a0a92ab2cb5916ca2d6cab28b5caacf0e5457a4aed891e2bb2ab2c5572abd558e8f39214aac30cc41c6555faa1248fcaa7555d891232d2a89c9a10fd526761f295128fd71fac4ce49a1871e0e5c4d0555b872a2be2aaccb3b07222ad2a93d527156d4ad62e192b496072c0c1ca8b7896270e545895557871e2feaaa5c38f2a9555564d39553872227720cac1950eda1d5c0975551851a0e2aa30c39b28c12ace5598b38aa9f194436286fe8a5f14bc21c5165a2ca5422a67c32d299d55361ca8afeaa970e5456d5549871e0e545684abb87222aea559c3911565551e59b83911561551655e9543871e0e5456e4abd957a0e445a15541871e30daa9fc38f187154f60d58892aa770cc41c59507035154e636a86b8aa1706a4a8583888a5f18f429755378dee381aa9ac391166154ce2ae86feaa630e644dc552f834a0ed429e86af0e2554b612f840720ed54ae41088030ff61b1c244855d26ed54a629c86b8aa4f0e4459e55258dc6056427f552385e20e12a90d521168554463288b80a7e71b44387452f8a5e4fcca9194a12a2126861ca89a0aa4752844cec99d072226b2a8fc055015954461ca838f134136262a48d88a5a30f9496853f3872e4fca1f3c033003e0f9aa84c5b70ca218629f9c52f0fd70e4c3f553a1871e49f61ca8acca3a30e5456b47eb87322aa2224c7eb08910f9e1f383d9045d3d2e1fc85da8c2b0154053452f8c1a14bca5090c88a5f528444994a10c2a545c334842523a214bc4ee89ad13ae270c2db86bf065a1bb442e882f109e1864244864326662742297c52f2942544430a8d39076a4a0c8e89517011e0dec21b802707b2497c06a82c901e60e3c4db8f4b135d474630a852f2a2e19a4a509511072609ec21b83d9072e0dec5988b3b163628c4472c25f07e2420230ac61529422394941951e91cb4a0c1c994890c2b5284449852f2942162ca8893f31bfe474493e89df13ba26b44c786bd0dda216c8ce87ad11ca270c1bd832d0c2a2744a8483bb070a1ac4282860702864e844eb551181920c6c21b82c92183007c0534615a33a1af4244855d0e4a530430a90c0a7e71adc29c838a91cb277435e833107160e1429c839b251a1c044e8865111ca275a93ed27d071e26fa93ec38f13821af4376885b233a49f44d594e50ca2181c4dc527d86620e2c1c2853907364a3438089b30ca223944dc51d18a5e37fca50839327e60e5c2128b431662474458d919910ba0fc4a8851d1a4fa1af4198838b070a14e41cd91d10e0254863288b3aaa3f2754a8ec38f136d52261cb8b38a7e70e5c5a0528581e6029a8e8c331070a0e6c94288e58dc20564282452fa94247442978893291619a4a8b828d084a52249f989ab11ca26e2a44c3972a2e19a41468425072652e458d88e58b6e23928e8c60d23a2528444951d1a94247441cb9489051a10941cb860727e74fcca8dc38f13ad4fce2db86bf27e5520e4d7839316614a0e2a286f8a3a30a34a5084250c0e4a0ca4191d12971546625281a70a7954463f287f52a2114be36890650df21c3c1be852f0c49545e1d895158dba1c4aa89c51109f5544625a81bf0891543e1989470a95b52b45cb550d947a291451f86511a95542e0d493749a7334e43895509aa1207ec0ff88b9071554261c283890d6207e4282550786620ebc1c255058716540e1c281fb0351540636d86b8a9ff1594291548ba916520aa7ec6470aca1cc297cc08f098a131c1ec92f8a82f201ca0b54fb871e3042a79c38f185553c61cd834ca9df0cb419f54ed871e304aa75c38f189953a61c78c2ca9cf) (ReplayFast.packedGroup 6 0x2c141c88c2aa7f31a1442193f91081550e24f86b8a9fb0c244b154478c8e2502a0cc1932bf94fe6417919d28c94f9e5a28b5916be109c9f353a1a832478295ac3f108d240ae90692a29baf036c39f8e9e901340ac2a48dd7034223bc068822f101218241ca838f2742474455f8acb159e2b5419684890d9e16dc1f88f40a0575694117902a944b0c4451251f3ac02476602b81d694fb092453e502b872a0e3c9d091d1159655945684ea58c8e5392645d2a518ba57f46454dd7ab4a03443068609072a0e3caa191d115b22b5432384710d8a47b42a985571c0e2b426b8cabd0d6e1ac42a08587086e007c1ec96012682176c6b8851102ea1bd25f7c4271f712af61c59447070d2aee186868482ef03441bc81a1045e381c2a480d106621b5c95a85d51ae21bd40bb91d8904b060c9fc48098762563a2c9c825108112c63228ce281a33a9455d822f101206849f28ea50a9256842c988ef2b3a2fbc55680d10aa653f444c40d1834257942a4853d1aee382c29f8487094654dc6eb95cb01a204941f584b08b27568440481a127ca3a942a48e070aa61be46b88207157a549c44c92ab08de164cae04d71ab5607548158089019247cc9ba8d71261156867528ab2aa97191c36486fe9d4b3a94aa553e58a9256b295ac38b070e0bbc95a4ea5901206842a4822f1d4a23bcad695a527420e3c1ca8acb15b22b3c23786c10dda4f9442e881d0fea1654ad0945aabdf0fc48f04ea59012381c2a995ef2b4a3a94aa186bd071e0e543da8ad89c0f06842a48e070a7d3a963038ea4ab9758040eb805500ae176a752d543071e48541ca91d110b6219456a919d2a56553c5678e3d8aa63462562c2352b952026562822f101238f47528b5316c62df4ab28b949d4b2b1411788091c7a5814aa3889909160fc491092a3084e1fec7528b28ac0b2b148fcc22f155938f65a58b25170e2d6c71e8b74958b20240d595ef23f20e545628b0716222ba4ab2c48b2ac948861f8846924412b161c78395158a2b8456086c307e211a4376885d10ca1f943fa8821089612d42c785952b0701040f18490958b0e3c1ca8acb1c7a122c562956587e211a42139221895a11143f487f8a3f30e545868ae315862bfc71ec3f10d864884951480990125674ac19599033638f2404d1f92aca2acc404960396a62e745be8b95084e0fc4234938b27ee1112404d54728ee202455e95271132109c9c551d9abca4764ac085db003a1bdcb005565845e2d145ac8b5f084e4f9c3039564a3f347e4aa5560183a6075c07780a8abff056444455fd89164682afdc46f2b794ad695a82a52bef007401983f8a3f357dcace81932bde0e541c791d115962b4421383f123f138f636e83b10662545c9e88e3d0b0613c435c55f987e22fe2a37c5bd28dd57deaf79543072a0e3cad291d115962b4421393789d43122c75055f58aae2b42af9c3f118dd57c60368186abdf08bc9d055ed8af6346267dccfb0dd557aeaa58abaabd34e8455655e78612250243dc33707091cb6364887a89631cb425855e58d6a170cac055e38d7e2e42556caad07222cca64ecccf09163272ad5c0cb2b55008604580212bb9575e01784a723015736ae88384ab8b022c06580cd07765772a9acf63211236b4870900929ee444a5f5d22b0bb50a7e35e86c30d7e2faa068d2b501a20a7caeb422f8a9e3f341174d55972e155c5bc422f9612153c6aa822ea9fb1ba443288210b1e11bc955422fa40a08ba57ecb1b15630e445534899aa6a2aaa117c54f045e56b457e889915622aca8f3c5b70c8a186a558cab1172a2df45cc8b532b9a2dc2558cbef25562ac43da4bef8d861b045904ab189ca1554aa344e5955e0e4459a422f95fa153c55884971e2e34a40d084c50996154cad5813f0b0e56cc27291812b021ad4198822f29fa479c2388bef2b8a2e7459686470d9247b2ae2d2b92b8a2cba5f7cb9517de1ed28f3cb511732479c5cd54fda9fa2e1a558cb0915615786af08b7f0aaa2dcaaf0c55d0aae2d9a558d2051561479e8f39214a9fb2d2c5c18b89170a191c90a94f988d653e2a70c0cf0b0a5382558c13b156151ee518839114354aae55c8391167d48260fa81d29563153cad784cb0d6e48240c98afd29fa2ac45cc8b9516fa2d4c213947a9563121c558885d255553f65ba8b6917062e245c394fd17092ac64038ab107222cf459891a1166d2ac655b8aab23422ac257ecafd2bbf153c7e655dd870e0e2404695d0abb7022c0468388abb31254a8055d7aba200d40ce9580abab0f0488055d38b1a43fa809d013229a16348a755d1866e0ce401a46ab810e1aaaae7c21b03b203b40c455bf8b860912abfc2df29b13f8e7f183c120952bf62a78d5515f9353637686c30d822e8a57ec54f1a9a153c57e95ad092a2264ad28b092afd482609d854f03ae5604904801d015155feaa595cf0d860e3c1ca91d12afe56fc56855cf871e2e945cf8ba3175a2eacae6c4712b8f109ca0b48998a9e0cc41d886dd2b3a0e140cd95c7054a226412055c787620cc41c2958305e25354ae3858309ce1312ae5c2e50549571e24a95c6ab930bc4388558386620ec436e958306ed571e35b83872b2707f42c148998d6e1abc2a783b1070a22641bb8d1b02e6564a921c13124860842ae2c6c30f692bf657e81a11a523c5cad592050b0d479e23491e6845f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5495a8b64989f2e1c3988b88950f32546278c6494e729cc5438a7f091615948e94c9b96722cdc5988b33191f155c95a4c6b97122d545b295e125693186548825f19c12f06252853c976f1cc4547cb370aca2cd2538c6eb242a1b04535c6bf197d297637592152bc518961c78a5c8a4f16fc31d829d0c5e149c0d085491aee0e2417b870d04064dd2293c5bf0c760a743178633011e475c21a802707b20f942ed96512c92149c30686070cca1a4c333837b12ee1be4164854f014207240e681cf26920e2c1c486b1267a2204282851b21c236b480490891f8249fc77d4527ac9216fc31d829d0c5e18cc21a83e507b259442ed8247004e00cc8eb808f084a190c0d58611281619c4336964b2cae09d406b80a106561ac416482fb1afe03ec37c854f0c1e189429386f314d629c42388689282e211442587911042163c2a9899d191e0e3c5fb8c072c6a4882538c2a718c2399c84390bd2236011497f4a6b865629c45e08be1151e337c63588e51935149e358832b048e0f642128643176e29ac2388689108621143d488070f22149c8ca838903a21c34092899d067e323e5b58b21231e28da535cc61191e33245dd8a6b241e31c2664d64f29f5323e5208b8d241e2caa630cbd908d20e3c6004bd988d22d425dbc32b14e22edc5e0d55708d61a2442187a9100e0cfc293812503a12ede5f08a8f19be31ac64d83f104be425a538ca3b17022d6c5928b4b176e2e12312c3e507b22f0453886f318c22f6423886891086212c3d488210b1e154c3128f9b03a12f665ec8c631516334c23494ec98c32c8c51c8b7b16ee11c4a764bc1999233345ea8c8d150e317c5dbc25f07e211ac84a4a7194e22f046478c4f176e29946308471241d323e6318c4f88d2593a5e0ccc9199a2f545438c5f04be11ac8524a71991a313c5388bc1191e11a4907564f87e24582a76c25f210d502eb2485bf0c760a743178633086a0f941ec9651004e502c8eb808f084a190ca1d854f2cba182433785f329d2594c28d94eb2c9e0284b2082c907120bec0c9965f29da4f84405872b071e1a14624565f965a2d045b18b87073e4a42b27d64f01aa0e240ab933d0a09597633d93430192593c1c4565386f653a4a75965305920bac45f9654aca702840e4838b07121ac499e84fb197644e2a75d4eb1739502e2df863b053a18bc319843507ca5944a24940aaca3009c14e863b06625664a839471070a0eb49a18d0f0d260284164540b8c7616fc14e86330c5e10d41f2802723ae1b9c047940b0d26199c37c82c90a9e02840e481cd039e4d2406a838b071207fc358933d2ca1502e31d85bf053a18cc31784350dce0f9400f802723ae1094b29940b0cda183ab2bc3852c6f1c2435c452783260dfc29385531a71502e05082c905f6190cb2086f90712153c0c996572816597434296371895502e4218845100e217ca058528acbb4854398855710ba218c403872b27c21a1464d565b873e467ab2bd6572cb330bc1c78b7eacaf48548cf88630e561a145ec839f18555956893911d082e36b2b29c5bf0c760a743178633011e592c37c964f07161ac4b29564b8ce203541da964aaca71b9c37c854f2c9e0e2417b9463267a220419381f5059246d40e7965188da0622b27c19b0392035417582c8ac9b1b9c307564b83360e22b24c63b2891591e31d93989edb128c21b4f698c8e47b269dcf6d1a7610647b4564583421502b21c6810e4d590606480c7077558fe10b85b28087414c73290dd221e421480283c1008558f61eb8412ac77109c62d563985d20eeab04c38f16514aae9559608ac6f0e3c5cd56358916122460b56338aea3f12b18c57128214b1e32292c6ac5f0e3c5b2562d8ade346294ed29d08f147768ee9060a3a71b1c8e986feac5714642d947bf8d8e159424787bf0dfd58a61da819b070d589e1d9866b0e212bb62458aec9913122c2478c88ab930eccae48384ac4b06842a78541027658928eac61923aa149ab12c54f1c69229636f86b90b8e2292b11c1a1070d58862b2921aa3a7474c26c561f8d7a486c3764a1f871e0e5450f561d8916486e42e885b100e467490d8524a9d353a45be561b893e171c3f552918aae3a849489210ac330e041bb56178f861cf2b0ac395166556962a986430e2d1dfe168877ea99f1b0ca674d4d90ba35327a1cf4310812be657c839516d15536aa68b74a72b160c8324ab3ab4a2aca258d395096233aa9b8d31503ba03a49b852ab871e4aaab04d609167d584e36386c91641584609d8517098d56e62ab95b8ac1f0e3c61e560da726582e3228b90ac130e5456c560785e247eaaf2c5b70d9a1914aebc25f0bcd56ae968843aaa934f84a9bd1d50c31549e01984a69dbb153c0d08edca4fb109c22251f9aa92551a8e8d1d12a4d381e93e8b329ae32b2c1ca8b30955f4e5c209480984be41f23dcc3f122c2457c21f8e76845f11ac22241778066575a068c0d1101247e2068c0d110122aca068c22f10121ee406881a12bca152470395ab02ee35c23dcc5492b5a068447786f92a6e154cb03839115562ae43dc8aaeac0f2cc459f8b350f7311bc244858f10361fd43dc55378a920684a9b853ea7d311c44b14aad8d824fa2117c22f10122acca938aad2a8e559444c56058622258ab00c30d06122942ae5c49f2a01237646e868aab430c341848a54ab1f) (q (ReplayFast.packedGroup 6 0x40406a4fe386f60cc4b2b854d01a215243038ce11c9618f434f88890c8616fc2a781c50bb60fac53e835d07020f740e881391e9529f6aff967d2a8a29f46648b0d2d1a453a53ed2150e62467c42e8c810fea4a8c256963509123f8c5b38a7d15ed59c6afc8c08aba7574c7fe524d81a64932b31d2af19c1595e2a4854d01a2595c6709663255d2c661c88b18acc7007c21a965f8d263962b2bc5bf0c7a176c349963ba35639627aac0451ea9580e0649662a7b300bc9ec46a98c0e0a7c374885d0fea47f435484af16ca0cb45e64ce59bb2459c20d918495eb2e1c6728be3065a2bd265accb52c7633025e3c6bd242a217442d87f5233a1c04303951123fa1aa419684af178a19445e35589900a505264bcc9707e2319aa86c3d9006953ee21d85c129d70f642ed4b0799662c1c676532fac062d8a97fc01d00663d2a937c105028d33862df863d0c6632761f3843498db115c9ce4bd597864a8c5ea4b0799ee31fcab28cdc95eb32746368ce1199e109c9374ae995d22c1c57a9657256949fe53c94fb153942e61f28434950f32ec5438cce838b56bc0e24d87a172361c20b90ba961b0e445864fab999256241cf8be30aae49fa4a9c3f1181507160e2863d259507164a99695014218f4a24847f12a65a54051863d2892181c9a48089038a176c35986b50b82170c7d592ff1c964cbcb2f8f9aa65f146c35a86b306f605f40b9967d07022094091854929c14bfe97f838a9f57028c9a48fab265e06427d5d34901120dec7d581331f353eae77e818900da00d20e2c9532d2a149c051863d28924d2404482510ba2071428d969b06f64cbcaf84c4fa9d6313c2a98ea917d221cc3d4833f171e3eac5ca4be98e0648445f44c4f8a5e363c664838f170e2d8c5a98b7d189e355495a51fd8dde0a7c42e885b0f5246743d6833f2a1a544459791fd172154468cf886f0aa614bc6c78d552a2157c6af89671030e00d4275904509c214bc1f4569b86625a5eb3d86e30d72127c7cd41c585724d240e296970321071615c9349038a0e2c198837b26755a666d690e105064222b4bc37b03120cc41ad8384ad2b18f4a2480d10b7e176c02a825525fe476aa13c0c70b1144261b7817306ed42b60ac921f284e40d617982769f130bdc33e4ddda21240d48568ddd107e3e22b43c4d3293557d6b4382492bea2b4ab46c5571905593e2198e58a29f40cc8a783c122090f3eb2783ce9b3b3674876841721e5592642e87f52be6219441088072c92163c291848b08d2315aaf9ccd1193e57cc9514d179a2e3582a70d4e100695a2e0a98122aabb1524aae5113a22644e437e913aaabb12940cf84370a813226644955d19295446a888b82ad0312b464056538a9210e2a7dca8d2aca29b26aacd550aae19445bb49538c7a4e644a95429aca604dc0ce812302da074a4a9c60712a5483e43988750fea217c90a968092a718f4a24968d01a216fca1b86331c9639643218057269206ac95886930df246a40548549039e07340e483f923be031c06b83db0b0a5a4c4a98abd068250a48448dad20ae53ec87049539c960cac358833106fa254ca47968b0a3614140a1920f2a895a4e1ed837b066250a41ee83630311483e524920f2d0d5a3629380a10c7a51242ec847f2d19254e4a990e2ad23066c1d7821504095a3602b93492d1a1a7c18d8d4f0df2073c0e681c907160e241988881266d5a3e1bd835d28e6066c06a4a75a42a1cc442e87f5096a29d43288a76ad1b1a4c97682c6ad171ac419884fb06f6057c0c75689952211a4536568794ae155c52a56858dc259b435c5557871e555ab2fc51b02a604ccb2f8122ad07077c54d555796ca4a8c5bf548faaae35aca479036ad032a349518a78acff59bc34f567dabfe146ab3dc6e326c559e69518afeacdb0cccb36567780ae4c92b3ac201031d59ce3718159222b471c280500b89da138435c4efd82a206224a9d0591dfa402c6d791152aae254ab38c153030d59be064867cacaf2c342ab8b06aaaf595caab566d866a00d2b35c38f16e559a617a8276a99b019ca66553faa7e2e22b33c4690b29320e2ae8cb499033204641566598661944618566388fe1a7ab30cbab0ca22ea2a90d521167931ae1c78c6a9ecb3d9484590e31b5e4454a7b900aacbf070408c8186acbb21744328807104250542c7846917f1595e142827f1af1292e37184a1066a1ae2524ca490aae292ab29c54f22a600d409b84c69993332461b409b9cd24384897913301ba10fc226809aaca30e3c52f4889923616142c082011111313e5c38b7d0aae313a382c7051a9633542ab8ce0ac9f30141f88c14a43f1b8c90f4f739cc23dcc88c564b90ba21943fa88212c924a8c62b957d193d5926668957d18cd578e6d688971cd150a6a14851aa9c708742d84be98d8a2fa2664d4e319910f3e6268c41182a30bc1e7921c991b444c87083c12011320e64185651919555e83a948f1b2953ee16994d8a9db437428f8fb4a9c730b42ab8c36840b0554102540b88d231f297fc1c90df149fe5ed8bbd17964ad45f14bdd979a2f745df92b517c9483e36494e5073e1ca28e9c7b110e942f608a81170d71086e10d94e298d731ac5bf409b885e585c04d4f9b80c200d26bbcb9f17424ad45d24cd384be478a664cc03185a4ad46094c4f989e32fc3988b6316a64ad45be4cbf96fe) (ReplayFast.packedGroup 6 0x392c9d484e0804f17642a6863d0f8217041168043038a0b2c72584ed053e1bac42e87f5059a0a5c1ec8027005a0fac2938549054e011caab83ce808f06ac9d48e4b09c213b414f86eb10ba1fd417d83eb008e0f1409284b52a1a0e7c1c78b1e849735ac71980391151011e72584ed053e1bac42e882f0fea0a34023812525fe30345fa8c09181e109c95d404783564ea4725869d0d2613b41b18c9b09c20fac1d28a710496011c53a47c187d608b42a6854900860a9c0e2863d03560fe412980510596392c3e083cf09c2146c276829f14d61bb23e0c63d008607141fc82530596392c14b82cd00a204e401b80170032149c2a4843b045a153415381ab09c2146c2e783a589da0bec34e8693074913b6198921e89c336b42709056874b0fac0d583a511520f146d684e1abc60a0484443c5a42a2194410885b233a21743fa83c51cea2f542c8820703a2061c1c1900a878b219c3e0885d105e0a3427684e10d720e0c0e88207078a0e3c1cf86fd16522c8c8d18b1c89c3138445b48a99ad640dc719905320aa416c03182e1087e22a40ed83a3077641321d2d1df07d606ac64d8363074a154c5389113110206321d2d21510ca2084398886f2cca59841d28591040e12440c390451cd529c690a855309da29c41be8ef294e33b549b144ed89da22de10d818686c735ac81b8e3320a6415482d8897087e598412f8bfc845b0dec2a68549066208b41e783630b82550c63543638a9a08b42a483cf00c20dec45b8043038a18f402f94eb18d508b6021852706f60cc472f88b70a9a152415381c50c7a460c1b18027078e1704aa1851b0b0229c4297969110ba56443fa84870d5e0f8492f82c9045a04940e384af070e32049ac422d8a9215342c08a7110ba1fd4a268e4b10ca208442d852f0d7a0cc40d5822d2a9e54440e18381229e0cc42a6854903860e041bb814302de56e437e83c114e63fac1418d68ab7336e420b9146aa9f316443783c10b21316664085570aba0fc462c544dad02459a116c58121de441472d90fd20fa3bbc6408081008a1104033822d013a1d0438e81272bc22d2a1b1d1830086149c1bd8331116e15342a481c50c7a5134a75851b06c6174435c84a7033a5446a88838686c70cc41b1835d070e071c0e1819d031201acaa754eb80860944129837b0662397ca7586b32d3553ae0ac86e3066215342a486b92ce653840be819d02455136030805ea307010c293837b066222dc2a68549054e071431e8061242a2194410944d2a9e1704aa1851b0b0214bcac8848707c24d8c4a995b929d61cc48bc91831d2621bc2c781e105c601a4220804511515646198954308220fa2aa1c6e32a85553e1988e5f2b22017aa26d21510ca2084198819d026605441c381d102460e6c10384a1233e53acb32405f8662397c16585db0536392c35986ad00be00d40ce813325dd017e198813900be05fc0b7961903a129ae42e87f52aad22dea26837b0a9a152402181c50c7a149cafc83f92a9e094c09c82cb059a392c17d88b718d5231e4638a6a916f0cc4aff839b0702074410388b6abf30dec198854d0a92007c1eb83dd0dc60d742c08387038e070cb499229236a0c74b3f554f808651348ef83f9002e094caa755f596b64a8c5ba554f838a18f402182cb1c96149c1bd83310a9a15242e793a5094e57fca88c39b2a1b0e3ca88544d8a9201841e7944d242953aeadc8590a89b216c8ce854d0a920f3c1f5837b00860cc42939363289a0f743719635181a3204aa78c0ea89b121c02183f904a6173c9d2c043038a18f4166831d05960a5c1bd83311cbe5a3c35c536390ba1fd42568c0b1812155c90d52ff895e12d424595f8a41f0fc45fb511f8cce222434f50af8ade5132856d1b50311428e31e9448a0830fd424c84caa07f198c3174fe38dbe4d8a72fc08b011a0e2a726c63d25fd39168578e45207d38de885911f0dfa44825e0c63d0bb6016c5e04ce1811e543264ec203070d2f0631e94eb1e952c6658c90b71cb60abc8254b1996320aa41598e4c963338dc1569040961b59b4558495392a62fea574c0c3019a0c7a560c19f17812ac624e90a294934c2429f488985ca0bac3174043ab5a010c2a6854f0a92181c4448cc9161a0e4457440438a9a034402181c30a9a152464e8e590c86081c52495452cb6467c1cd8387066229f61c78ab094931bbc43288211566599c6b8488996320f3a04dc0c708fd010eb2b854d01a215240e28ce1193a0a8472c86911492595c2a680d10c0e18f42a48c9d0b7e176c2a783eb1cb21a44021833119c2392c444864305463f8c30881c5035629f41c081d100b63d2c85683c70a36026c82b8e690566438253ec33114f9010e2a680d10a9233841509657038a010c524d6632cfa01640cd81d0808715242a6965701a2181c64e8e590c8618f46708fe30b7e07142ed854f23be0fac0308e4b0a9a0344151808d0a92010c1cd83812c820df40e88139006a46d41ee948f0d765514907870080870fac725854d0a9e15240d580432a8a29246648fab161a2ba486b8e5f05664132524c7310aa64854398885d0fea57d4b2d8a4917aa4e942ab8305158157d664d95f51c66415421f8d709fc715340688549193a396434896570a9a0344303854919c2392c150837b0662071431e869f11125a447f1967d99c20234b318017009e))) (q (ReplayFast.packedGroup 6 0x37a2950c1df2542051293fd083068e443292ec23b05da09d2916c0f7243f0b9c193521b87be104a009c00d002646ea423c64d24c60c4442352138ffe38042ed521188be114c2c74e378c7238da905c06500ce0d428fec5450ae214f2327c64f0ac21bfa8f1c2f504f523be2a388eea3a705640c751838aaa16428a7c489254e12ba283c6b30a0e1502898c6db0e1e15ec21a51218d6e1ac427f5113905621da86bd2b30dd11e6e219853a8eff191c35e85b7242a467c39895e710ba218c0f7882f10561cac2f280690efd08c6118879b051d1866a0d86188e531b243949210a15f482c256505b85420a5c0685053a44609e2453c08d01120b14453504d8bfa46a281fc97f08262abc019836104f1402e07c806b040603527f5c08d05da03527d5c10703ba065a7b9c119097d24de49b80a7003e015443e84369ecb07b49a34ef39a224f244294ed581f2103a74fc629209d39ae07980a7003e10d271bc5bf0c5d35de332862e915f151c45747d38fea1f4a6b5c5c51915355635886af03424faca084493820a124c26c4d37884a18b2672c48909ad333e2ab961c999356dc3424cbfa9ca474c8f14cbb866224ea64dc6651cb1325e645829d2ae51dfe32686bf1f7216dc30d95b11282115c2f3822b0efd322e31d93fa8eff03ac3bf479980821e62636c55318d9320e31b903e99031524b224c6b8a9e5842633c0db1d3d31662a290ae958315245604c4f8a8e51120b0c54b02c1268636b837913412fa6171925c97bb019ca5f472180ca1c825eac1e127811f3603287cc978f077c937478b8f161ce403c800504d12eae041949a960f013c9094af5a89203423f9c5450fe52a1e368870f05ee419246ec8dd0dd529d6b048baa94e7143c7514a71a6920b12535c6430d05268628c86f492a7016c1fc48cb8af216ba45bc71105e257241c4811f035122a628a88ca90cf0bac69b47f38ae216ba3e0c05700b6074233cc0c90cf11c1606986788d53057488a4601acda59ea290c35d0d7113b635786b102450086045808d019603349ba802089c3574401a8133033a1284b4544b381da02a21e7c18103b10f1635a86ad06e10e963b58734838b08740e88191030e143ca33415780820784248409d8c021ae202fc48b0965010eae8854f22a650a401a4017ab5e181c31e86f90a9a152402181c50c7a017c16682530592392c00b82a70356149c58381570a361604116910521523a4c04e8dd9236a4c7cb3f422d9976320c6674157838a18f4021805f059a153429385d1002e152458382c9052e392c14683c509da4bb457a8fab0d3e49fc04d931f0776435c6d1828320fd017ead6854d002e1524021805f0a4e2c1c8db822d0d3a055c28d8581150e33920abc05f0ba21a4c02182b50a4e15242a68017160e38048db825104a6091c116831b063a01840e283c509da3eac1d2802d01aa086c0cd815703a20e2c0c781250656313a1d2d5c507490f161bd94eb0662550a02fc54d0a9208b4021831b063a005c03081c50c7a0b2c2ed828d011a392c29386b50d5a17045838cc9078a017c68d938306e50f165838af5071e4cba116c5d90c7a08b437c424b82d6140a116c0430a4e152431e81c50596153472591df002e018415381ab0d3a1a4c2e793a9045a146c27095f9094e4e92116c2cb051a15242a68b0719920a7c21c8e4b07d60c6c18e82a7045a049402d83f92bf213b457a8fab049612d214fc38f16c5092e3f9919d0e0a2fa41c78d54845b15342a48b071992392c146822d06f62bd47d5824b24fe0a7c1c083bb03ea074214fd07f0502368a116c061066257fc1d78e0e802f005cad6409d8506225a013c5c31c99005e116854d0a92010c15381c50356149c0138439002e146c2c08e69225e447489c8045088202741e5845713421cf437687c310ba10bc21688070a3e3f040e1900903c6412462c8c8a802f010c116854d038a18f400b829f05923804276863d0086071416482530a4e01841e2802d2b890f1618d82470436497c0cd838b03a20e241958125073647f21d2d5d1006a067445e429f8a9a18f40218527002e0ad41168e4b09da0a7c3758865104221743fa85d12ca60a5c046825104a6091c0138549074a0f3caf992ed0d3e118404d931f0b2a163c1dd8207191a57c409281c70d520f04a769658874b005c31e854d0086149c15a85d12ca608b472584ed052e02341288253048e009c2a483a525da1a7c04d931f077652341b1849f07d2086c2c28c8d09d657c47b28125178e0e3c1cf86fd16522c8c58e842722610e962a68e4b09da0a7c375886510421524976869f08c2026c1dd85851c6e254c916967086c700d40ce95dc808f127c1f44017804e010c293822d0a9a15240e2863d05960b342ed94fb011a0a6c72586b30b6a1ad435685c10d3a1a4c02394e1002e00dc276829f0dd62194410885d0fea0c7404682a706c657cc1d28c97078a2f74b248cbf0b1e533c21e848b18ad0f162a991c70a0a055c96b43a590ba1fd4af990811cc2446c7b991212c96019c17080df08a6319c2ac91cc86c70a7c37583632a1a0e6c1c3819b24bd0d8e42f8c9b074a254cb3894530aae486c29088651042163c6bb965d087a0d8ca6743a59ee64d8c1b1cbf509162fe2023c6b50d660674099968a804f010c116854d038a18f40d580270a36176415382cb059a) (q (ReplayFast.packedGroup 6 0x46ee8dd94c98e920014a6456eb8bfa37ca012c5f7047637a41198de5099e00cc0158025082637cc2698dfb1bf24cf438682032dd63614b6b8100ade70b746fe82d11bd617dcb7556e583fe057ab63d6c71bd15ac616a8deb26ab03fc96a500ba4ba37a234cc44d079610ba1e4c2f301f25b146f181df2dca48a48da900b1be200746fd83c904ee134c2ee869902953ca69cb91c69b4317747948df705da37a404282e71bd60bd46fe8065059e03246d08749102a1dd49aa865f0cfe12029aac0d30df61bf46fd85870b1616846f183c104253ca61768de9010a0b9c6f582f51bfa019416780d301d6114c34087530e961ef43b5865b0cbe185c37d86fd1bea37ec2c4851d0a6e3784698819884db37f4340845301d6177416784cf2d62377c03281eb001e379c1768de91b42205432d865f0c2e1bf46fa8dfb1e52475a007c1eb00ca0d1c9aa927325021e24007826ca6ab00240059354ad63102cb5856ef810a08ac14894871bca0a0c9348cf89e53102c1468c831bfa133c2ee8085059e032427b856f0a6e377c6f0806503ca4cd46f5847f086e37dc308868101d63ca299ac2cf05ce0ba46f38def04560d1c6ffc26d24964cd2641cdfd0192114c22e845f08b237dc6f98dfb1bea102c6ff85c5190617842b78484add7035c07b8cf901fe37dc07d8de32dd6379c06496f31be65bbc13b56f381ee33e407f96f1883237dab77c033238d5bb6226844f08a237d46f98dfb09ea486ab75c08503be0b6414094d910d252441a0845108a637bc6fd8e711bf95aa616896a8ad9b133c26996ccad1f080c38686292d1e1622b74c00f04d15b9e2fe91c6adcb006406191b4adc701ac07b80d4adc319fc19056df883237dc2ce8df8adbb106c6f856db83c20b543a456d9810a0b6c93952db85a60b646f592db1bd15b5e386859d0b0d5b561408ded06be379aa3ac3dd28e95b4e6f6835f1bbd4d6616782d105a60b5c6f48de726b237f2b68c2a91bd15b3eb6583d2ad9b057c6ef56cb883251aeb628cf88f470d7c6f6479f8c2e0b44042946b05521e7c93d87bd0f461d2c70b83a3062d5b2668f8de4ad8f4974b5ac3591bd9534692c8de08e170214a6845359bd204661c08de080db01740ed81e303c2077c0ee8dfb1bde377c6f0859d09ce01b404581190b0e160ca33870b0a6a0d9c11c96b490e309ac438925700025322b62c17f1bd95b0e13f82831bca33e4b60d6bf263e37dab5fc4192d7b33e4b5dcdf9030a37b23c6c78d1bbd5ae61428de4ad6f37b40b98df8ad6b0f7401a56b382d6378ab58d1c52d5f13ac6fc56ad82de37b2b55c5e30792117420456a985520a3a2f6c5f30bd93ace05081d89b833acc6e0841922c13ace20a84171ba5384e7098eb2ad4f13a426f86b889eb13bc27a92229e0b180c8f14ebd891e3af2680cd011e093c56b538f15088237dab53c443087a37d2726c23f1c995a9600f91c6ad47041439056a188be1d22abfc3472afd5a7e0298140ad3b016c0a04e1785ba385ab4dc38b03f60e12b4ac2190b6129262c28a4901a90db61bc836ca64f043499356938a3214442c056918a5646aaa9bc4950fd54dbe06680c30112023419382c89f1711bc2ca4f27811202349b74ebd884e54dc2914a498196023c0458a489d5b3c9c7564e259c4a3e2c0d98ebc9d5f032c78b85130a12160a713c1b31c4d387670e8eaead1f161c2a28540aac3023404583b12ac14dce046808b26e53b06066808f011a3b02b46c1af04211f2642b87c91fb5579e32395e6ad175a0414d95ccad0300d40d395dcacff00c414e833926be0e2c0d38434acfb0234047935e9dff19041fb8efeacf70a7443e9673859659c607880a6accb0e0c35c56638af64ccab30ce4b0ffe18bab2ed4a5182d595e2218ef2aca704140f68146ac9714dc8e056499c960e120a4c1050291591659a8393136558760798480ac33089c1698268ac23078c3ad560983d649baafccb69071e3062a61c0f30b6547563708376a347475421391a30d4a530a8eac42723a957ce2e2862eabaf1b34aeb4cfb8b6e191467d55f181420b32af1c4e32641571685e8034ab6f1ae430292232b6d56e614d838aab6f0bcc1b28274ab230bcc1ac939eaae71904166555788d61a2a300c6010069553e33693f2aa531b6c2bf8712993b07f464e5511893a42e2a86c41d0fa64a8aa76c0e301ce03ac6b354eb81ca03847fd54e180c6038c16880c0a57f4bfc14292bea983125437181590a0152fe9f9936d23f5526e2ab94c0a91b1b042aa91e8a48704140ef9242a8a715142a681a88967012c259544d80aa4c92a22c05b098947d68f0848923e950a6323861a9f2354a41c54e198c760a741c483850d6a047c25f8632990717146414e139c263e4470c541b8226045c29e53fb8a9e132a9f5c64d0d8a47b2709c1b91c3134ce0dc81ad1c250dae119836b1a654f060f080e90ea538ae2d580fd0b59386e70d81b3035a38aa70dce1b03723e4a757ceaf1be538a67148de69d7f471400f91b49d6f3ad40d78ec29d5f3b140d78eb69c533abc0d78ebe9c3338a40d68e189f2306cc7c853a5809e569a97fc03d25fd1e2e141878aa6eb00e404a5363821a051a9acc23b25c54d1e28e81a8a57f4afc189532f8be21ae297fc28500f14aee07f8480a567031c240411d823a057a953c5150b651e566f58de50f2a) (ReplayFast.packedGroup 6 0xf222ffc4f9059e00bc971409d8bfe027227cc0b3059e040c018801b004600a4017800d1bce0b8416f82d305b237f46f78deb1bd20354b718cf92ba20e046f084f9054a22f492f8de528da19dc6fd85ed094a10ec6fa92c1074a3f6a27ccde705b237a416f8def070200c40148023003657441708dfd005e003431387731bf64964250936509f2048a92cc70d2d1e12942c447739bce0b646f482e11bfa18a46fa861105be37bc1c08de105a637ac01480231a8e378c92c8df7017e02ec08180310b1a147c7ed87730fc2205c2188567079a133c8e28df2a4b3003496d523ba47608f411f96a71bf148ee0198412a3e30cccaba95869bff0b8426985e31bfd1ede229845d08b237dc6f98df5011e21421d4c6fb1bc6077c1a080d7018637ac17a800d00e604046f683591bde5ac41e083a90f6e17dc39b8ecb9b365be2711c1eb0e6e019406796d91bd21ccc004874905be379c2fb8e4a97d310646f947ff883637c41ee84191be637e43ff85fd2d4e104a5d5c1eb00ca033c0008003007a05146f292611c0210646f986031bfa24be22982e324e522ee6f781eb1bbe0784b5948a1870237a23d1c27f263e3792012d24112290036b5e80251bee033c3d18df3001a379c20d8df91be246a49eb8d5d0bba17d426784eb1bf637f46ef82bf05c2003c5d58def03f63782434c453052b113414a47cd899e4712067c0e501d2033a3d1c0250e9b5afc6fb43198d3a4aca15fc45b0e9a37ca012d6bd001a379c03381db004a37bc0fa81ff03f6080c6f18ddf1bc234c46fd80e101060afc6f9874d0632473c42484cf271e4f5c6f58df105a60a0c3d0c03f24690c660128def040637ec0fd81f51bc6038415f8df30e9a3784041800d1bce019c0ed87392582379418c80c08e9b117c22b82959bfa0a546fa4319801a379c06982d905a61f3215fc0251bde07ec6f0808303ea378c07082031bf607fc6ef8d31001a379c0ed80d308b6134c16094cd2d0e473c6f582d90e7237a496087a31bc90096069802528d10a561ef9386804b00946ef81f31bc603840fc8de1010608046fd800d1bce076c063828307820a54109858b090a00346f382df00ce076c33f8691063237f4b5087a0852b00946ef81f31bc603840fc8de1010608046fd800d1bce0b7c03381db0eee1dd493d87490e9a116c6fe82951be500960068de7068e0b7c06380d310d200946f180e129ee53646f58de51d961a7415f8df890d300346f380d30eca4904434828328d121a60068de7068e076c0699491117648ec0718de50f9b37a46f587a3856a3b2a3a6c0b5017e00346f381db08be37ec10082030f1a37ba14ac0bf001a379c22b8df507be10dc45086111bd208ac14a415b81ce038c067d46b1bc501f607192fe804b07cc0f894d11bbd0036012800d19f21e8c03e400d819e00940f98de301c2018c1008dfb03fe37bc00681db018e034c03c87330e761cdc944872302b609d492e8225046637a46f2892f2db23a3c6f5845f08a20a9c1918dfd0d2a37da0adc7a30049033e01280d3019e032c01e803f1bca37c4119827704ea1b841b4815b28e90096b5d802487935ad46f741478bfa09da012cddf19f2051c0128df8828f378c0fa8def03ee37ec0f88de101a6051c13b82752dd617741a08dfd24b2117c17187650e9a20540718be8828f378c0fa81f1047a08ec1c6402599f2003407083c91bfa5bac119823b1bca37a401e80790e661cec3ae8723004a37bc49792f6804b076c0fd80251a62051a1e4ccf923e20f2401e96fb1bc90f26006886901c2076c1e480790012388a1e4c063001a076c0708869258a48d46f082e303f637ba03ec0d304ea031c03e400d8792377cb56800c87931f341e4800c8f9b034c13a801d018e46d400643c9a6d217dc2fe8dfd1be6117406393a71be20d04b628de301a610546fb83c91bde1f340739469a58637aa9b4c0c701a651a281fc45d1bf900360ed80d319f200346cd82771c9609ec6f293691bd20d0414296d51bfa021416e8deb1bbe37b41ac92c3207e37dc6f196ed01ca07c46988720801b33e403181db018e034c2ee85f70bfa17ec6fe8df308ba00346ef81ff03f208040f98def1bc237ec6f182e30dfa020c07084170e961d446f8927b102a197c33f96c704ea49741128de91d1e0a9c18483231bd55b1e06780cb04e25b541b4815b28ea3792006c5f71bfa17f46f9845d19f25bfc0068dfb040607dcb6356ff99f2031c0698275046637941428deb1bda0c9c305837aad8f40fc6f1400d9be6134c6fe85dd03b60d040a587670fa2102403b800d00221c8417182dd2d8e37bab75c0d325c54da66f2828525ef4bdc6f551f188ba117c22c8df31bf6578c6fa4be997d237aa434c34124ba37a416e808501a609d41198de5003a09ec06391b519f221a422e96eaa07f33e4069903f068209d413d801d006608fc11e85fd0bf61ae46f984171be237e425c83f8a07f33e40708def01a65bec6f282851bd637b497b8dfd05c61f346f985fd04ee392c81f8de9099e13d40428dfb08be47c297bc0c701a61a4c2fb92f70cee392c9b447cd83b60b8c22e87cd09a637ec0fe8de11a62020c39047cd8f9a47c404296fd801a37a420485dd1c955bee67c80d328f237cc20b85d91be15be697f8de4adef49740428de88e9b043404181db01a61d32b7ac34104e9)))) (q (q (ReplayFast.packedGroup 6 0x4b546f996b71bbe37e426781991bf603146f0802300520d2c0ef8de32d8a33e40cf93cf2de1067e2cf80c92382067c82f434b823e379c96a8df30c5637bc1a582e905de0bdc6f58de91bfa021411585e32d86521a1a5c4cf06960a442f08dfc86975adc6ef811f1bce0d2c6f683410c5637bc96a8df31bf206646fd80c51bc201941e4800d0ea61d2c3de927b080e198412c84ed1bd639c46fe8381077637a437d828f0cbe0a9cb7044ed850613b2330c11f1bce03146f083c90e1622821a5d6b71bbe133c1e48103069518aeb5b8ddf099e047c6f383c902060d1c1a5c34b1bfa0a44390434b86965adc6ef83c902061c842f0d2d51be6047c6f385e30c8606646fd80c51bc200c40118029001a021404388f71bd237d429b843b01aa509c31594bc8697047c6f381991bf603146f092d51be600c4006834b010a021c6f48df505e214dc21d8dfd0b1218ac2f194bd11ed0d2eb5b86611bbd047e2f096b71bbe0d2c1738deb02b60bcc6f781eb018a3784090811f1b421b7c99745e1833237ec1a582ed1bd20bd46fe808507920b9c6f5815b2d6e377c03282f31bde07ac3a987e10eda1d243ba8103005e00342f08de307821e740f584cf0e9e160a3b6c0c51bc24b546f9851d0a6e21846fa45e186960bb46f4808507920b9c6f5815b2d6e377c03282f31bde07ac3a987e105ea37f40cc8dfb018a378496a8df30bc2133c6fc859f2c9647046fa851d10c117861a582e71bd6056cb5b8ddf05e637bc0f582ed1bd202141e48103005e1e721a5c0c51bc20484018801b004600a4017827504ee17c4b424199805e06646f3834b05e65bd40cc8de706960bccb5b8ddf03da4b546f984d3018a37841e481030c4e4a0404288a0869737bc96a8df302065adc6ef834b1eca1d9c3e892610332379c0f684d300ca0f242f092812db25bf22f0c15b1bd60b9c313434b8332379c45e8deb02b60d04b5b8ddf03da4b542a980c51bc20484017827904ea53d46d04199a5aa37cc2f08dfd0bc65adc6ef84d3018a37841e48199010a02bc6f4800f070237ba0ccc34b1bd64b546f985e11bfa178c0cc92d51be65adc6ef810305ca0ba46f48def068e3a3c7b241998c4e06622f0c34b1bd65adc6ef81ed25aa37cc26983c902060bac3138a9b052303146f0803105210d2eb5b8ddf03da4b546f984d30792040c0ad834b19f25b146f18a9b010a17846f447598bc65b0c00945e1818a378496a8df32d6e377c08183811bde0d1c3c28f648697056cb5b8ddf03da4b546f984d3018a37841e480310506004c2f18dfd03320a4604280871bd237d431481a708750666b5b8ddf079207b496a8df309a6040c54d40138f9e004c20440c5a5aa37ccb5b8ddf0792020c3ac8deb02b603146fd845b2d0d03161a58def0052008c0628dfd03264b546f9803100361c340cc8455089e37d46fb86911d3e17820ccc0c51bfa0d2c6f7870d00521d646f58291004600340ad80d52d6e377c0f28083032601941e481030062006c3a5876b2ba20664091851d0942509a276c18519f10d2e3ac8deb0696379cb5b8ddf068e13b23acc0c51bfa0d2c6f396b71bbe079404192d51be60f24081802300520034175862701aa03fc6fb844f2d0e1c846fd8341068e17fe7388dee8bc357441c544ed8522056c1a58de71fb64b546f996b71bbe008c014800d089e03546fb80f907a633e4a7b8de28523056c0628dfd0696379cb5b819309da377c0f292d51be60f240818031001a0bdc1788def1bd20d1c3b68fdb0332116c22a844f0a3a37ec6fa8df7087619c42c4858509424a1a062c34b1bce5adc6ef81e501064b546f983c90bc6117406285e11bd6056c148877119f20d1c96d8dee8bc3031496a8df30696379c2f196b71bbe0794081800d05ca0ba46f48def04564cd41a38dff099e21643b88dfb1bf21e1c067876b1bee1d640cc40c5804600a400685ff25aa37cc22e834b1bce5adc6ef81e5010601941e48751248217846f596c305220314a648cf88bc35adc6ef834b1bce1dc41a38def25aa37cc22e81e50792020c0328751102a17842f1800d07761bec32f867f117e33e49ef96f08ee34b549718df28bc34b546f9845d2d6e377c0f280830792040c1a086270e410d2e01785e10ee2056c1a58dea8ee3064c2f09323005e1dc47ed53698b3a160a991d2d51be65adc6ef8023005200bc006845d08b6113c6fe8dfb1bee0bd49e692e904fa035419a80f9024633e425284a10752509a97bd6b504e917862f080cf02b637dc6f582e7258517862ee85f10bee178496a8df31bfa4b8e22e8fdbad6e377c04181e50cc3040c1e487208bc34b546f98dfd08ba5adc6ef81e5010601941e48103006200341a088bd1bd6056c92e874b0ea21d4c6f4876b102a1f440cc851d0bc210ec6fa83cd0c2e3f6c20486611bf6133c9cd52d5a5aa17e42f780310036008c014802f26ca471296dc2e905de37ac6f4815b05061c2a960d6b71bbe008c014800d25814b5601891c6a5834db407f8def25aa0d1c6f352599bf6138c6fc524b883641346f84e8fa496245245ec2e7005e5bd23ced2810ee30d0413c476d8ee21eec3ce876d0f1208ac1a38e8f04ce0c14991429182b6178c14896c11bc91dceb788cf88c4f008c014800d0bff035c06a44f98062006c01195dc879313e4167802f04ea13e42ff8dfd05c6) (q (ReplayFast.packedGroup 6 0x3422f84571bfa37d417b9264800f189c011800d1bf213b4003834100da377c0af84e702da0f246fd406d89da37e40ef814d1bc5001e0a38de72d7e37dc3a696bb19f2033c14182d304d6495c399878f0f7a1f44276815b002637f420b8df11bf2536403c8de5000e01b42048de3099e05b46ef81ed1bf646f46c2867f0df6197a276c1471bce5afc6fb874d019e0b4cb5d8cf90506056c011800d09da1984267815f068221c23a6c5e30b3d1986330862788b6189c6fd4661ad7e37dc06781471bce0b4c0ad87590b3d189eb5f8df72d7633e4b6f847e89db5afc6fb84ed0b3f004c6fe44ed89da1774b5d8cf9019e051c6f38ddf2d7e37dc169828302b6003422e875900c21c2c26784d31bf237a46fd859d090a161c7078f7e89db033c0a38de705a65aec67c828302b6018c3138dfd0bc6117447b91ba864714b40d44147ad7633e40a38df717d2051c6fb82edad76492c67c4147828e0bb46f482f51bfa033c2768df30bfa4b348e3943f07c637d431a8617064625dcaa1897f1bd90c8e6f482fb2d7633e46f282c5050a0c8a276c14705da0bd4276859f1bea38dcae1459f828e0bb46f482f51bfa185c276845d05e637bc067815b05f65aec67c80630b3e17646f287950f3e0f0433f874f1bc5167eb5d8cf9050a17646f244edad7633e420b8df086470aa4514414780de033c0ad96bb19f2018c00681471bee49946fa808709da37cc1918455079a0a140098de51bda37f46cd92a91a3e0d7c1aa836105ae17742f88def1bbe1ae40f592730f96102442b8417099e37ec6fc8df12dbe1bcc6a444ed80de003406a802d2dcd0c8e0a38df700de003421283231bf63fac06a8de9002637f430b84ed2d7633e4b6f848489db004c34b863111910c8e0a38df7019e004c6fc8dfd0cc20b5c1e68455010e056cb5d8cf900c6008c00692730f960c8c42b859f08110c8e16b815b2d7633e403193dd0e6617747654147828e13b2067cdeb0e9a033c6f382e7028f17f40a340cfad7633e406782811bca1d943b68df6819f37ac3a68071001a4b5c6f687651bee37ac3a68071064600346f494d30f12033c06a8de9011e230c3b98df4819f37a404280cf2d7633e403182eb05d237f46f788bb125d1dce2f785f50c6a37f430b88c88ee337dcb5d8cf90edb1764b6e47659e7637aa3a6d37d0e991d3e24285a91bf11d363a68df28c4f5aec67c80132de10c8e19186268cc3078c0f68de302da377a191c7611bfa0c8c6f385e31be61774b5d8cf90c57106c8d48df08c4f3cec6fb46038f061cea191c5dd05ce380472586031bee1a7419186410595180e2ee84ed05ce051a2f0d22304ed167eb6996cc89eb5a948da44edad7e37ca1e4c1e31bc5051e91d8146875333c407f8df7057f37b41b083550ffd0a46a1f8df4844f377c0f5878c833316fc2ed4013802603e467c81991bd61a446f68291057e379c14182d302b60ea42ee85f51be6105c6f885d91bca089c13492570e664bfa1d4c6911bda183c3798df8857f03242fb827b0cf60d7c1d48dde8027003427681991bd60b4c1e48ded0522378c0ad86911bf21bcc242860f0b3a17742fa8dfb1be60afc0f1801309a605cc6ef43c9801a0f246f382830f4633e2276cde707930bd42fb91a4852337e407e86912619067e1eb938683331a4495d414d830637b208fc2e725ed03160f18d5e804b0184058800d004a02d617592e8816300b40478df508aa4e1c6f940259bc633e46f58025001a03540628de7016202d41d4811f27c617dc33d411f8682378c67c8025017a00342c38585023e133c28e8d311bc204240a540b59bde0f0467c8025016a02fc68f8de50bee4afc8cb96d0823f00340a685868163378c67c80c51bce0034012870d023e161c058814d910e37d422a8df30c0613d413b40b1801a34c40588de0823f050c98140c5907e53dc1a085fe81631c3405e85871236133c28e81091091009617a82f71bce53dc6f7402380624b546f980c51bc2008c22d845509da37ea011c0c51bc25adc6ef83c90206008c014800d033237ec0cf8025016237f414880d5023e37dc1e992fd1bc6096c6f5411f823e05346f144ed9bea0d2e29b8434829b00940588dfd0522189c0cf96b71bbe0f240819682816306646fd8025018a378496a8df3004600a400680b11bd64bf46fb84192dc633e208fd2d52d9637ca058d2d51be6047c6f385e3033237ec0128627033e5adc6ef83c9004600a4b61801303be378cb6293cf0ee500960cf811f1bce4b546f996b71bbe0f241a5802509da37f42f1800f1bde0ba41778deb1bd25b0ca69878f0fa235d4b558df5235637c2012c19f023e379c0cc8dfb25aa37ccb5b8ddf020602c4067815b1bee37ac96082eb05ca05346fe8de90eca178c01244ed833e047c6f396b71bbe0f2408182f705e237bc6f481eb068e4b821a5c19f023e379c0cc8dfb018a3784b5b8ddf0792040c29b8df5010e0d2c2768dfd05ee37bc0f592d289db0d2c0628de1033237ec29b8df50a3a067c08f8de725aa37ccb5b8ddf0792178c0078d8d1bde185c1778de88697067c0cc8dfb2d6e377c08180b1019e056c6fb8deb25820bac172814d1bfa37a43af87db0ed9067e08f8de7033237ec96a8df3001a133c6fc819f019e056c3138df71bd6167496082eb05ca160c6fe8de90bc62454a55876c833f) (ReplayFast.packedGroup 6 0x9617b8d3e801b147c973400785d61a54192400581d24e12001c00d068200946f396b71bbe000c003800524623794b79900a800b5aec002800300e2001a006d6bb000a000c003800d00e337ac08082d70b3d00360128de700065adc6ef800700e237bc0068de92de63794119811e801b01c46f780251bce0034b5b8ddf2d7633e400380d704760e046f092c5006e00f46f282b504a901c600380ff1bee00946f3800d2d6e377cb5d8cf9000602fc05d80d705c62eac6fe80790e66388c82e40259bda5adc6ef96bb19f2001400380d7004a379401e800305be37bc16c8de9001a01b41a092c5023101b61bd86f30311009600182d31bd60b646f482e1004a37f2006c0032d7633e40068de705a60b8416c82811bd637f46f48de5004b1a4c011c2b506410036001800701865aec67c800d00e237bc16a96b11bd637dc15f814c800b000c00380fb26b237aa001d6b7000e035cb5d8cf9000a02f4011800307a6114422982291bf637f46f382270bfd008e11e8deb2d7633e414180231bcd000e00296bb047a001c08080251bea378c0368df32d6e377c67c80b11bce000c399875d24ae4c84a1f84cf0bba5ba44244025ad6e377cb5d845908ae0092001cde30162379cb5b8ddf2d7633e411e80071bd600140368df301ae01e40a380031be246a49eb85dd099e1e2c8e78848816302f400380c92d925aec67c823d1bd6001c06b92ff0e664a2413380b11bd1099e05e800500da37cc2fe9196804708f46f580052d7633e401196b8847b00140368df3000e032400680ff0f6e0a546fb40bd800a01b46f98341017a379c43496b71bbe001cb5d8cf91bee0f4c07f8de3107e37aa05ec34100da37cc05e96b71bbe001c06b96bb19f2008c6f282291bee03fc6f592ff0e661d740a584cf259908a603682ed1be501b6b5b8ddf000e5aec227845d08b637dc1e980259bfa00946fd40238466001c064827728f217dc81f8df2800b01b40028de7004601c6b5a800701925aec67c827b246637941428deb01fe17f45f48df68047008c03840b184525aa2038c06d000a379c03896b71bbe001c06b96bb19f2018c91a8003007a1c846f2834104cd00160368071000a008e00396b71bbe077c6f183d303da37ecb5d8cf9083637c4b658df31aba37e2002c0b11bd6008cb5b8ddf000e035cb5d8cf900c649cc91a94cd0f1200142678269080e17742088df28163008c03680712d6e377c00380fb1bc6077c07f8df701ae5aec67c8063246a000c01f8a9b016237c2011c0072d7633e414182811bd6008c6f240b1899e10649eb8df280e30214041853480db5adc6ef800701ae5aec67c8def016237ac0388de7068e53640368de480e302c46f58071029b5aec67c8007075203fc6fb9295047a17ec3ff40b180e25aec67c80b1050a0a0c0a68de50466379a058c00701ae5aec67c96b71bbe37bc0f580b12922379a058c0712d7633e4058803d1bca099e119800702b7032413a40b1ad6e377c6f781eb2d7633e4031800701ae02c491a4147ad7633e401f8146816301c46f796b71bbe001c06480850002002c6f480b11bca08d40a681470e66495c0ad8d1f1bcd056e1a38266829b001c06496bb19f20a0c13a8de6828f001c06b96bb00f233e2058c0712d6e377c6f796bb19f20a140588de7068e22c2058d6f700e337bc0388de70162020c6f080871bea02146f48e4b1bda17c437083550d7214e485c40b186825aec67c814701625b720a3c00701ae5aec67c80631bee0f4c07f8de317aa37aa058d6bb000e118405881012d9e41346f940cf846651d2058d6bb057e33e2038c3412d6e377c6f781eb000e035cb5d8cf9292253641418de51bd601b6003802381fe1dc2009c58d0ad5001e01180131bee001c6f996bb19f2106c9eb8df08047008c0038df300da377c0f6925880db001cb578df28047004c6fb96bb19f25b740038df307ae008c6f4808d002637dc0038df300e2033c00691c71c1e03548e28def05e209b2011c0131bee01b40038df3019e051c6f382d32d7633e4141815b0e16177431540138026001c6f980230bba10440a6848108fe1a5c0588dfb03c646bc6f140b189ee1684a064023804637d46fe80071be60034038814d0162383c6f48617028e379c11580cf05a65aec67c828306ea534a0a6c0231bea021c0a680cf028e379c169815b004637d404396bb19f2018c03680071be60a0c2ee91a90f4237c20a6c06d019e051c6f382d32d7633e4141815b00c646ea058cdef001a07ac0f781e11bbe37ec6f1936109ee46f42d08f7f0b0d008e0038df3287e17740a3800d000e37cc0389265019e0bec6fe80b105f237bc1ef808f00da379c169815b00464c8420684cf001e377c27984f704821c5c01a8037016237bc0038df3264201b4067815b028e379c16984cf001e377c27b8dfb0dfa07bcb5d8cf90506018c46a92348163001c6f983df00da01c406781471bce056c0068e0f1bd24714a1f85dd2dde37e427595e31bbe07b46fd406d800e37cc03680b11bfa116414840b1801a001c6f9807100da37f422c8df524ca033c0a38de705a6056cb5d8cf905065adc1138def1c1e320c990406d80da37ec06781471bce0b4c0ad96bb19f20a0cb5b82271bde001c6f9807101624cf2036c0cf028e379c169815b2d7633e414196b7044e37bc0038df300e2))) (q (ReplayFast.packedGroup 6 0x2e5459e88191091099642b826511261dc446a89148ee31e0c5c588fd1726215c5c18471172e2184362864d23da1a0c3b8855d16d9235647e8b9310ae23545c148fd967a224c42b8265170623f4480863f29422d3c9cc8b7908d22d7c95a848b07e2154c2ab855524424a8c5cb8b6d0a3e1fe43fa90650fd2206c1da844b2cce497c04883c305920e042888fba8f071e0c3058b928f07224c42b82650f0624561138b5e8f07215c5c1878311ab2d3c23783f111aa2de495a92a30aa61fe49f9872b14d5235642b889304ca1ffe2a4943c8f07224c42b8b83172e1ffc5af8471122a2de42a481a1169e141c1f893a116da346424e85530f0655a446a491590ae2e0c2ab92b5169d1ffe42b8b8308e22e5c48a885717062cf43ff858e922b224c42b8b830aa6155c6948b788fff1ffc40f4771972e2cf4420919d1a961dc4a5648ff8aba529a47dc63f273123d63d8834c90c32cf41bc886091ab1b2459448c9a52634aa461c6c90aae529a45ec607171521864308b9710ae2e0c2a9855d0aae2db45bc8d191125218651f8b29172e215c5c1847110c122ee95281b1230522865af8b6d09121b0442b8b830dda217442d88650fea1ff441093768927122436086ed251e217442d88650fea1ff4410945b23c21364249858f0092077c09780e90eae4c6a443c47122651e0e5cb88870f0622843068b9491630cc41c28e4b2bfd22865c588571706487443288212afa2d3a3c1c67f10ae2e0c47d88ff0bba182c5ca921510ca2084437873105c6558c3c1859124f24f02443c85717062e4c44387b51729221e5c9885717062e5c3048b8b27de193443b872b281d21c6138824490af215c44948698a9a50f2430ce75062250e443b485f843a1534b15411d9342057a088c11d0222131a42cd4af070d215e2a686f90c824742343c70123d61a1a3ffc72b0ffe1a2a424d605147d20662358b4e900b4e0401292bc9007143c28147ff862228fa3e3c5150b59135e363848909ae200ca6f426784ce45ca132cab7073203444dd414b8102018c06c93388023036401c80790e661d743e3808100c607b422d82c109a648d4008814b04ca10223f5c5b70ca2179a3f3c1e303c221ba3e7c6330c5a0bc433d47bd9e861a0a3cbc0850f2d1ede2d4926a8f474f6446647a18b7a1faa3cfc8f52cc6067c627479da4ba1e5613d82f307091e3e15182448f1b0dc41b982f30bc11e2e179827c833318e40cc4789908a1e1e41195d68ee30e6c3b8478583be0842347c68f0df11e0e23285612ac51dce2fb91e28ee30cc4a10476d9b7e10fc6de47659c0a3daa3acc091055a39123a7d39723891d3636c8712860f115c183472583aa014c0e9470b80b201540eb469780c60a0c16992348d2b0a74b3f85272a09198e9768f890709198608981a88c57014c9424627a0523f440d78e848693014c05341b7836e0d24313850b198d189e1a486270a120e5c5b94349836e0d2428b8c7e86930d240db85470a9618ac28b84692b8e3372315c51719d90d260db851719ed06de0db854719b231e42a58ce70a16330c234948c836f189c0db8349084e18aa0dbc627036e0d261cb8b54836f0d240db862b8a8e0e5c5bf43498a960e5c5c441b788d218ac22381b70d461ba443281bd069106de0de81b70b2a20648d0462b8fce1f8c3f4885f100a207c374859503621a8c8d04627942a152c4f68547140e109c5068469282e142c4ff45ff8cca4eb22fdc47108d2318a2cfc22d19d915ae6ca90df0836436229cc63b053a0b2a29ac46f0d0513cea2986f889db199438843d382aa0cc44ec43c98cc635aa1d4c66701a90dd602c804f03190be62358eb085db1a8c25742bf8aea545a14ac08f1a690a4635786b706e109b6b34862e84d7101c2f54269aa1216dcab642679b82106c6e540cf8c7e1202037c06f019d08eeaf680168453142ca1141478c8a1a0a08fc6410bb502f635786b10dbe02f4114811f04760a9c36c81192a99047e11486af0d621b6436f8119017a047c57f86b10475047e11486b1017a485411e80bd0d5e1ac436f811f0db2046490a885b233a051c2a78ccb04ce528c66642678d5e1ac472f80610d761ab4a25839b070a0a6c77f836307ea561211ec48f2c4108ee2b2848f2c3d08a636f8b690dbe047caad82278a9e50f20a6c6471ead047e05e811f029a089c36f86d90d621abc08c8228844f1b7c36c851d0b02485442d87fd0bf61b7c36986bb0a36089a114d54d017a485442d87fd0d621abc2f685fb029a047c36f86e10db21b4c35d81191ad61604303851b044e332c66692990c8e0e6c1149467070d089e247856510de13641a390a8829b1b7c08f86e10d62089c0a6839b070e0e14a33925d04531b7c36986b10d5e17b428d90ab068e3e1a113c6df017a181c65c8647196e149c57c414da33e02f20a3cd6b053a190c1c2839b233d047e08f864127321b8436f80bd242a21743fa8bcf178657bc5dc411f8dc22b0c1ca8b24817b1abc35886d90dbe02f408cd411017f32742c340bd817e1abcac286d9017a21743fa86df023232f205fc6d919a21b7c65e848f0d7602f442d86e117ca2e241968725017e21143f3811f19d60fac637846b0d06111432184250c263964673411f8db21b4c00b411998de57bc64f40bf90be02f636c86e123322f92058c2030b0d01c631d829d0c65) (q (ReplayFast.packedGroup 6 0x4122727d1b71c9e3d6c0b790e49c9f0b547278171030a3d9a727cf8706d64542721c2a7009e08cc0ad8341236e33ac9a48e431e563cc40b781712275390e72782dd05ae3fb472190b7279605ec76f4e4f9cba0b4486a8e4f1fe605ec9e58ee49cbb441c72e8fff02f64f2c7784f31a36e3cac7a682d11eb53cae8db82e305ba0b5c7a2836b21613b2e76590f905ba42ca765c2d105ae4332758c1df03d6404270fc081010e387a747c08324d90f9604786b907ca36f2299c53321713a168ad84431d05396e50c8a050aca27f2723cb17060a312a006d0f521de441487e90ff1f7610f40064e2d8dc61404a6586b70c01388e3238c7e962b0c141888b14972b1b045ca4e17810a02040438e489c0b0c44186898a8c03550c3004dff9cb63ff49e58eee9bfb40d4b244dfb96da13226fcc48f181137de01884be9beb3e042c68f309be71ae46f8c4a5094600d26f7d13b0d0243823b2ce050eca38242218f7c9bd74f2c7754de78e2216223d3c3c10f4d1f267a790db1f6a43743e490e299f707d41114cd3889e114c226917095432a84515830d14bd3336153894e932f265c18889d6996f101c8a34b5f822e233249bccb709fd223e2d981f70b5519be2df866f0f9d222e38985ad16be16aa3d9c8cd2d3a176a347c3790dae3e12176c7f505d90f2635f8cfa869b16fc1e49513053a29ac1a643c9aa2626b414e94550f6626ac1cf86c9126e322c321870110ea1ec4347969b0656222c1e489b919a62632445d513126e322c6f39297199a19ea347c9ad2a2624dc6458de728aa1ecc4d586c9073e190c38088750f6201c414e888f11160eec06a838507120cac19c8337035210ccb408531131a027c6f08cd30d1e52e466692969bcf199c1a649378f66544c14e863b0d6a0e14b4d8deb07764a5c17b831b0c62378449b869e8f67544c14e8331070a0e6ca2a85bf1916379c32187b29bd719fc1a6c5bf2a260d340384ccd935a544c6b5866d28aa190c6f583311356539443b872b135a33343424debaa2635ac33694550c86171414e83851bd60e6c3d9d19f29150d36a8989ad053a4a5c2df87d30c862634188868510820d348ce866d28aa53944d583312a0e1b84a0f946f1f22466a1a6c9ad252e544c6f6898d06221f4c32185bf011e222c4dc87b308660d34a4586bf199137b643e853903321efe07893d28f671f4c2df829d04a60944ae895cd006a507c9a181212c6d0d36a898deb0d620cac35b8393071e379c4d58c8b0c8601c414e863b0f7e0e241cd8e7105ee37b4aa78a6b13724a5c366898d04be0c441a686850e561eca6f6c393071e26d44d5842528aa2204a728873100e37b44db938b232a43244d9850909fd37b61c9838f136a109437c854b23ae4324282848b29fe26ca3dfc393071e26d419c86b10d6e10940c9837f097e52bc832945529ca1efc43989b3100e13fca0a850d136d37ae6f38c8b00e20a7431d941f070a5a6c17b86f9077614c43688de9a3361ae26f3c071053a55a436b83312a0e3e448cd941e9757520c1c78baa9bcb11ec34f43a5956e0e9403c4de38b3a11f26f0c29d260d377e0d384a5024513d6b7385fd006613d406482769adf02346b74dc1971215945b44dbf8a5e28fa0adc15b236936f6035804d2b8936862b891029b0b4c843024d77aba22af2290d66d0a41219e38888670e2501e601d80e100f135d604282d124e5352604280811c8d34fe07080d91c591f4e14e8e36883b47843e9841c9a6b1b742b887129a631d3c3024d2b891e15549964d29866a4bba381c6c50aae1c0a68fc88927bd33e60c491b501ee03e487f4ac3892a142c26291a9158533b6237868a99d703d49344cdda0ae438413f908899b316f408f4cd181120b12666c3111319332e018801f028105760ae81229987471ca654cb782d616b2337c66f2785327e14882f310c1327608292a09907477cb4e4c6381b24d5a62fc0db01312fa619382c48f1b1ad43c64bd5981a19446074bc396622eae1cb89cc972f1994b31411b82365b925cac6c30d7a2f4a5c9c38f04752e2e2b2953e970708b466e4b7f88e211ac62f4b798a1647125b6c135027a00d247ec1dd11f92d7e07e80248fd71b143f541b78a9e06da5a7c2032dad2cf622c8e1696531b1ca994b07810a538249bc0f3126d1a6621e8698800f03fc0034af981c653aa561c50b29812ade0d68faa94d718dc6bb4021805a0082463c6e7118d28fe2a39406916f0ecc45b4a1580d62c1a4cec3df1339276631e8f4a9377039c5ea4021803200824adc637223d231e35e88c6925f15f4a97491ba98a49ba48ac0ef27a5240629b959291fb036cb4648d583ca4d8a45ec2ad26e9228603281eb0ea10c8e0fe8113038e0c8a430c6af12b5215e0f786fd1e55099e6e0826722ad2126a5d91248a27152c28985aa903336b43b8d31f22650996179827a847709945ca8857170608ec37788651042599c5a7423b90ae2e0c59e884916be082c4dd813b04762db43b88b930c0e2e2c40c886310b61f543fe886127f60fac8c88b4e90c3215c5c18487092e485c2aa8b78909308ec5b6877117262cf442b8b83041626ec1328b95095222842aa93e516f108ee42487f50ee22e4c59e88571706082c4dd8265240a2d7c11d8b7925460fc45a748498ee22e4c42e88bd1033099490e8b948f070f0c8f2477184ca) (ReplayFast.packedGroup 6 0x40c6733912d0882446a814c5790e25407619883b12c52588c9ca4edd8276153c10e851503b216ccb3b8ccc9c6b153c76e943b1c69222e368888b27e5406e7ed8372a0230b1c165900d81e20c9a698c6b30d6e34c27a8c1fb241135be2a68f50815703c4055406180c235ba1edc06107b538b60308e2c9be701846f94df180c237c2445c061111537ee0308dfa941b0184506486780c2219a5b6c06116d9148603085209aef01846bb480580c2201214ac0610529229603088a4875301841d4500b80c249927ffc06128e902d603080b4804b01840124ffd80c25a2a7fbc0612d093fce0309408949301845244fed80c24d927f5c061297d3f7603095cc843f018410f436380c20d8a270c06109c1086e030821a808701840214ce180c23382586c06116193f6e030966c9f770184ae84fb580c257727d8c06125f13eae03092d69c1f01847074d0f80c2343a6a3c0611a8d3e4e030925e9f1301849ed421780c2085a7c3c061279d3e16030933c81ab018406a4f7d80c2454a7a5c29d1e953db61d895171d9a160a7b5c82f104d3d9e1888cec9e43018436885750a1a3c827b2c1a12b393d6e2e68c8a919315544644f5180c258fa7a6c57123fa3db429f4f4ba6fe3ba45354f458a1e16c2798c46f22593cb632192bc9e5700bca934f2191164af2789c6d927693c360568fb100aa06623cdc6b7190100d60308df10f3600d22e6c0610b993c2e03085711e4a222c7784f018cda35aa778c5710e1d3bb61d986710e213ba62e584349dcf15c42d64d8980c23624a08829b1be13b9633691029dbf03ec8734eada9f21ba23b6c76d1a093a7620b90949d2316dc9634e8583262092741d127211239f62f1913a9cf33f7482c858d20a9397602084909cab35846d7858d1b551cb612f872c9ca718ec3174e4f880e426a721c417204138ce2a294429c63151ca174e258a3a10d2708c6bf0c8a3322701c125240137fe2a585aa9bd719b4a5e4dc1850a360a6dec05b23b1356624b919a934b26941cb8ab88c9357942c9868488cf19242338682999b153c2664a0da3024d92500c42722c927ee1dc9528929f0ec4276483d887e20f240cc50f2d290dae1b58eac8f931f240d981af1d8d1f2600181ad1c61180650089fb0aca28322f8ce8d037240b21f2c51f1fa90f6e045925486d738940dc81ad1c210da6af08dc116e9056e2a2854b094d055e0ab8e6701d639420abc0dd01be437a05dc2cd2a2501ae1548e32801b13d402791b5001a03242fb8d9a801b055c006817902f6449a006c1572692003473f81851cc500361b481570176003402791b50192366c03580c30466056c2f886e10682035c675808107b63b14813810508a61c840f281eb03da3e54807836b20490f6e1b481570176019402793490466056c8da85d9001a0d0406b81df07b63c4c78084530886011466691cc87b7077c04081051de61c842298e8486d3055c05d804f236a08cc0ad834101f233ac9a48e7d22e640840bd8f0d199a4f2a0abc0bb009e4d24119815b236a17641a080f919d6055c1b483db030a40b47468f1d04aa0a9c9e543db809e46d49a480f90bb2055c733804f236a03246cd806b018608cc0ad8ceb01ae03e41a086e10be200342ec80bb02ae0da404083db1d8e40c4082845d0e4207940f68eb11f3240bc1b5c365070237cc300836a87b702046758233009e056c1a091b501f2035c9a483e508ba33341ed43e583be1c840828ef886d301cc0bc817b1031055e20a8157269239dc0c28e6082af08cc027815b19d646d406b80c91b36003405d844f00d6030c2f886e10682020420a815702f606141b48ec3020a1c840f281eb03da3e4c806901b06ca56dc1c084dd1be60daeacc942686d3113c0ef8721020a3bd20abc44f068240640ef8721020a3c1c0bc911c8177013c8da80bb06d206140ab80f91ec202ec1b485d9030a055c20a8f5c86d3055c02791b501f23e042ec84151edd055e02791b50192366c2f8823302b61b8407c80c7018646dc675807300d60dac0b7817106d205646468df30bb2181c6f390e1227616c440c8681186a10546ac40bb999a02ec7bb81851ebd02ee8db8ceb26920dac0b1816f02e232347878e7f228e408c0dc8156801b013c119815b068246dc6759349001a253c15383e501760dac0b8914705aa43d21f2c3e505ae3a0c8bd9027279605ec78943e5a1ea3fe472a817b1bd502ee7bd82d71ea500364a7804f236a08cc0ad834101f233ac9a482a7017600341ed83e50bb2105480e43e5a69233ac02791b501f208cc0ad8341054e0f6c1f2817902f644ea1f2c3410bb20f949e584151cf10f9620a8f0a87b7461c8188e9102f64f2c790400d85ae02ec035804f236a03246cd80c30466056c72182a70be21b841a080f9018e46dc67593491c060d94adb8df30c021f246ff8dbd07ca0f6c1d883810b1200323e4c04f236a030c119806b0192366c0ad85f10dc256dc8a983650c0237cc95482d70176050c2ee80f9018e46dc675934902f61764304851b2772466c85c83b10b12393c08287c89c9f3bb420a8ee89c070b5c1718e531fee43a49e5817b1dcd02ee15380bb236e393c17182d71c060dac0b890e89c07013c8da80c91b3601ac061823302b617c437091b719d64d247ac8f511e5a380c0bd83652b6e3a7430091530c1201040dc851b0b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac41588bb16722cd459f92e308e21ed42de8683291a4a542a98643166e2d0c51f84970db24c84adb871691771b0c374885b0f5a0cb490586e910ca2084431872b072e48f44e8889526ee276a443c8bb0d861ba442d87fd10c620ac4438b3516660d143038b3a910f0cb4303888691771b0c3748c3916722cd44d688651042217440388bb166e35c62a395ac98731b0c374886510420e5c91e89d1139a11a4abe948d0aa636fc4e94887a1924a3c1cb94db09122742309c397139d095e19b829b03b30e2cb4d86608123095c36186eb10ba221c309854d043a074c0ec95ad0fea3a6c04894a52c6a12b41f88d708123519c04887e50dce190475980a31d0a30e460f8bf707e24bfa61cc7f523c230e4a4a4e85a4d24cda61cc19d1fe5184e36186eb10ba1fd40928612910f157c43495e88abf153410e813b0a2a074c666946707ee573c856425784ae1b0c374885d0fea157c6058c192bde2fea2afc6c304ae1ba442e87f510c61cac43288210abe184c09286e70a36221c5fb96672aca081cb2e48878d861ba442d87fd10c620ac42e87f50dce57bc1a28bfd0c0e11f4600837b110d184ea2d920f262d157e6038bf5124e24a40d584692cce55f4a46855f0ab630242a495ad182214d49ba868a84af153c09d86c31e6a1ba442d87ad1872480c66695ad07ee068c7be861304a22ce419682569873153c361937d183256b45fd8e85186a3ab43238c389d0b1ba4431882b0a9e56b461a8e91186202f409d904110ba201c79a8bfb08fa11ac756864326fe309421d848f084e4684742912ca6ff153c09d9041092e387c71883f716f23e6c91194c6a6fb153cad686138d861ba4432882110c61cac42e87e50356184c4918bf7124230049bbc46708e21ed4341868b0b2a157c9ba46138a9e04ec361966708d2081c0ec80910896111c1f584272b0a38c459b84871856533c3098eaca6eb192c927536d966a0e54567536587265472973d48913a9095e7be86b725ce0a6c12b94f107094d8e1c78b5a957f0e5411d4a7d94fa2afa9acc4430e4d2afe55f8b1aa6af4d4458d533d871e263299cc30515f54cd61848ace8bd316dc12f95d70fd617a432189df080e4af44e853338b6e097c20385e8a65f0e4c4c6413f99e2478c34f4137827e04dc7f9532799e209ec8f19602a647097c59d5227a44e1fe298dc393071e26aa986c47115c54c1e5fa842718114c0e4ed8397167d4bfe235844aa5fb11c40a352f9a8ca30f22bfc57f01a90d1624486c306894bde05080d4868b16dca6d84070bd20d1426d52ef966a4ba61cb89d0a5cf3df414d9484a5c72cd459d8e91167d0f8620983e10989068e0689512805300a40d151bd8b7a46f2858c3af216136267058d88917b036445e401388a2004a726c2331c994b862a4942c903315dc40c4e1f806255721b3c0831c3d046e1b3811aa46b018c91a469781c61a5a134c65104d14b6e0f39326916f034c45b475985f61d6296bc0e72db500160f180048027078c009400f85be003a16dc63b2cf508c616d8230933b1b544ce4ffdabb63ff27eed5db1fb93a463658e90957f0e5455f49a99352277c1cc8adca5ab1abc69852d38c863ab225ec6b907ba12f44a952cd876a0ecc6874df99bf2301a50fca1f28f546ee8dd95792ab116462a494a5285a081c05185910aa63622963d5510c3d4b169009433262a3a82960c5750b614afe328965a86530af419452b58db2216294ac6472b754a4e9c093ff25794a269448c1ea51f52e41cb951aa5130e3c5b74fb5882a400a7c6c39f145d048e35986b50d5a048c714c20103fe1c4a713c57f2665068e018801b1fba3ed414b81a301a934ce7148d331c4e3e32943c3b52a513c662458f189bbf0ce46ef5285a502262e4c5839513194a061cb8399143526a61c983911351215e22f8856a3b34764163527981de0b22936c0f30c2949962a9846129c548ce9518b7a934b269491983991379497e0958002a4b30e5c4c751e99c9647a292bc0f3059149567cd8ff32a85200e0ac8802a497128435443b7876e19ac9e8521987ea486291dc57b276148ce1ca89a4a4630cc4a324e2d87ae38b2910c6ed10ba1fd43d49499067d18963128a40a3d347a413b52198b7a0fdc8a952178cf21212904c15b0b6515ce2a2857291533df45b688a88ae715cc2d74a4b8b7e292a136ce4b04d947ae52b838f147547a617382c6a23f447c60b46a98dc61aa28f2c09b2431476630a82c8a39b0fdc7f951c1831a33ac0c551bd8b82330a814c6dd077240a28ddc38f2ab102b60568100a37329641c78a3c831f062c0c7804d234d46460638584a307031c2c3517b80ae07624cdc99b072e29128b2c4970d71454e7be8ff6a2a312b4864511f871e2d9a1b7d2eb06dd44661db80d4875b0eb41d780d4a20b0e3c51b4fb1948a0e3c53045c7a1fa3ec2263c5c90d66171c5b684c6a2070354a299400a1fb511426350e78dee16ca872c6bd0aae47a2785c20301a9124e2ae849290b31514785437790b20dda86acfdb0d71229624f88a4a19b37bc8994d859b0a4f0a858c33103fa0e1a854c3310c7e23ec1c2838726b6392ca578376a0bf4e5c435505d8db615ec38950598cee1c42826cf7d098d40fe37b82cca06303248dc4e65a06237466e8843f087a39826e8d119088639923b6c76d1a13374421e84431a11) (q (ReplayFast.packedGroup 6 0x17a61f8841c8b731e2429a4591a82635a22afc3f1080e10722adcff31fb643ea2acc243264a509c2d84523834215346408df1042e1c92270c3b11a690d1636e8ef0832b10f42218e86802b005453a8195002a0d144348a7c89b748142af420d85ea1c420cac015041a06541a2420d974e0e3c5924195802a1bbc432882110ba201c3fa81a3041a06ac26d84e1071e238458e8b1f0b22065459144e18dde21944108911173e2e842c895651749136e0d1812509b60e3c58f92010ffe2c8a26dcba124021ffc5d2420d802a08341a2d31b26ad083600a81ab240a153c09d80d12b5a1bbc106886310ca24344878ba7173e2e8c5d6872b10420d12106c38f16422c9458e8b2b1c6a11bca468b22802b083400a91d089231514773420d841a0054449448d8a920684283444788d65812106c20d002a2e4a106c015041a111c9028c0f0d862ffc375885d0fea58b49338c28841b00541068c4318661b0c37488630e5606ac49e893f10ca20845ff846788de14d47c58d2d0d16484416b81e3249d111e00a8c1d088e21a46194447802a0834621893f127a06ac36186e910c62194395882117fe0d167c5846f1a5a14d40f1868b0ab60b5c927420d802a2ffc3618015041a481460786e910ba1fd4ad683f10a924a8c614420d802a307400a8bff0d860054374885d0fea23ecaf78c0e8363023404482ca80874d246bc40158362544c021801503620d1410e854d14e6143c36195452556083437543458362544c00a80430dce08742a68a73002d09162db86512bad06c636181b10dd6216c8ce88630e56010c00a8245068a0e3c5d592971d4a515495e86431ead0d164348014848b190436181b10dd6217440387f500860054a24824528a243241c9838f175606544da4245a74615bc29741b1848a06c402180150d8643245d583f10dd2217443187f50e564a8c1a29303029a3ab47969454868b1b0c37488631056181cad685e90a8a0e5c59b4245802a15340d880430d8656b4375850f0a9a0874751885d0fea58b4122820d180a30549338c2e848b304460092671855083642d919d10c61cac323954b24ca1a0a0d8cc390029049e48a82cc802b068c093801523322194410885d0fea1f9402186c3054e1b9c1c9838f26ca2eac122929706f611a4b338783041a06c428590c907e212d422584ad00820254246935c836344cc34e90e0832b122c90092a32bfa109c2918049020e07a40ca4127802a1b0c1c781b1024e2d2c5a88471110d049e0d88127002a466442e87f50d861ffc933838f16ea17ec4438b7a8363049c00a838f0086466442e87f50dce4f9400b81b111d22d247018444836306c49338b7483631b9c1bd86e7002e181c36d8641250e589c13d83f32aca2ddc2ec88e51471049e00a838f008648143618dbf168a4f945ac8427024e181c5ae4127871e4814476919910ba20bc2db92bf0c3e2d9414695ad250e11147c981cf1e6d00560d186c30dd22194410885d0fea1f9400a82a700862eac9739667036243241f88127096906c65d592e708d2142c048820717561b9c1bd9133031e10e4a57912f1f82109c0d889d2824f55f42349667089606ecac140918c824d6a00ac0430ffe1b0c374885d0f521f944328821068a1fd400a8bfb24ce309200ac6c30dd221743d487e510c6219441083450e561fd426786e701222cc4492892312422fe4196848b24024a8ca6794db025a049c1f585b50b7216ec5fe811f002a1b7c303825104a61f4423e8c0106f63fb423384710816102489240918d861ba4432882110ba1fd43f281ab054e0242222c641250e1b6cb1383f304a609447c9821b01aa138405085c12b9607441c182c887e73c9c7c995f101a90d1690281ab054e302c599892b17ea0d142c88c09260e55f423496670ab2111422383f309210d169028bf512560494099813929de3fcc123811f2afa11a41f589530aa6111424f9411260d024623496672afa0fc422581e31cba12d2021c0430d860244375885d0fea0d1446e84db17560e4caf789b289b70e4c4d8434580861b0c375885d0fea23741a284e52bd257bc44c434590d2068c4db847d0dce010c28d86c301221bac42d87fd10ba1fd446e8dbf16d24784a2d83eb024a0d142de811f06f647048998143082a136a1a2c6c31b7e1bac42e87f516d257bc1a24b6996d22d1c1228b6e9b7f2d6c5a2824516c126de6df86c301221bac431882b11ba181c1c989b69b7f010c36186eb10ba1fd437388dd27ca181c6df83458d861bac42d87fd10c620ac5a28b47068a2d326dfc51b1b7e109c1bd8439225d36fe5ac95ef16cd26be9a493a90599010e021855f1b7d010e46e8091135e1b0c021929726ca2eac122c46f110d010e09d854f20821b9c0d18f350c82183c2de8eff00863eec128829b05960b1c12280a1243d26de4d989b9266626324d7c63d11ba0244ad783930d861bac42e8807136e26cc4d7935b1e7e26d26fcc13b1cbe095c5b648dd871e0242443c78311b9024604888871bf21b0c375885d0fea0e5c5998b352bde2eaa6fcc6c30dd621743fa8bc393a2273caf78bc2910f221c0488dbfaa2630e6320945095d3493457491f72dc64c3a2f4c98f0bd2275a45dd6351bf1221e04886c30dd2217443287f51042221c61c88bb135a2ce459a8b33167e516c23881bb0b2930e636186e910c6) (ReplayFast.packedGroup 6 0x2f600a8f4d017a18e49cc46c38db2183a19bc28d079102f600a8f4d0a4e1b0c05e8f4d0dce2f045ff860f038b16fc7628dea817b07140cc83eb066e1b9c7a68bc1158e2b7c0e2819907d60cdc36186e71e9a2f045ff8ac70d7a4854373860f0dd23b141ca80bc958f2cac1ca8ac695bf2f945df8ee90ddd071600a8f4d0a4e0712374c85d0fea57d47e08ee916b51b0e7a68639294107160e28a1e866f18e4a248f4c838b2b7c7a681c5066e089c06843379e9a136c56f41c595be2bd40e286c31e9a1b9c0cc8bff07d6183c7f186e90dd60e5419b8ec52c8e02f62df8deb017a3ba45708aeb084711c487240bd817a2b8c9698604866f1b0c37486eb10c61f5456f819915ea1b9c7a68fe308fa183c1f58bff084606641fb83f5017a0cda374c6e71e9a2bd456f8fe30c1e16fc5ff81c50dd23b146f583952c8e2c2c5738b0508d2439458b46e98dce3d3457a8adf1fc6183c5ff81c50d861ba41ca88651042089c6c28b0b15ce2c5cabe855d240a2bea56fc01515be149c7a64adf802a3d3457a8fe303320fac31c81c529421b0c374839510ba1fd4578903b1dd236dc56f503b95e64a8c5824af1acf22bc27f1c63928912bd67a68af51d6f149c00a4af59e9a1b9c5e0863d15e92f0631e8199002e52847934b5ba4662d821e7cfbb2b71071600a8f4d0c724e640e2819907d61b0c5e08b5b0dd621743fa819907d63d3495185270dce3d341e785492a8d2f063738f4d0a9a149c1e7c37b17fe0c8466e948f02f60f3a0e2c6e706f618e47a693990dce16fc7a680170cca066431c862d07b244c43038bc1286e27640288eb7038a146a5adcb61168a2d6c3758ee990c61cac42e87e51dd1329e12f8ca693e727cc5b04fcb884e064c9634fc1968a4a8c5a4442388e2108c4b18285050640ea7bac6651c6d3dc62358b549ed74a8c50349e988d227a27a6c0151e7f0664a898f3585b6015c29c43378b7e59f47dd83371be536166c2857b1dc93b0636f8fec866f0cdc7604f2d843208841d44f278cca58ea0f9c191031a07cc0af4f15a74e03d40c54f03856639fa774c8370a6a3b0e2128ec29dcf392c13790109d8b17d48eb8e5888db05cc2364ec38c863962760cbff0f1d3ade6d6905705020a1484490e10d26598256dc6912c75246e0f6891a95432b6c5504eb58d22099a759c3f123e9229e0448a73114d3ab6795922296333fcc6f948a79632229a5f4c08d0112030c0668be89d4b59f464c43b987724462751c0c70b05137636d84dd030607441c087129d3b142ca124a2ba33652bc27f4093933229b40498a2a962b22146be827f1b312b6e58a8c49162a2b6a6c2c5bf0c721b643368d849d2f300c62284271859326633880d48653015419443f38c7e0fca628cc9908de3142748c5b71d0b191421386189cbb18dc74b4e43884e390a56dc30915b5390e7dc8f6b2bc938160af857d0a85367621a8e589a4f38144c74a6b84f2497411f8a6a91db367469388ec9c6b1274a80442b8856176a70dca870ced0fa620883e89b6b02c4646478b9b6a3e6a318c47108d6279213ec96f07b24d7a001ce1b1d6e000a106c27d0f160832317c62f1dd218c2711c2db00a614e2215c3dd085536d66f88db49c1759bc6f24db7a5462b821ccc39915b60e646db4d639ac625e64bc841b1c85380e06982a52d350be617c87f89b870e14b4d83ba9b83388c63b4d459ee2351420b8f789b7f59d49874db982be061a6c0ce0b1be214f2659cd611b024002658c49f2a7132966558ca50ca232ca651ccb119464eca1f4c6af0d5a0fa246ec6b711b923d6064867a879f12cc1e7432585d60c92380c6c90e0223d443a4cb199624b3c6564db78726269a6dac43307d112c62588ce69b6732bc3238cb29b4b59cc1634c5d8a8a54621ccc3992aa52ed662e8bb5073e2fda6cbd14d1b7210648a34d81882e400a392c7251ac12e0e06980c70649167e7609696845b08b42cf8b830aaa331a6bdc63d0bb535a67b09111068e421a155d0e91eb20aac83e4d4185ce4e7a1b5c36b19f934ee14090a484d31b3412f82689a6b221c54e4d338bde5a9a640cd331902105c20d91449a6744fc6d98419227909a621382689a17387467e84171c36000c68581af1d6922967f188a51f35349e20d841921d534866908d269a033c546808f029a173b0c20b8ec48bf7106c2fd4a6788d6299a682c4c50dee176a428c09b10a1338631e85c30bb50dae1b582811a6532066da84151b6d2ffe92e87731c6d1a1e3238686966f2cdc6bc48e59a7623945ff4c2f98b631fc2b28c6497ff350469e4ba3833233849af4b69a13a425c20a90a48c071ad4317424d8c06093259bd0830832421a58ec67b0c5d2b1699085f51cb11f666e187d91b9929d63178631011e1732539ca73296e35cc141904a94e741f46e0903c93a7176413349b79b06425c20d90a48e4b1c9480349b18bb21e2249ec93d1b05248686d90d9082e3652488c911124124f684b84172139249615a8ac4924336046bd84151af92446488841b0832424a488ce9d2135243e6828d0b082a341a476cd97082a3662474c0e10425239620d84171ee9212632387bc8f1321243c494971b55238623e826691bb1ad41f4488794da109c54647fd8a8a3d323e8c46918f51e26a5484151b491c9620d90008c3f0bac33b41bd837a112a2fdc4171f95))) (q (ReplayFast.packedGroup 6 0x2efe42e885b100e46745df4f998bea104206ec0dd1ae909be725826f04d907de0fa81f720c92a0e0698a8295e72bcc188830915992bce579830518212a0e063832694473e645118a53061a2a0a7cccf99266a307a862cd912196105c862517ba5a210d48b1ce33086d454e96884369347097c4d15151a5a210d2701ce03035256028a2c0c908fd44fe13386f1155d42be17491fa9f330c4499c4e1d84ca478c8fd4cfd99fa1f2420c8e1c9deb1b5c37a4e619cc6340c20b8e609b4f018c0348da6961711a42358b0a9d734c345734e218c72412a552d08308b6422a33ec6290cf92a5e77c8ef5082a3bda16cc06705b11a8e35190ae8f2f2a5c54e85b715491e36356878c8b930a6c2e442d984560b643cb455f88d2157a70dce1b27e5356e641818c8007000c70e84150f931f247108f988bf717ec6ad4e218f92388475c5119a06a59a48fd48558c82392c13b921301924762093c855024d1f663ec91629b03155c6c047d98fb21064881c41b22b1435632085c304a2176a856c6b31dfe3df2854d27923b1425e2ab920d2401090611c824089731b742e784b89d67101c75948a98a9614544548f7d07ea1312726c54b254d2a965428aa514da2a346668a9c866b393413b415d866a057282bc5b725bd412e2df8b1ca083125cab595a6a07b01747cd503b8aba163ca2b93eea03754ac43c4ff7a39a04da119c23304d93f6e02781712035178613b8f2b0bc112e61fb84b907ea43527a1ca5f07262662661c311060a2ae255dcf4315752f061988c731781172e2e58cc2987f55045c34b8f987e0e3c5c7429f853e304a7e9cc49071e2e6279ac6dd1e691f468c687d119d109061208da498e70cc41d8893a80530eb40144c5b98b6101c6394fc181fe035278ad393047512860128a7482bb12840ae418d9e2a06327a6c29b10f53cfe069867c9e6b0ec468d4cd1811a3342773c0fb07b52b060ce838a806b152456080349dbf219441088630e5621743f293f508cd388e71183629d7b52bc0c64d6baa26190c3268d6b251d3a3e58d8393135538b614e8dc29c470a8c7ee4bbfa9362efc7e94e19a4023a840d694329b0315744fc4d6d806206a21a6c393069934e63218d6a9a63199495e4ccd8aca3af2575c9cd17ea2cc45fb8aeb18092fa628792c0962f40a464c911927a12bc61cd8c9695d704ac8a74ae381f21202510c5491b0121c6018924a8cdf18e433745c98b9221c24b1c08b2205215e1718856827303444d24035827200d247fc1e51d1d1f0636388fe8f1f0a7470c8d388ab716dc75e42db853a0b6c79a8e230036007c71884dd0d6a540ca0f44dd886a01c225ec63b28a110ae3268f5684fb0b5cb214177872a288209cc08b011e14fa05ec0bd04fa04e43038be902ee16f408f83f51dfe2b8c58b433380ae0b320bbc27d0b7a04e408f864123be0fac05e86e10c0e1b9c198946f271a12f44d7848700ae14e416582cd052e0bec76f8327018e05dcace84f306660cc4a3786e10b7a10ac8cd8af102b213740c443338dde21743fa8f6522a105de24386e106624e3402b83eb02ee4b843e093b90326258a0bbc6ef10ba1fd48a84139827209f40bb80bd0666544c2accedd03450cceb3e81990ab619b490c8ac523e10a9678b84971fed04e605e827d0b7a05dc15283330dc20cc48b295130346153409d821d0a2a333409c855927710cce9029512854b05dc05e827d0b7a59f40cc921906661e3a0bbc27d0c0e3cfc05e95130dc22bac6b683311eca5664ae48177054919e633c8d309adb3b9c8e895e92556551450f944725320fc4af383bd15952bae13e86071e7e02f4a8985bd15d6176c37b8d6d0346087428785ad0aa6474495592b92a892bae2de8aeb1adb38b40d14aeb8dde21743fa83eb1a6e1a8c0d195e9262e08746b6812515d64ee279fc19904fa02f41f58ee78dde21743fa8d37090e0cc4a374e2d8aea4af42fa88029bd7035411081889adb0874afb850f02b2474c0c5805112a600b47164c9398864be4625427d817a324c6b6827d1bd61ffc19883b12b32545cb1493d111623a8e75180609bd737ac6b681a28f83006410d87c09bd702f464986e70c1e253e36e894e9b6f19dc3874d859dce47a209cc13922f535b6b2690a304f934de25695e8992709f4629c6e7002e183a5dfc6431a6d09f65df80bd04fa314c62bc6dd06622f061d893d12a46416213ec0bd177e1b745e0967d033216fc1fb83f51fb61ae48b28f7d054609f2629c0bd17822efc36e9513076242a22add67d0332292c2ad4b6d96da38c2628c4950a1637ea561c54b15852f065df9513017a3cfc5e086dd076256645f2c29720b12f0605e9513177e009c1db82770dba0cc41d8959d2a2e528c2968376977f2f0446380bd1e7e2efc3754bc1817a3cfc5e083b111612f063778bbf90ba216c417919d11265154918928e878b059c0be83c496b718b42998716962b221458a8d6c826f1acc09b93fa8f1b1acc3c646a9892a0fd4354855b87ee0fd42ad4b1790e248624b1c6ef10ba1fd440384ad162e258c628846b288e315a58bcca918a646846494af5a17a1eca578c191030e056428d4aeb8dc2090c02b867907f24e341eb83550c092b8e14d915290e30ccc4384505914a3e6c35b840b0a092b7e0ac850f23791e3e138878e958f10646d646e9ab5a183a137c26f1639) (q (ReplayFast.packedGroup 6 0x3eea32dc0dd210e423434082d72116019422980d701024b6442b881520fe196c308837d086e3e7a273c3c721160374843845301ae106c6bc80f701da03d483a8e391fca1a04221840d0b1a4a721e3c0dd210e114c15680d71aba578c84090850836021c21e8d79030203dc07681711fca41d471c8f39081a0b5c03281df24ed0ab606e908701ae2cdc84180f701da03d4034844f082a41d471c8fe521020204156873f078e423416b874b03be11760b88f38855b0144206843f210a0f6415683f909823b4a206cd1102f63b4a1e3c0ed1c72020407a8fe501ee41d406e9087089e01a40bd81711da63ce408282ad0e821cf493092d710a60b0483f83411ce2422a156c7990bb240da06ec0ff01f241d46bc80dd00fa40dc15685d91f510ab6156908d01fe03e46bc80f31c72037463186912d323e642fa85110c1d0376156908d01f203f47f280f31c7203fc83a80c90e661cd439b87c30e7e1034273908b01ba067c84086910bea4e1ca1f8677078e4214308844108ae10ba06ecd7900c602047d48aa525ae037483f90710bb240dc22e930089cf42242ce869108f91036206908888bb06bc1c08fa2881b078c0f081df211641fc79c84e7169d0ab607c840d1f52422422e908b0b3a103484080ff20ea0b5c07c8d7900c603cc71c803901fa3f9406384e31d5247149b49321230617741e3851d210a1bec22c844110da10b47d187df0fc20ab440a874718c6197c18493bc88bb03fc83a82d701f235e403180f31c7200e404080fd1fca035c22f81e30e961d2439f8775246a117476981b918ce0c14107445d81fa3f940f180f31c72020407c8d7908be035c07f907505ae4224206908100c63ea481e80c300b2059c79c88bd099e137c274825b0472040c7cd83df08b922f68e2932108bb42149dd82a724550ab639a873f0e66103484080ff20ea0b5c07c8d7900c603cc71c8039010203f47f280d708ba4b5c3a4907f03be3ce41568441210a3dcc0d588bd1e790ab604c82ad1e7b0e04838445d88ba116484192c921091036844840d2106117407f907505ae03e40798e3901ae3cf47b485d9207b02046bc8039291e48d27b4c0fd1fca078c0f081dd03be422c83f8fa31e721674a3383b123053cf607e8fe51e7a078c0ef908b09ce3ce279ec40d2106117407f907505ae03e46bc80f31c7200e404080d7246a03e407f8e818bb2523a206c0ff20ea0b5c07c8d7901e638e401c808101fa3f9406b80c307ae4f5c20684cf2112357427584df21163ce422f81e3246a096ca478103047240f26f3cd79210e2cdc20d91a9210136f6afb90d4963309441298b189ab736f408f4b1d87623cf2030ce0f00c2379a374c88923b11b1e0798de08be715343744513852e0b22192c6c90aae3da217ac6c70c8e56a20b4c0e1268902ee2d882f502d237fc04980bb05ea16ac28986f50be623d493486ad0a9a1bdc6ad85da85eb02ec37a85f31bfe024c2d58ef50d6219d437b86ad05ea3a0447a82eb1c5a0c9217ac67505ea465c58e4e8181761bd435685ab0a9a1bdc2d88e81291e176c48a82cd25093a0674089d2817716c42d586f70a9a05fc05d8e81a49e16c26ffc5ab0b62493c2a691bf02fe1bdc05dc2671d0224542ec80ba900b429487f82831ba5024e04980bd0bb216c411085b10b561bdc2a68093017a33ac6ff925b1d6a3e649c38033003e17d4402869304aa42a479692eca4b7006401683f9270e3ad2049c5b10126496c67585d9249e3ad292dc5ab0a9a522a27cd4af09f20472927cf99270e3a6436a849f02d613fa049c60d1bfe009c30396690b56153437b85b10d26493c48a8c831ffa0b340498a731485024e5398a791332024c92f524f8b6237fc2d586f70a9a151401386930332176c35a85c1270e099c07a88b3236a0b3400d8e02a49b157492d8b288e871d0c1ca8c66860f0f2c22083072c2e025a925c6f31eed44ae042937a9b6344dc6d88419225548ce28e8580a43f10943218e59047548661018e0e9bdb149c6f6520fa0b2149c3c7520d8c1a005a582c0152b360f22545cb05060a2a2a7fec0f5274d0a661298ffc840b10e4a21808f1e6e0a6410280d493bb474c00189dca3ef1e248e9cc8104ce23b40c191d2a3e330b46268c210aca1f628e9c3c11ac521ae34982b51c6d17fe14e950a86eb17fc2ec83750c0e50fc306843508720f9c1bd886b0d22325a435c60d002e1e244598ee68bff18f4a7d91ab033112fe2e8886b0bfe00c40d480c70c2a3b9c25f852e9dcf18f43e9829d0d260b222ffc4dd0875168612982511f350d3e082834e8afb151429b8ee70b5d13b699e898e86eb474c7ba91f1046a17642df866523c213b4368929f0dba17fc047837506f6397427686d11eea3dfc36e91970cca4a7c2ff857d0b3a16846df457d8136160c935964f16da146c4a2953486eb08d415a93d92456095421a956b0afa15c428d815f06f60dd28f8d1d30b7e4a7c31e85db2d22510a8f0c63d23c2176c91493a90d3d478698f91b70d3d474e29784390a5656b28e8c0ef0c2936a6034808708aa49ca172c2cb059a0b9445f4d539b5236bc28f8d5299ab33545ed825f151918de30690a301a218dc00b85d12b5a1994316854910d748ac21a44ef89de21aa8e6c39713954666a0f86b500e12166a028858a31b12541fa83f71419432e09d821d2771) (ReplayFast.packedGroup 6 0x1e9a1ecc32f210e070420d908084870c547f2832f210e03a406c8ed32116078c2c692fb0eea090c0ed81c10e850f56459888309650cbe18a8fe5211200140cb83df23ae58748b1847e862b42243db8315210d0c6628e843a862b070484083192111090e0e0908121121d7420a908309c611cc84541dba642420a0e0d08901b23b4c0ed8e3903824c84121808f03723f94185c181166d090e84481c126421a620edc057000a029c12183d9044e0fe2097c6912119025e6bc85d9206e001433f869d0d2241d4a47908d01c60b5c03e873b0e4649d418a8e39054e090a047c09701b23b4c04781051e72117459b885727ad025e399845c811f422422e908701be03647698041011e35e404b908506161d0459b875724c20f5c6ae8131211612a423981db0826182428d4097811e11740e09321166d023e22e83eb210e037c06c8ed300a206047f281711e721d1c841844f025e42141ec80970382023a04bc04107aa490a047c08f210e037c2c5858d211624047d1846900ca03647698041000a025c43692db059e3c2c83f412f889e019406f8041010210fc1e6809710fe1d0439e875724c21c743e1812f178e0cbc21784d109aa16ec7a0474788ba06047f281711e72077c84380d91da635743a3908b26421634842843f0eb5117684380d91da60104002908108363d546bc87410eae422422e9269025e0cf481b445d81b23b4c082845c8e8f0364769804109c613ac8458f3908e604143af873f0eaa3d540989081095201449a54743882a4202399c005274d1c161eb8b790a3511ce06c8ed3099e13acb298f388383070423990870d33065c298c7b71fc911ce1ec8461166e4224028850b07f1070634c908b0e0a0f64a1f9321000a475c28e85310382421c30384808383133c06c8ed3000a118422887431e72246c239858d08d21ccc7f28e3903824f4a3a1c0d909d6215ca11805107f11cce04080d91da6001408281ed153649bc167875f07b61cfc6888fe48e0b1a64a1f83d9264200148eb8c59115e11fc1fc908700ba182405e86070fa11a66af190888c973afc841459d81b23b4c08281b900822f1c3af91cf0eaa1d0c09744e9978e3ce20cbd083000a065c2748d791daa120423f908b0c9638e402580a9110622ca274c0d91da601cc07084e90e721dec2ce81ab037238e49ea8fa88b3b001423f858b0b3a08440f1908a89d303647698073000a01e47d487330901065e10380d91da63e8c08381ad03ba13a434c87770ed6065c0098fa88d33081c2748d7901c203647698fa303ba06b400283d1042113a67d180d9000a11fc2d184e91c72012c0e980a68cb7039c972464b8b16192c7f285a92111192e040845b00d20364769800503c6036c0dc934504220b3c3bc900b24c207e479c84d324dd13a606c8ed30b1642242d48fe511fa4cac3bb44c19e720414160440d89a60f1e22e908883b74f5c0ed4307887e0fe402b8e3883b7421c8409089060e0b440ed90810b16421c06c8ed326424214043844d087a06047f2817101d21d6c79c8e3900ca22cc0d5854d0f0a4d1446587770efa1f6c3f8869908f21844325867f0e0a4232183d0892102421c1838319883606046bc4307a11242048438fe505a24c8422e9081210e421421e844d010e03a42c580d91da6001403281df0eb638e404488b303564d1417ec2cf01a9072ea278cca822f044c46640d9a11213a406c90810982196a06cc117000a10340bd8d7912e638e401c80d90102018c2c583c7210e16a42d1859d1fca422c0f18aa5210a115c1e58441035e3e8c045830711d2072c3ee87e10e6e1d1c17e8752839742140e5842d0a3a19840fd907f078241d434d8b82860f036401c81af1f46022c22081e300c600143bc87770eea1cdc39f8d5f05fb318c62f82cf05fa035418c9074835f06bc1834aa589d210342879320822f2a9484381cb02f635e4274841b2102130408b4aa5800a1034067931292e700140e58348917b578c8454117822e5a72274c1cb09d242042608c8289d305ec7d08d788397072c84088bd210e106c2748d78917b10342a6800512e513a60bd9088839710340028b4f039509867369312839700140e593a71af1072e03982611c72072c552840c84c31034130908109d222f455282612102103484485d526252d3e2a68972954b15342d990791aba2cda45ec21d0819215e59b84eb211113a613084e92101139e84682d720e90986206908909ce3ce40bd80450356162c0028d790836421c2d48fe503be41242408f3b04c241d2429d1d709f5139e0b39088881b4224273840c901f183423e44e789ce420c002908902f635e420c847f210d1f7e30787338d3a3a02274c05b000a46d208bc117022a0f5c2e791cb217a104c274908889cf139c32dc05b2695139e84484c1081b42041569087078f05ec168c41b1af10ab6002847e84c30a9c1598637206d037627484df20bd004e28e91aa800b422415680dd210e0f1c0cf8f990bea420426784eb09c6379ca1f8f39211603dc07680f5210a3744130806520ea38e47f2840d0e7a1f0c40780050d32004c16886110df64bb483843c7855a037484380d7211a0f1c84584e7210246a41eb93d70bba34cc26784eb1e7207b432d907501e203ec71c8fe50b1a1cd4769805b0e651cd60dc9251178d1cce0618fba8cb7030c32d8e3900ae)))) (q (q (ReplayFast.packedGroup 6 0x2e142a2813916c202f40d0962d23b61c2c5108b6f0aa615c45cd914f10de04941cd92e125620e22168c13916c22d44377885d0fea0b44af78b6e85a30bf471e82d085fb04e45b086ef10ca208442e87e516a226f41f88469037b06f4b3342d18dde2194410957d16a10b062df807104a2094cb3f84331f35085e2458bbe82734f1410b854f273250f431c8138855b0e4c4de426184a222a2121d43d1349085e2a5943d2555084e323958a8423097c00241f9880e27f20edc6b30ba6132a0e0d51110a5012e0258a948263028c164412f84a64952072d3631815036e2a4943a81b319141888648819f0c341848a3081673b74a8940a9842e025e2b88ef105ee1c4a047c27b0db24e7a03cc1fd06960ea472c404b8c9a191c54940499cca29b412f8bbc807729ec6538bcc800b012c002908100760b42002c04307ae1f3406c8ed3007635e40318043032e4214002819f211a1164024908701ca01e48448d5d09d6422c79c8473020a07b43af92610d5644ac39f82cf05ae41c483a831f054e0adc41e8e3880f301e4021963d2112182438240798092421c021819f211a0f5c0cb908501b247148d493a31e663d2495e83070bb202f476286071b8231ea024c03b000a025c240403b807601247f240438086012e8439089007614c2024c1812111010e230803b1fca0c2c844403b81b23b4c00281c103c600ec843808f01d2163471c804921024f4c0d582110ef24984021908300f21302021c03b210e023c71c80492102001402193d300ae02a40cb908507ae089c18340438076023c71c804b00c6010a025c1c10076421c2c680e9032e421422b81e3010e0364769804b03764d12025c0492102012c79c8079033e423416b80cf20e901e601d80b3166d012e1678005009641d49248078819f00ec0478e390092420402b82dd062901e606c8ed3020a0124840803b0382421c2c680e9032e421422b8078809703647698105009242040e0803b210e16340748197210a115c0f1808704fa4234025807988f21fbc9308bc70582133c9eb9082809703647698105009242040e0803b210e163407481e30606084c0cf87792106498416040498076023c71c90870836010a01dd08900f200ec84081c103c6065c84280d91da601240258e3901b6110468883a50e821cf42aa9261018a2f1c0ed404ba11201e401d81c103c6065c84280d91da6012c84182431b52498417e404ba11201e40cb90850382115c0f18087000a033c27584731e72473c03281f9018101260249089032e421401d90810796036476981c108ae04bc71c81312106012c3ed83f1085904c60cb908508ae03647698005019e133c2758f3907a2246a097c3cb08823444b0b842c819f471400f80cf08fe512405340cf819e4c92025c079032e42140e0845703c6021c03482430e95012606c8ed30076420402481c1032e42140258fa3020e06b428f812f0261012e844803b210207040f18197210a036476982ad0b160e9471c830101c2039c6bc907500960982180c2ad21120c0479c8171065d0e96220875a865f42242d1858b00f200ec0cb90850382115c0f18553010e35e40318169035652bc9d1853b1f52128c8e24301855a162c03c80d91da600ec8408049032e42140e0845703c6021c002810524860f6454d81ab1c72133c26990832182471217ecfa902e2103427441f981c2010a097c41f156d01e60028079099e04bc6bc864b081a0702097c07300f2133c01d8fa9082217d42fc908d0e9e0b8c16e907f06fa41c203cc03b00f23ce409781f91f520b3c00284eb238a1044016938320fe17d4171908c83f3081c06c8190825f01e41e340b382e2422203cc0d91da62f1c03c8d790b3a0cba03cd1cf0e7249843bc80b3059e036476981c103c6001403c812f090a162c1808212825f1a7434884e68077081c06c803b2452061a01dc40f032e42140e0845703c6021c06c8ed3245235e4031803b01c20e947d181f9211210bc0979083079a0bf491a81691b52162c2aa87cb0812177440787de825f48a46bc83a51f460384031840f032e42140e0845703c6021c2179083025e101c21d81690ea2162c2ae881508fa19fc348865f211904be91483a51f4610ec0cb9085079a48a46bc80e100c6103c0e0845703c6021c0b48da90e961d4c2c587cb0fb6205c20484310ada1944097847c887707e417ec08b000a0bf2217c4eb27ad0e966bc80e101b23b4c031840f032e42140e0845703c6021c28f83a5156e1d8c3b480c10eea0b3c107830186024b0c83a440f81b23b4c0d581b927aa38e21ecc44110fd0706844908b03820f64047832f166d0f668458005081d0cbe9a48e38862b353c838408f81b23b4c0dc808e8487036c07080431c71070627191c5003e001420790871aba420400291b505a1065e8448197048622f20cbc1c11c720c547f280d91da606e404781972111090e18a8fe503c6070471c80d91da606e404780db2112001499084cf09d63ce41e8873483b7018c79c81711af10706197908703824204844824303b6138c20a908283b7076c1218315211203641ec8d79116612cc217859703a650ec29b8438885f0f646bc84b3054e22cc0d5804b065e421c227806904860c547f280e901b23b4c4808fa303a6020c08381dd0a92160c21c820320fe40e483886291a9e423483a82e30d02) (q (ReplayFast.packedGroup 6 0x3e4c851863d01aa476437c82f10b321a7a055c63d003200b406191b50df251448d6859707f2181c8e3826680f3183403c80cd0056032c05585890c0e09dc01691c5004a55841bd8015123e010c4c0825f11a102ae03c86070c1a190c2ba8017004a18f405580150df2165ca288300815726044c48651130901e613682a10c1a08242ba80170aee3e4c03c863d0556181c5c780250872024c33f858b027e02ac27184f7238e46a48de8bea8157190c02185e3224a400c8918cd301563a5a09fc6070c7a04fc1738ac30669082603c826d0542183431e82ab0c0e2e3c01284390126104418585791f260c542d982090bc60014909813f05ce12e419a42098c8618f43038b8f0126009433f858b224a400c8918cd31d2e5124055c08701d202ac731843f18ee255c4f5865304121c9a18ac60708222e3c2a585970606010c2f191268617181c208807904da0a843068b8f004a154c03d84072b5a165c89340798c860aac306809306f6393403c85750a1e005c180407984da0a84306837b00f20ec400b948a80f309b432182ab0c0e024c150860d1c9a0c0c1bd8b8f004a19fc2c593d1194a56b42cb807886070b9c19a43018c0e024c31e887102b22b7c3d991e1031101e632184390aa6104403c807b080e47d465b9173204642748b683f103c20b8c66980e900ce021c39342ab84da166434d42a1804a02f449280930c7a46dc15088830df2165c7c98201031254ec00a42a18c0e02f491591c7236e1a742ec95ad0b2e099a136c6430c7a0866a5a869e834b0aac6cf407b80f63302049c63d034a56b42d385a50b36024c34f8025124a15342a285d10c1a09b41bd821905420d4c1ae8de9071509b6ad6854d0c1a09b4a4542a1870a0e2419c945284db00940d28ceb2b5a15342a285a70b4a18f42cd80930d3e249400a953b06623af41c542338c1a088600b9512843b019c39341a58c1a0692102d1c7235208120d2c0bd034908161f185da834b0874a45407b8b6e01e46638cb50ca2411a03cc6c50d96331a02ecc45185a30846668c02804b38cc0d2801f2cfa10d472c8f2d0c7a16fc0d2820500ba007c03d84351cb21a44110860d0542005c3038233009e016402a8025082259f408080790b6216bc2a588ed1222358c3c4817306f623941a083ad107e474c3b68aea80f31a440808643002e59f42a980791f0a1cc44768d63000632041e089de84430694102805d0c1a0a8400b807b0c0e013c02c8055003e0094208967d044209b43488101075215cc3c4837b075a0c0403c89dc860347dc8f8426d834a007c13642a1834a007c332826d9cb238cc21a42218c7a46bc31e807b2cfa3cb434f420580f6183405e82211cba005c1028398844316fc31e85db1c662b6a102c1a500f616fc31e82530666176a0d2c1a507aa3b9c0d2807b236a03d48d38e4d1cba183400b85bf23c20f5430380250822081405e85d9118e02f43218221255e1e8c2a2935f0b5e09b42a98731000627fc50889ed1d6627da102c1a500f646d48d38e5d004a08147199426840b18f40d2807b236a03d48d38e4d0b7e39743068017060e1ecc3038b8f23c2190c063895b07aa009404985af12c606142a28e1313ea27f450c81f91cb6135a0d2c60d2b5a15340d28ded017a0e620d2c07b034a56b42d180250b4a151430384110bb223b46b194ed040a088691592af12dd0816153863d00f6181c2df8233004a10442ec891111da18342c5878902fa0dec0b9834111ca20fc690810527964a8448791d305720d741a9917b26bd069603d863d034a56b42d3859b01261a7a0d2d5ad00f616fc31e854d0a8a069471b8e590d3e37948d58e6b086a1664102967d0c0e0094208860d04422c5c1bd96548443183430380252cfa0eb41be86e522f5081631e91ab0bb648ac25f820506e906962a585450a9a181c01284110cca1a440498589040206246418ccb1d6a3672053cdcd08ae371a03dd65f1c6601ea012c0252cbe16fc31e8025111259f40538c59034a3f042be40a7804a01ee2df863d086a46ac1f3886b0bb5009631e944900f600947198435003e0f9c0538ee6804b0094303807b287e18f4a24847b1bca088421a91ab07ce3b9c459850f1d6908862a2856f0b5d009603d95110442181ca1f85bf2cfa18f40128c8b1c6e1a7c1f382a11f0e16a497884fc804b199c314802507b60a5497888b9071901ee72c86911cb259f403d8819075101ee23d80c70c7a51242df80711e1a396431982a306061834698967d28a2510c180810100f60decb2083070f66514c1c38e130d624e9405e9554860f006c01893d913b101ee357849f00f63fb2181c63d289234c42df967d06621b8c35c9543156213743038f0d2a2218cc72c82a31c961a44349859f2bfe0eb4a2183010202014402785da860316942cd809285fb2e3c2038a8485a31524a5142ad8f360e2a136cdf70695090e80d958c832f2cac12f8a408273090c5bd82ad047616fc95580711916190c0cb8b9b02721a5485c91d70d621cc42a9856529622dba0cbd2ab055a08ec6f68a4104a216fc03886390dce3c046398b8d04da2cac12f837b032d04e62df863904862dec09c8b61170a085c90a42ad82720ab430886ef10ba201c00a8331170a090c5bd8b61199e2e6c5a894192b390ab659f92ab0c825124156424385a22e142a2824305a2) (ReplayFast.packedGroup 6 0x19c1708925065236ec6838d4926b1018e08086070c7a01ec34f8303012601e483c80ab0cfe162c04380631aca37346e78dc91afa07a4074806705c21c9c21f843d1a0e1efc6dd4063804a183401c8d350202181c31e807b0d3e0c0c055807900c61f6484f85d9050241a2031c09300f60404303863d0d3e0c0c012860d007234d406280a500f216c42879079171e02ac2c581e900c503164bc8fe70bb20a047ef40a5a14245dc140841b20d617648ad40638c1a34d403b813f0c0e18f434f830300c60b8417182dd1222423c83985d90b9e477c05283810f660daa031c063196a021c33f80c50ea203043f688151026052c28f8565167a19742138c55185e11e420e8715085217ea03dc60d0c0e00e45c78101015601e4049802508c210e434e80a7022e018c03d90f121ee43e40438d3503d2038c7259077110a097c17085d921b649cc9db817324c205f47a9834f1dd5038e87c90b30c2e038a03dc11700c6024c055869d014e009421c80390c0e183403c867f00f6407c8129027010e34d40f482d7050a0a0c3a88fdf1fce20549178e4b201e3fbc37e8b3c80f7045c01284390072181c306807900f645bc69a8285050641a484f922f22920f0474b407b822e018c04980ab0d3a029c012843908c2040430680390c0e2e3c2c581e900f645c416b816921320a0c53c88cf153a29b41f8841d018219449c8416980c6392c8638b071aea1dec39b88e900fa0f04831922f228501ee031858b010e34d4142828302d241ac850922f00f63a5a0b4c2d727ba08740b4414b99ae19442b44117812602ac34e80a7004a10e423080390202181c30680790b1635946e68dcf1b8e36640f482d7010e038c44386171b16392c58a8d7d0bb2019c6dd93450356045a071cc7719ae32ac1f8950c814f038c6b280e71b3100e603c8093014e06bc0a586910d3a00fc01c80e381c603847fc403f807e115c22f9170807f45bc22c917c807302f40d7814b04ba1a7405380630c0e01e4049858b007207e4812909f21ee48bc8a481e107824b5c3ba88e8807302f40d7814b04ba029c2c5809300f21764348869d007200fc012821903d240940f081df225245247bc835b002909760408087010639ec7e4926d289a072416142198d2e086417090f883d3024c31e81e303d207b47ca8f2f289252ba10cc69721b64edc0be8173002a3bac7a983412d4507e62c5809300f202f42ec80a7035e052c348869d0072174405581010c0e183431e82191c96366c4bb8ecb076e005c93681f906be0d541b086b916be4c4c0c44219807e018c84c8fe720ee428404381e305ae4f740b492350eea06ac474926d060a4eec71d403980c645548ac90eb202a456c043845701ce078c16b93dd02d21dd40d588e924da0f04739913d222e00e495486972125052e0d780a700c602f42ec8079012618f433f907904ba0864636869f15f24bd4136915521d6424c80a808705060b4c0f1814b246e39cc153951e84db2be4636803f04da106c879916b20420a0c169808703c648d2136c41b2135086605380bd0bb2181c0128693124a380410c8f232136106c8494219812602f42ec80a712f201e412e81e3043109768ac841b22e9086604980a7017a17644bc80a700c6162c0d780bd065200944928e1700f21a4c10c8169012634fc3a4821d8eea0e4c474421999a631b48ba41af80f2009429740a7804a10e404980ab1aca01e46e681e3017a17646dd8607004a19fc2c58dc7014e021c0d7869d0d2624941948e011b92373c6c58d071a1235f406f82dd043906be03c80ab014e371c05e85d91b7637340498d650c7a19fc2c58d9901ce06bc6e4869f087a4bd423c8d7d0fda019c16980c4835f02f40558dc70126359407387d7035d045e0f1926d022d06be04980ab1aca01e46e681e30bb236ec080858b0b6216b423d854d0c2a045e6838045074a06bc69181171aad07e673191231b4e400c89490bb21b6445c22b81e30561040603c809302010616269873482b70e5c5be413f9426281421389ea8203152c3e340ab80f2024c012863d0c1a181c9a480ab0bb249a498f91b7001a030c70585b108722fa40c281710822040436e837311ba3f6a080c015009301245c740ab8c1a02ac348807923c21ab438780170c7a469c35a801b003a1a749a48025059a380a055c6070c1a02f45c7934900f2024c31e85af1c9a16c483c817b0a1e061405593a7135e477cb1e80c728a6384c4cc89bf03f2269c1249050815701e404985b1030a05c4303860d017a2e3c012863d29f64d242ed86b30d5a1e3482980498092001203cc0790b2e56b203cc1010af200943038f3f0c7a01e410c407ba04e0f048a540798c1a04042bc80930c0e009479f820103fa034c09f8411015601e421c85530d3a0a845c7888f0f2e01ec2a58335080e409c8bb90a11f9e3dec66980e904ba097c47f4101827e162408080ab1f2652d431e8025012601e409f81010c1a181c34f815b0e1a1c1c335888328a21784119c33106ed056e3868553002a0dec5c7815b0df2165c646420988f6087a080c60d020257aa0adcc45185a30842ad8c02820356b42a6802500f2154c00a8731135202f4ad6854d2a3e166409f80ab012615e41db86dd01aa4f64915815b142a0a84080413f8aea02ac11985750aee009431e8f93027e181c705413f8aee))) (q (ReplayFast.packedGroup 6 0x45e2a795df2b65042e5ef8ce3073e30c2080cc6117c502ae2db8f1a814f2ce4053810b02022e1411d8b8901562e0451d8311288e18245c340a79476045c0808b8516962ce4188846b014d045e0808b8516962ce45c386ef1476218c188872b2aad042e59c93650a4e2aca080c0ab0c0e2e02055c5dd167202ac5c48101170e297442d919d02162c94a72864315661f4c00a410b8bba04040558b8714ba21744178b89022e08ec085919f0c861f4c55941178b6e194430d919f051a5182085cab3073632ea055c0ab020304043068b84815704045c28b39170e1afc08580e50dd6217405593652b5a152408b848b16e902ae5c385dd002a29ac0554117956650f42a48b751696045c293823a822f201cacf91a0821704045c28b39156623ec9b2410195662ce45a5846b0202149c9b24101956608ec2db86450c32109c5ba87ff267d038e3688bc0818b1b3432680c481c30c8487a40c5873e2aea055cb25147602a61bd8210814f2ce49b28ab3169602a4a8b959d18e60ec47b2959927a2154c0c9823b16ea0a3405340a9956628ec368867f164a1a2c4228791104618245c0918f2bca091c11d853910fa3bb480640a78c86468a052c31b0a25025e71f966481270b046f6407b9c8e2a8a03cc309061a298202ecef90de63c72023c6f31b29010e1889556807b19344a04037ac1a1a12008c571007a3b9401b8011008e522a008c011007a1b6479280a929490046023803d1b4219cc2b8874d256a1b643348f250a8a506c03c8a3f274614fc29d81fb0d6e035402e8d8f0b7a05043d9969f119a01340be81670c8202f43a78aa10bee438c7a78d9521b63944021948f002101e601e85711dca1b6403c86b722a501e601e85711dca4ad4b18807880bb03ec07f87f2807b017401e8519092101762a2892f00ba00f43f98f250412183a02ec57127e6017401e8715068a3bc435791fd03f64af4a3385450a761fcc1d9900b01f24cda02ec05d007a01ec2a285712836124428a8c83119a066203dc05d0a8a15c4a0d803d012601ec3fe4093892215c42a286af0a7601e603c843680f700f42b88713012e3bc40fd89630ced01e628a8cca80bb35540d08ef1012e15c42a2853f00ba36dc311944880bb38cc3fe40478a8a15c47928519111500f627085710a8a00f49d188590a7616a425184132506060c0c085d50f1100f60128571007a4fcc307403d804a15149fe8545287a15c45438671002a57aa01ccc991eb5009e2c995e4804b18f494180252146224c8518039017a17443038025007a009c1c983970dde217442d882f233a011c198937300ba0944129969728aa54845db405daa6251944d44047804a005401c403d807201e40128037aa2e0052013c039006e009c0128014804f428c01c80bd0bb2009c30380ab00f2024ca8a86dd245e1c3c349869100d20fec2c588ed1ac61e243ec891129da0b4c1ad845b03c62fa4472934509a6226a01bc0390202181c3068017006e27844f889ef140227da01bc60d002e00e405e85d10bb2009c3038079006e1fec4329215243a284201bc03707e20fec4f6899113ce101c90e89e310c620ac1228803138900de01e80371ed500f69518a02806f01a41fd858b0b6e1944951889f113a264c20384050802487425a84ad233e1cc44fc885d10c6121c08581ef105e20ac2b395090c3609143f58811084a08ac4e3871d008e1b8c01b8a0c80730404303860d004a2e3c01c86fb002e00f450989eb13ea281409f83f12a1220c43fb92a2807b009430680390c0e04045c7803d00ba54f403d8c9514f209a45e5407b87e2056c32885b7084e5424aa4807b106a06cc224405d804a18343038027007201e402e407b884e017c46c950880bb2e3c1fd805d080e200c660405d971e0fec2db86510726200c02e40638ca2091488994e4807b04043068c5518ca122c3038b8f0072009463b86510b6e29b43628b53007a2ef412f832d25b900f630680270c0e316c1fd8079100500e601386070c1a00e463f803d18b500e63068607171e009c01284070072330401e8cf6807300e4306801714320e5c5ce40398c1a181c5c78027080e00e401e85f313f900f604992bd0d222fa201cc60d0c0e2e3c2db8027080e04041cb8b7d16c62dc4213848b07e24af42568643244d009e0498079004e00e434e85b10c0e143c20840398072181c080860d015601e4049863d0d3e104410291c7257a00c424f8017262654941bd88cd032100e603c80930d223d147cc402780f200940138439007e1a449ce8c6d089a45d2013c60d0c0e00e45c78101015601e4049802500c61a4c34880a70b6200f40438d3500f623b401387d90f1224440f4817302fa0a0c169825f1a7a5a8c69140278c0e4bd4013966880f71764afb9669162900f604980ab00c61a4c053802508721a4401c86070c1a01e42c590f11b8e407c8b7916b03d2106c0b491552132176414182d320c6233c01e923480c700e408086070c1a01e404980250c7a01ec34f830300c6029407080c503d245bc8ba95972205038684d90990836565c84940c581c603142ec959720c6407c140803d01c2233c91a40e385c23c8c8b8892529f50316062841b087245aa062c43922a9029603181010c0e18f403d869f060602ac03c8093004a19fc2c58d651b9a373c6e38dc91afa07a4a7d959701d2) (q (ReplayFast.packedGroup 6 0x39bc70483ab261605121f1c001256202f21e6c52b0a5d0f0e1f38436876b16dc310434b8106021c1a542bb900e1f940438081076a25a400882ba876b020c04393e10a52123c4ae811712c90aee15d897086cf19d4136c29d04d90d2e47593e111e50aee9f68950815f239c46d80af0575093e0008087010a4fc2057c34b049e250c0008087010a0c4c42e885b105e46741b3894b283a24fc65d839b233e498c057436786262174403834b049e250c000807f0106021c1988c732b323d9449f8b05053624d447b93e1125242b4a37434b91ce236c00080150a4e0e5c44a424f804a093a177c0bd0001093e177831310ba201c12788950106021c06895af12524f84168893486271bbc00042ef91ce093c44a852711b50b6e2aa9195091e1b2c2039594838756742969516800300040e182bb912a093e1cb88e6838700041c7819e815f34e447b40018002241c000838f128d00061a580008017443c80283c121b90006000800b00730e4446d88d68017000446d88e6800300040408087015e0214724829d06ce0e040cd8297001600e48e181c30b0a182482c41c38102021c0428e4906ce0e040cd807f2946071c0e184452729070e04380812d263a1a01cc0af010e020400080851c920d9c1c09065007102be0058527087100e60008081010e0d9c0428e49070239bc0cd829d001601fc2c280391d12528c7c984090386395c71783c1126a155c49c40398102021c0428e49209e16147458e890dfa10344c3400b800201fc0418081010a15240d081d51c2a0a5c10d400185b60f8c05080a3054e02bc0058001017201fc0418087010a567401c82ef08723eb415d82b9056e4b2c7ce86091f6e3e5c8cb8fa504fe093c3c087a507860c4a177c0a10a9224bca5082bb07120ecc06a4039a83e0a7419c8389076a00e216dc60d07c60b6c17783cd081b020c043897b12da256420693f5240a1f8c9988960879b0f8c16d82ef0142028c1e68939071e029a1e6c07f010602141e6941f0c760a7419c944114ea3ebc1c484a11f0a3e3c2c68fb2879b021c20e894d0d422542177c083010e25d44a1898712d650542ab880d10f239d448e947307361c0c67f42db87c6107c16d894312aa261c23482ef07360e7ca39891c85df1524a2080a10146020c0428faf1f860bbc6c4820314910b6e051854900fe036c6c48e1f0a0e154c1e684a32ad210a4491893f05b6252a214c3f3010e0214214895112261b241cf928a88534fd416d87e3269a246220fc54907c6028c0438085127225d44bd841f01b6362428389710a66191ca0e95691066245c43b94e4883f01fc2a084a509460f3220ec083010e02049f682db0fc656244b4440f92860e3c481440d8106021c040898712da259c9f693f7254910264a583f3871e242a1f1c1c91a261be21edc01108710d2e689944885b7021c0408085105a4fb20fcc1f91555095e06d8bf904732ab48ca8193084a4662100c38f16b907e606d8b4883831a0cad2858e833f0e4c44641618d92212208bc1170c764e6428586db092a045c16d823902c2151c47785c72475058608b83cb027b0a7431d86db0f1e18bc1da8e71145607048cc411787b214243cf91bf0db6125408b88b7027a1c440b0942502ca14042fa860d0ced05861ec86db027a1c44aed85090f3e045c45b834b03f2058424a819f239252bc7f0918c827b0f64a1e86f70db618349b782011d3a0f2c24a83d90db614243cf8117116e46fc0b28501011e05e409e8257024a0f6c12385d12bb20cac0b083d90a1218340fc83cb1ce218241f183f28803337c12f8be087e711f4053823b07e611c40cb89b687e726dc0cb91870c8a4a3a1f1c33f0f561cac9e283e31126051c94743e388e211ac318839317f50f6e2848495098a1bdc0d88da518a20df41f18cb083f314248df86db092a07e427f816528490f661ec83cb00290f66902948a87af3f746b6838887ab18fc7c982cc87a30e7c80943cf91a2084448f404986f601221e6c3cf1f350f2e19890fb02b2142c8de43c7988a313474b955e876f1c94659914510a10ea621a8632874b297c4cc820b15210e661cc857b2a2d0e661cc95610c0e27ec1db85d9074a50f41f9855109721aa21d2c39903462e5c7934399876e181c1cc8331076257fa1ccc2771b3633821c6d2c324ad0dde7a680d086d71334028904c86c3375485382832201093626786010aba09321afc5cf0d710d7692e8cf1058d0d5614d8384869f1b2c3678a4c869715fc8324197832e2e321a2d19712fe1e5219ac49d23350cce24a942523521402197c4132c7a51f2194c5c50bea475c316431fa0de0a046ed431b88fa429218ad173230e178c852430b9a8637642698dca8607351c4334301acd6308a16ec6dd2b3a0ec4acc951703fa3a8c388424d8aaa281a10fc21f01aa1c44174869e80fb093403e42c385d642ba158d2cd07090ab676b8daa8557097c5dc42a1932211a44ca426d8b7e394c82588f50dd109a60d082ac84bb4edc6cf42458bfa25da10ec311288d08662039172841311c481d4205872e28c2037c3310dba0ec4884806f017908062e7918c83f3535c0cf93f2812759f404941e983c2196a0d9c5c50b9506be08a88cc831f04e45cc41698dbe14120adc6af16b5023604688a682973d2409fc519134216cc2d68dbf234e063c00d820102bd) (ReplayFast.packedGroup 6 0x449c89d85e305c2196441c8737071a2224574438d8cca16fc87091e1262236b21b7cc9b07ce1994898409d813a0e541ab4359a4564f6425343578b7a1b8419886b906ae0d649b98365854a42b21acc3570166068c1ab86392732544a1abc121013a1bbc42e87f5071e2b2c56695ef159d04863038120854b09442e44121854a027405e86e10b7a10bc198938d0c821ae4377885d0fea1b9c1ab85fd001a0dbc17a835906ca0e1c090819b09e50dbe28d88e086af1b842de842f26e60cc405e82511be64e34320838d07623cd4119836f221247541b1944906ae23821c6c09d017a4ac437085bd085e4dcc1988251271a01c435c86ef10ba1fd433c926906ca0eb468d910923aa0d8c1ab816b02ca181413393b9242d0d961c7839717850a9637085bd06624dcc038842f017a09446f995ab271a19043a782a485eb1e249899654854b55c419883852b324dcc370936b075a18141c6800d06b21e22038c29d00e23e448a842619a52168204ec607027202741c88b3108d653f4518409d8c0e04e404e826116863dc4b028a4484c30a94218826104750a96303836502710986b3e82f5054a16f405e8eff04c110c635e82f5054a181c09c85bd017a1bbc42d919d10c61cacae0944b073610c477f825108763c5c4544431829a2aaa152c2f5054a1264a8742a5814e181c09c809d05ea02f4377886510420a94ab58430854b16f4377886510420bd404e86070272029c1528431abc2029c216c4710b1d0efe05e81c18bae1be204ec3bf0dc202740e080a6813b10b43708431013a21a41b2caab1552111c50d409d8cfe027217ac60705e9056e33686390b7a0cc41d8815b28dd0bd609c836505ea029c37081c18dde219441088630e560ec423881c086cb0bd405386ef10ba1fd42248365077f181c09c436590ca208442d919d10c61cac42e87f5077e2d1c1b295fb04750efe94692b70aba34b41df8b45092606eca2d436596ae2d1c1f88ee885eb0d942229545088a02f417a85d725050bd601281390dde216c8ce885d100e551c17a84e4888b009409c83650dde216c8ce885d100e1fd42228449089a2d1c17a8b48889b1bbc42e87f506ca111422480250272216c8ce8807089a2d5c9338b66889b0bd4af78b5885eb1594ada82f5243e464a224cb7316ca57bc5aa44458a8a50f221dca8f088a159421d8a36888b28e421dc21d197608ea219c31116850d9601286ef06ca0ec4a8a85530476004442e880708660276008809c886721a4af495471e3222621b2c0110dc20d9478944319e2600441b2c66d1cb207141b29150885f094c05e442d819e10b49f480a6885b0e44067842d0dd61b0415f8b34885b1b74431872b163a1a12000c00126a510a600096a284fb000413e441f8002119a20ec0011141103e0008696881b0004929425b8002096a204c00117b90fce000872687c7000439043c980022a6a1e2c00113750ed600087188183000406043ab80021d2a1aec0010ea10d2e000923880f71c34058407980f601e456e83111459036e22d80da81bb03748e2431388e22f620e1c0252b5a070c16e4085810a2e3a17fc97706b90bbe36a849f0a01009e01392fc83fb155c2b28bce83ef1b44794418583f607f483240e183ee15e437985b0816b067cb2c89a10c12104470e80b5223e06140ae80e1143e54b4580839516ed03860cf818502ba268428c860917ae101c0704185934221a417f89a12cb214643048e1d0626061451c82ef16ed0c4e52a8c2704be101c84e42ef880e097c1889076816b1824208819f06422a0c4348eab016a2d9c1cb89f8816b59644d08519016a596470e82ef080e4274189917308d62992189c25f05ff4c6c5d240b5816a3faa177cb77072e280a15dc6f31b9509ce12f86f3000909c65458c2a849f539c11d4239804a068a107cb8f151a0dec1088bda833f53cc5bd41858c8251249d7409d802a1b7481483b1066256749e882332336027462b415dab42289456841458b7e50fc3e74047808e367a06dc0db08be11448bb40dba2ea114c8be40b99c8a1d641579042812b00040ef8105178e2a6c3af92610e7e1de404a82ff041d02de0ef858d0309020633f8080815f1b4450b40878dba1abca338e04810b2f441088a8481031b44361407f872e282a01cc19d02b9002673e912680030004a2c8039010201fc4038009015e000404280a7033e481406d88f1047223ca042c4bd0011020e049869480ff00e417780af071e201c004807f05820d2a004c009172602ba004c001001251dc4184009801202bc041824f07e5020e04188f70c0e103a041c087010a3712004c001002a0ec400488f7062621744178001015e0214041839107920aec46f40838106021c0428dc51305020e0008015004a54549e883992162190c7b68893010e02141da406f853642b2004c001002a0ec4000801506620c4c42e8009015e0e3c4038f7f00de0004057834b11560044b028471014d02061c780ae80df000400a8083010e257c48193e1072e25ac76688a28013000400a807f00120544a3780bd0932168401cc039015d002600080151efe1b7403f91d504e209cc00484970a8e4594a3884c7078a2db46ef806e8013000400a86dd06e256ac0578087010a00248678e172186060c8068ff1078242d2004c6fb000200541a08009016e02e4043808107c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c5c7822d21220f1c6ee83a10746195c1f18d44814b00a418e821e81370da43dc839713ca36044f640298c0e01242ec8251241a215410085d104a618340128615014a032c04d843906de0ebc198802904665a5c111c3e90b4102963208049241a185405292690c0e1764128885504021834129802504460bc41bd8015077600141eb837502460ad411ecd611fea0a0c11e42f18c8201249068615014a4dcc06a429783861bba10fc6410d3e002e303920d04020094b37868d00161542100c0490a4e024c3e98ee72cfe3d2c3338615018e17fa0e6c3ad14610726596825f1485048e09183a48387216c8ce885d105e4a3ca2a946511250126306804903860e6400b40498c1a0dec0244123971e040412f8baf0416272a024c641004a181c9938049135e012405e860d0c0e00943208123000a04040e688d1039256bc00b82cd05fa0c743b08e2707a9072601280bd0c1a181c0248005020207240e6c005171e097c3ef8bbd08d20ab20e4c0bd0c1a3d0a091c049017a18343038025000a040409195af002e0284ad691df286e07340e785491936061c822847f1cf2395414096891a6a44b2091c05727aa2454b38948f23520e9468b40498c1a02f4a4580490c0e183405e8b8f21aa09e46bd85c106f60f3c35680250c82005c05095ad014607240e78f9b024611fc10f40498c8243540cc82cd0d3a35ec2e0860704f202f430684370091070e05e860d2915002e306920d0ec2181c32080251e7e088c100801506f61dcc5c7800523b24d6c17881c319aa0eec11e825f175e2ef45f68427001508f652f8d3500150806320935b0c0e0cc434a866283870bc433e4147940a0b6c4fe413d98360e3c5b540e3a192038c09e814710d203920a3c3312b3a217437788430106181c3048cab18aa32bc6d98534827b0cc4a39839b2b3a038c4398083007a4834651962f1a960802071c33101064dcc417813d01c6070c146829b052e051cace90c91c3e1234558830f2ad20464a088025047a154c6548cad194252cc655430f8a921abc6f88b191ab508f601285231946109430e4147828e038a0e1c0e306620e2c0a3c1a12191038e1988641028e006c12980e32d360e2c16580a30351038e0a38253017a04f440383310106070c352823d2b3a038c0c98c551956468464a423d8662020c01e90c9241a21a41c793e683870a341988083105e070c01e40e38732038a0a3d373028e3fcc2da8331010620bc01e90c9033a0e2c14681c3871e2d1411d8ee316b1051e09e833101064dcc01e81470dde02f41289697047a1b74acc83b103862f9211ec85b233a20bc11e838f16ba51945b2423d995a321411e8c90828f051c36b829e828f04f4417880706624dcc01e838f0d72121c5a28b5d047636f42db8df316b23f2c8d0413d80e204843048b6282430e3c01e4071854a16f41989373024210bcb4b403d925604f401e8c0d1c0e01c460985bd024202f4217825106622292038c03d0c12303201ed5e9086a304401e864507cd00f6af4813d066200f460986d706a2305421a8c11061e352c439887510ee20bc411872b00e2303c0a393f880e316fc038414785f6190401e8c1306a2305436284350bba304430885b723ce19d414682c914a21fac2f2814705060fec23093491b621bcc6ed430f827a0cc41cd893b181e0cdc16a830e866f10d4608813d06620d449fc8c14861f04f41a0843518220d4460a8331073624ec60785b7070a0a3430d883310ee4fbc0f783a70f7620bc42189270d0609ae075845106b900f61a88c15027a0d0421a8c11124e1bbc8cf886307361cac198803d159a24ec1c28337181d00f6a5981ef007a56c416a830f08a209aa1a8c35118261afc1a8844518250d462ee813d086a58541a84445886a30446648447027a10d46088c73160a303a1a8c0e3159909ae9df835c827b2e842228c0d0d9a10d46088bf508d604f460a945d0aa609ac07282090aae301c6048d19139e0e5c599426b888a30345d0826b04be2942135cbf5088a303421a8c11027a3054215884510461ec45d086cd08d651742a9864d0862304c13585e70bd6301c35383fb0a1a524c1a8413d886a30445fa846b0862304c2228c0d17422ccc5288e1d04be0e541088acd0de61124434844d257604f46038411080e2b8c58a85d91279115e9f98e1b0d8e3a9209ec011027a4a4a226c431182611342ba8dff257911362228c0d180e10447274449886a30442228c0d16662e845288395159a039401383e787ce303a223d601159911163048c13086310c400a44358c1a10d45d08a510c0e3034609837b002a2ffc1084435886a0e660128399038510d67038025182a039421a85530aae302422282531666362430944458c1a02f4609443b905e467491844358c1a304c60a86070e6221bc3218af117a910c6af483e78a4e4322042c37b01090eb69918b1a871b078416a81e90ef6030217eca79150a29b4b4482fd0bd10dbe00a80488473002411c42e189324c62004c00905c235c479342e18012326c1f38f750b7e35ec957956b086900262df82e11af618dc3d1836f00110b8664d83e70cca44c464d83e712a60026004860d004a146a004c94f0cca18341bd8f750c0e465c0028c9b24360b840048b8e85c33dd4303894f232e326c90d86650b7e1844373863d0cfe1bec1bd8efb000a) (q (ReplayFast.packedGroup 6 0x47e20aec15d04e106fe0df8397278d06fe9d789b480df0cc436e959900de1ae20ded25d2be506de5e393c91a21069e391838f062d061e23483f1030e12d43fc87f50fd2206c0de418788d206ec0df96672856112a0add10d0bb2442c20a841722224c7c6d1414786221a1a091c52704d9040e93d828e82030a9c05440e38626029a065d61b013902a6004811706ae183a03fc393040900260548009034601fc00480e3002a032c5e040e387320052067c20b1319002637380090c1e032e05780cb0cda1f4ca8940cb8152005403881a2815f02bc00a8eb72cfa02f491593d9019615240d091db0e163e6a065c0af1d6e1b9c1bd801517fe00140e28a7d2376097c50f40af815e5664054905b1eca31ccace8331076201fc2df9665017a056c6cd95ff06b102be06580af00e2315a065c0af01520b441d882dd1efe22c2057c1a3015302a443480af002a3f8c05440af804a0044377885d0fea201c15f83b12a2e56742a98193015e032c0678525240e122c64340cf857e0ec4ace95170aa60044377885d0fea201c0c980af01960094ac740cb80fe1c4432181930dde218c395885d100e00441c8868511761494ad040af815e2bbc57b95ef15c102be57685248153544c0548c73004a02a4008807f076222dc38886770bee08ca054c0151e022ffc05480151e022ffc373837b000a0d340e640a9871e1b9c1bd9351072e4a3c108898e81035124a89407f810201fc31c944901021ac4041951281031b7400a80810da201fc012818f2b461b44012818f10d202ba040c0a900fe1b44040823b162221a4a4040818da201fc00880a90db6322436c8b8f0dba1aec0408b2d16fa2d4c7218a42810316dc0088081159221a48e640a98da20a9caf54087880e415a03fc07f010e1b74218408f871e3b7a043c6bb00fe023c376885d0fea1b7436d86b101524804043812b01c600541ca838f0196048a043c6bb0dda1b7400a86db014e033c04340a98d7601fc04786ed0dba1b6c0548101014d021e36e801516620e440438aaa820300540678b3117560e440fc40cf90ca20846968f8b03c611bc431872b10ba1fd43f2853519da190c90882d701ce1e0c72c88e3166a10941d5945b27da033c6eb40a980fe1aec04786ed10b61eb442e88070fea1b7400a86db0d6202a4257812b01c60e3c1ca833b020604049058edf0247020c569410397f6273412b8aca82030e3c4868edf174d038eafc838f17ee24b476f40a9817a091c2449221095657e41c78ee917ed023e36e807f002a1b6c054808f0912002494440a98dba00540048138811f01fc047838f0dba1b6c6a687f5095e04ac36e8015001230ac6aa89da811f1b7400a86db0da21aec00480bd031e091c9108397071e30d40658c1e810f1ab4358808680ff1b4403f8b630db61b445b880a70db22e3c2af8b52810f24ec3848c8a81030cb4414884f1062209c7dc95e5110d01fe04086d100fe32bc36880292acd01fe36886d9171e1b7436d86bb0d6201fc3128bf1198a0cb4244808719e616dc414884f109a20c43d787fb23fe12bc1cd9271070a35541468cdb1dc631ea043c6d10dba2fc431286d9171e2ffc05440098052002203fc6dd0da200a400480d1239a00a400480d10da21b6436d82fd00521b443568307010e038c03f40878c7a1ab43d986d10db600a428d80090786021c36886d9171e1b74357837b0422062c818808e81c71b4436c8b8f0db632248f7832d072e28142aa932d028e16dc2128c9b142502e6756820c80d7391405c806b1ca1032e4648aad26e2523205fd349236e3cda052d2af0751026e12686011b0227fa042c1ed07910126b2c8ce719c602ac6374029804a1904303860d009217442ec820100160e64a51897706f6005400280290ffe0f349ad8123010a146c80491e523a20dba042d05d1c6a0dfc39740298c1a080400583990092181c4bb837b002a2e3c00281c900520f3c0128101294617642e8825104a61904107809b010a045c94386db0aa23e4c7f696270872572c06a80a105920dbc1be86910e21026e2db809b065a34aa04dcbbd084e0b6a014ca9d04222fb2005c025009208040058029066217449b9825304a25a5c04d8df3017e012412982511be217643038543034e088a04dc0bf0a5d00a630380490bb20944906885504021834012837b002a00140918029263e4d24675836f200e4004a1f8fb4805318340248201002a181c2ec8251241a21541bd8005004a048c04d82bd23a23fd40148d60813718341bd8607004a026c8f2836f287e1e2204dc60d002a181c5c7837b000a0f3c01281231ac200a41db8ff480530a0c7a1400b8c0e01242ec8251241a2154100860d04a6009401480c9018e0c7421c800b06f600541dd800507ae048c15c836f263e49ac11e400b8052031c06480c3241a01242e882530662002c04d82b923a24d240ec838b2a1652bc8cd80310a42061a04dc00b0052181c02485d10186094c12883312d2e10441008439004a464418e85d9241a183432082c90702029406580e30aa24d3c04d918522ce10548bc40cb809209442ec90ad05c237ea052c33104a2146c85682e11bf20982005c0290c0e01242e880c304a60944198969708220d040129191063a035c063800b0bb2483442a860d040251cca5786610352040c052931f24d64d3c77e8551036e) (ReplayFast.packedGroup 6 0x3ac064815b1106120442f415b99a20044368888b0af222dc075cf892986035206ec0bb27e5032e95e8411238a17f49eb92d50395005e00b860d26da032c29392ee81974bbc5fb8c1f019630642378c1d002e182409e85b725fa191474288430c32009c41784250c360a3413440cb90d24db200bcb3525d20374431872b184224c45fb80cb0a9e04ec06c8017184602f40ed95af183e11ac345806f1445005e37d8c210196036406e88630e56005c04e8c1f085604f2065cb35184200246118395159e032c52940dd8dde3082065cb3518420e5c4e880290a4e307c60e80150efe027409e409b946a2ccc188828a806b02f401a8ceb017a176406c803502b61bbc432882110c61f5404d80bd001a00148db86e70316032c0b8816321c2402488e8efb24d20b4c07584152692183c06391271cd217e42fa929b088637bc9d28d11054e069c3a240cb81b200d40ad86ef10ca2084431872b10ba1ea404d80bd001a0014033824701964704092819f29de0e3c1cb80dd01c9032e05e803524d2035c373809b0c1e4d2406c815b0dde218c3ea88651042062c230882b10ba003400291b7009e091c0bd851b099e032c0e281d9082a113c8008f5d21b204140ef819083b3436c8018f5f1cc60b4c08281df0792119439a41c581861744b53840b046e3b02065c7a900122a5c0cf833f07f6137c065418b80e610841fd877102e205ec0c5931f152d062e092800d000a46dc0c5851b099e4c7c80390df1ec2039c169810503be0f249a4845b1cce163c39a415b817a176498f815a83230b4c1e4415b825a05ec0b880bd0302162c00691b701b200240c88a9724d24d2406b964102b6071486c90db082a437a0e2c1c5200e3d846b483c1193907160028067038a105422790011eba0d1c1e241c5a22e400c7af8e6324fe595a0c8c12d0a1e02e400a412d8b1602f4006800500ce46dc06c800901361b9c87085d924d24c7c169911d269233ac30780d7226639a48048443082a449c2fa913b1bde114c63e87e707e500d606c80bd048e071401a8dad0bb234bc0968191024a07620c8d1af03210766377885d033e0482096c0bd0bb236b4697809b08f903765e4841f176500d606c80350241032e353832b065a1e845e48bcd202e2f1201ac0bd002a026c06c80090bb2071401a80cb0f120bd423e40cb8652051201ac09b017a0e5c00a824701b20024377885d033e04b406e85d9024a218c39580350036094c02a832103b2032c2b5850f00f24aac97086311ad61a0a0ecd2b308fa143c2d48db881bb17640198225046a08dc128832101ba1e246c38921289a0a4c7304035817a005404d85d90dde219441088630e560e5c0ec80b90a1e138c01a838f13b627544e68891083d076600a967d013616fc3c4878b08fa378c62e41c988fa1e220e2c5d70179070623583f124ce57bc0de8d8d21ad06fe10b8026837b0fc4117419f85da488206cc19f017a03640278015236e4d246f08254833f005405e82350b8600cc31c8e37075202f404d82370dce125c2f6860e81b302f42ec80d88307038c1cb815d8c6227a450440d9817a03642a581c081b3026c373847d002a18e4065850b04ce313c194860e81971b9c00a837b0f1202e656284108137026c004800b0dce088204dc63d0dce00a411c80170c0e00542df80bd245617648e3809b248e20ec957823707524594627850b0dc9026ea8f85d9245616fc30382390c7a009471883a9255e013c05c82670f12060c28586f90dca160425b87d92cca33f404d40b98d223672057c30506222b9a054c1a1004d020e31c87730379009e04180a90c1a30ac06c8ba5037e009c6128fc510be02bc304855308c21b24a2e8c26804f162c054860d08fa02a4041860d185611c406c8ba50172144452a8609184e009c12f8c2917fe429205cc08301521834615847102ba03645d28c170196309c10484072cb21b4420880b9293a29520aec0830152183461580d9037e481428b84db0276305c304832f08fa2dfc10c8c2681b302a41bc8e95010602a44d08c250c1a30ac0658c27037e305c104901d2cb1020e065838f16ee020c06c965881070e3c054860d16f6020c591839f108e28e206cc38f01b22d9c5bb840702ba02a40418b23082228e470e825f213905761c780d916ce02a40418b230a32145c0538b59048659643688a3901962ddc05c827281b30e3c054860d16f6020c0df815d2cb258cc05384711646144451c860906222ddc70e80d904be08ec83e90a50b7e18e468f415d871e02a43068b7b01062c8c1cf8a39108e18245bb4083815218341c7808316ee032e30480a881070e3c5bd808314720c4419886450d0a210c41791e7051a032cacc965881970c4432293f881070cc41c78b7b015228e4188823b06f22684053847108fa437c0418320816b191c11d40afacb202a40df9633016902a60df80a901965964a7495af015d032e0df86fb002e02a60e2824f0152032c0cf40a9a9d2057415381c5002a02a4b2c40cb82ba53a40df80bd04a60944320936f038a0054377885b233a218c395885d105e0d0435e94472b82512cade839b03920874198946506c6032c54441c985aa07bc49983a70f7609aa0aed5472b1e07140e4965902ba53a400a8b031c224fa41ca8b0115fe0afc04e41c9838a563ca748b0302ba511a0e2c1bf0a4e))) (q (ReplayFast.packedGroup 6 0x20c30385c50bb200dc096933b1a3e5a6201bc0150c7202f402586070dce0dec2ec80d90dde218c3c9885d0fea1f9401a818f0012091c2ee86110a1e02e45ca82f500e6026c14581c106222cc2012c0292c99006e29a95fb2c15005600a80250052068a00ac01b004a012c01c8043006e0054038945511261dfc9474037844e1ffc01380150dde218c3958049014e08ec9f380710662333c219803680931ffc00a86ef071e00f401381ab00e20cc40248ccf00fe30ca024c6ef10ca2084431872b10ba20bc024808d1292107a03fc85b233a21744178ccf28ca30c2021c03900360054377885b233a21744178139071e01c41988c928073068c012c0250a8a50f403f4025802a009c02180250036012c37386ef10ba20bc01c809d011a023c0c7823b17de2e42047c0270dde2174417838f189631045f78c46811b31e463e8c751c220c446024039817a01fc1298251008600e400d945480733a6c1989255026600e203fc07f0a9a0efa03fc043003626a2037c5d10dce183c75d922b161a0272021c043002a01bc90a801b0662070c038c00700e101be434804380de4854431872b009601fc021821d029a2b2a021d21510c61cac0258ae500862b5a03fd5e7157d01be01292aa80370054004806f022e027400d80bc80df544c00a800906620ec4ab08387033a3fdc0378558803709441989561012237f400d404b943e01fc293804b1336002463980d880ff012c3738029011a036403f8101153d01fe04680d90dde218c395800700521894025807f0dce4bf40808a98811b00a4312804b00fe002452288d3072e1bbc0478a6e809701fc025855d011a027c04980290c4a025c238821314ee2a041e580d88097023404f8093242a216c8ce80290c4a025c37d87312b82012c53b800701b1027e04686bd00fe009c2ab80290f6a189204bc08d0c8201fc90a80970b7e024c0df4097813e01fc90a88651042218c395808d0052189405f88c50476025c53440bf8d7a01fc90a885b233a023401486250c9e218c39582a72bf65704ade944b288e22d42b18477077a0b541a5409f817a01fc90a88630e5602341cb809f115a28cc01382c1005208ecafd8624813f4854432882110ba201c3fa8e18811b01fc04f921510ba216c43287f5100e4674410808d004e155c95192c51d424de4872949b286621bc3b181e708b210f417180e9116a0302046c0bd250202344c5409f817a4a0405f898d011a027c013408d8a92068404640bfa502027c0138177017a1bec03f858b01b2125c82083310dc60464942409f80fe485443288210b16155c21190e52afa189415095af14c5025e1c7841e80ff01fc27691eb0a9a50f450f408d8e164d02043d1e90009020668c802680c335448bf40498962012201fd39d08aa00fa02ad4a5004d006e03785d326e61b7403783b1026e08ca008c6410662094414d8d852b7d001e9b9833106ca51ba001c519000e000c2ea8080800f0044013808d2702000c04b91fb0d22006c0038f9904ba288c247805513421dcc53986430c1206641a78677019a018450d8a1d1452289c1968086811b02340018fc52a25023604b91bf271e015400d808d1342000c00886d10af215d42cc83b301d6287c53982752b223cac865951280c3006c12e8055237e1b4404f80f30322222c7908061017e43141549060817f02fc20b90c50552419a05fcd730552364204fc25d013e35cc1598d0c813f477420b8f0320cd023601592450119025e00d91bf01c2037442f82670aea027c7cc802d006247ec065811d076637aa00dd1bf02fe46fc04b91a702f24d2400d80bf03a2000ca8940bf80220614a29871a812f000c873808080ab46fc00186d127b248ac2ec8055012e0374133857502fe48249d2405580aa000c8df860d064217642eb860924564f6400886d1263e471c12e9451235a46bca248713256606a43d192a91a16062449e835b017e349c31240bf817e0c1418489da817f268c4cf405580061764304922b27b23aec02a93491f3608dc0fb932504cd000e00180bf01864fca05fc003017e030e2cc943c817f000c3688713271e1a4430492b308ad000e28c80970005027e2ba91c4812f182406e85750821000e28c800304ce176404f4003813e14648df86d10b1600340bf931f0b6616c4873854d0a9615d4459860d0c1217442ec8411236e49a405f8af5134205bc06480d7241e378404b870d07b6000c0618b6900ce058c669819522be39dc8778fc71ede45a421f81e504f9065620a81951cfe408c92581df0eb5058e18a90ff132e283a061cedb1a0227144c8825f13cd027e28c809f033e03c407f80fb01ee031c06182c3118235bc87385750596069c20893d702c5069e2d9854b04ce477c641811d0311067e04f82c30c1a0c9a0add1b504cd0186008857900c104568828016813f55cc28c91bf02b61bdc1638cd1032203840cf8519237e33440ad819101c2152c2a688b30c120044077809f0b6215d408a81a709f233440ad854d0a9622cc28c8609237e0644077809f022a06220d3c1c5031104562d88575237e22cc368969f022a069a0e2c5b10aea46fc368811b034f4e3489f419f81aa383cb0341918a9a22cc36885a701e618ac2cc871327e64c741dc806c82c71b4413380dd0bea17bc2fe857523f64b541be86b882b71464668888b0af2) (q (ReplayFast.packedGroup 6 0x1bc41af404da89e0134029c80f000d013626284c928fe013406580070dea1b5c36986b10106025c8df805324d2031cb208135268e0e1a065c0070992020c0bc82670c121042026c04d0d5a3412029c41104cd013600384c901061bd40bc8267009a472c557404d8d6a341200fd0fd0a96007c04183f7099201348e2805280b325f48c2405380b601640298267207e1a7423e40c3817a0a5205fc407224902f606985868173163c35194a6800f001c05c40a58406037204dc09b1aa610648948fbd0a3e448a004c427001102860548026813f07c49a340838106481405c408f814e26b41e889aa811339fc20c8d0c8107182424a86d50a12020cad9822907ea44540b28e988107125463586d50a121bdc04183f707ea1764261833302a6544c0d882411f35020e28486d5244a046404b860d0a9611f424a8c6b099e3a74092816509fe14048de8323238e50fc68286b9048e48ac1959199022e037406383490112020c0714089810608eca4184270eca189c7708fd081070cfc3d5872b247a4f145d593ab2bf6224a03fd11b1b56105c8924029823a16b2003c0070179002e04492f6800f149c014800b000e056403f822701d6002c0b4808f0196109c05f83f1001204dc2ab808280ff056400380290a4e023c0058169019a0e3c03f846b026e30e41f880ca811b0e2c1c4820328c500261f8938927ee49f2003c1590186545c1bd80070c82002404682cc801319040ac80c3000e002429380b5005204bca2480a1090603540cd80bf0137048c896408d8c8200a40ac8527016a5124005808f1afe03841c78427013e3cc40524009a892032482d83b3058e0ac417586b10e2d001e0ac8641289200a4293808f0016001c82d9571016a0232003c25304a200a40ac80c3025e1904a24800b0a4e023c05a80090b7a1b6404683312b3a0ec400394d52d2e06741b18fff272e11f405f851b25e6099c9759132811b0dec1c7809b014a109c04f846f08fa44b2004c25102b2030c00580d904ee545c1bd800904220e3c046412f8c824dba061c0290c8204bc1f585532892002c293808f044e05a421380cd01964e2440580c30fd220da097c527011e05dc21390d5016a1904a248029025e022405180a1090602fc8ae83f101963df4ac2412f82ee149c05a8641289200a4097816282ef002c0b4c38f013504be86a8641289200a49b7837b02d20cc4ace90b119b20674097871e82d30dec1d890b111621c7a0b1c47d1cc9056604e943c829b3c4478484151e3d04e61f783b50e7904de93e8d152b79048e89a851f1f7d047628e858881d3147425340dd8a3a161205ac51d0871009e29e8026815f150c01340ab8ade009a04ec549004d025e2a38026812715140134091893a009a040cd2509dd01c631c812280230a94008406f871e0d32024c1331c3500d613f9618803704cc907400180ca0002005c641006a04cc0c7809d026e023c237800b07b202bc05c95c701b9002e0058097026e023c04880490fea0e4c00d806f2bda559401340498266063c04b804910863d9a01ac0a72892047200dc0af2bde0242005c071013a002c0c7801b0b7a04dc04780350102024c1988007012202ac0138ab1015e0be4af740ab884e3d5c68a81bc81031b2409b808f0b7a063c04e8641016a11ac7ab87bd23da210c420839b0aa61f948ce80ab014e11f409c855d0102009c057806f0dbe03a466c918d030e0242074c6df0b7a094c12885d9053237c4018840b02d25374074817108da1e22055d28328a2009c04883f124f9006e06c809d0c8201c433f864d0246023c024801b014e4a0ca2880270156024200dc0d90b6e01c432685b90036024c421843b108102ae2db86c50156109c24588312a9250c491f4139823a04e4047809d08de323c0489205015e4934761941682732c4c04e41378a4e02e2040cb290dfe02bc2a98557010104ce3068029017904b680186f3204504760378393012d04660ba816b0665040619c8ac081c3038404d40eb871e01fa074c4950a165372070c38f0139037601384972c49023e5c9808e80130024b2840d980122e3a066c0091fa5032e004829e8187002461f40bf80121f4205ec0092bd502e6004948a816b002448440af80122dc2052c009186d027e0048c48813b00245a9409b8012300a04bc0091681024e0048b2c812300245b1408f80123112046c009175d020e0048ce880ff0024626407180122e72037c009137d01260048a42806b00245ce80b5031d009624b8026802b0cc435c4009802a009402480090a9e510c01a964c8097497413c826510f50126012803518a50096a8980350049010e073838c806f00dc587831115a900de1828309187900d600a85c52cfa18e43038035013a292c01b80bd008654dcaa18ab126ce16841d48ec5046a4abc41d804f02b2143c13393050311010e1988034806f005401a809d0b8a00dc1988ab0806f02f401b804f04a6176400a8639006a027430385c5004e3b14abb847d0dde21743fa80150096002419088ed15e601e49338217015e2fea01bc0bd002a18e401a86070b8a01c401b806f014900de91580bc806b181c00a804b0dce020c05e80d9006e1bbc43188650faa20841bd8035014e063c2388595040e17640c5847d0bb21e24abd85f50ad6008c71b40398be23c7201bc6e706f6012c00a8639017a) (ReplayFast.packedGroup 6 0x2cfc00385111f020d1cade90a517fe08ea031c00700fa1b5403180390b1e154c2ab80910a2213fa03ec00700c6008409b961300fa2c6c00b855d249a12242c7881d1002339426c83431052177c3048b3a80fb001cb098063004204dc1cf8b210aba163c40e880119ca101c3048b2680cf388c1bb40218042001c03f86f3229900e603f816b0072008403e8063010e04dc2c5806700aa1bec03f817302de4614815923309ee0fac133408780fe05cc8a640678aae015201cc02100fa018c03f907b02de00e4033807f02e605ac81681bb1e39019e4d689ab0d920e7ca5340398ac2158c2a9858b00fe05ac0b9808f2026019c052808701e200e2043c6fd0ec2461a033c6fd000e15742ab85532c8a461c36a80911e0a13ea010c07d00c61bec03f839b00420d6c0ff88812c720bcc0b5808720f6019c0b9816f0142028c2b18561014a20144c640a5814a082c4028a30814b3fec7638fe91ace04a420740a3a05e0d840678a30814301fc0b7817328ce154c27b826707d602e2033c07f0df60d6cb20816b11020bdc17982cf03fe383cb1c81430736019c07580a10aa62af4195872902de2c6c5178109135502860038091004e02bc37b899d0716180c21b40678b161bec2ab80dd1fae40bc78f9101214e434c8c481dd01ce06b498a810700ce08ac3b787630caa0302043c07f00421bec1ad964102d6220417981ff1c1e58e40a1839b00fa018c2c5816f010e02941c581d30d6e0cac04e80a101ba1ca405140a58b161bec0c980a90aae4a4406e80a386c228ba043c07f00421bec1ad81ff02de05cc44082f32c72201451a4021800e018c03e8021010e028c03f837907362c7c46180a88147001c0fd86fb0702064c1cd858b00fe1f041bc83bb01520b3c1798557014a4a4478f8f83214e434c58d8149072208ac081875e810f00841cd807d00c61f04003837f03f6162c37d807f06f259041dd963919f60b3c17b96450daa144419a90ff1f0240b478e91870d72039c0ef810503660f2432a823a80430e6c03e806300421f04003858b0df601fc1bc964119f60e6c0438393135626cc2888fd51dc237d43948f83065648641c54087800e005c4d685110f924d240c4402183560e6c03e80630b161bec03f80210aae02947c18fd70f823b82010c0070df60de4010858b013a3d440eb81d3104a2af435b8027010e02c408780a315f902c600380b104064c2436a80910a020f7c6bb41098416045203ec007028e1bec03f83792c8205d40bc817d02ca0e6c09280630f82054c7c08dd3205a077c0848fd506fe044c1c081fb0152343c466969f21a258e4179906d1d1a0abc87f807d2149042646a810d0211054e84b8b1f026e230a0a3c007024a018c03f837902fa05e40b28175028e04dc0a78dd31f02425c0a98b1b068e429492e8157070a1adc35881af1a8241b414290fe82af02a41c44153a05a162c1cf83c1041643fc4d580a9013a0e240ea905b056e4ab20a7cf8d1461051e03f817d229904567f48d6705063fea031c00700fe018c05340ab800e01fc031c379000e217c08a80ab000e3a3c364839300de263411d8147278a182c031928e822b001c42f8e8f000e0e7c055c609000e146459d80ab022a005a055c00700fe217c0558819039a26b483d834516620fc484a8c8323be3b649a381b51f4d04de01e839f163d04562088218817f4bcc8f1823f04dd021e058802680ff001c04391330a22034c20880bf0bb201fa05fc0072266144405f80d308224494306800500ce05c40bd9349030204dc7b08ef91cce055c80390df020a01040ef82d3029e04541fe83ff04b5053e003913302e23d840c0900702f63be49a48e67010e013c05f851101a600141128255054e4f2c1318259029e04f208ac40d0806000205fc0872266034c003800d0a2210444d84087800e183408a808721be04dc15680bf000904de19082a7269204dc73340bf800e1824306808721be0c8432082e71c964042043c007010e0454304860d20aa09fc1428163000a36ac01b84f5017d021e00381150c1a4154899851102b22dbc1248afb02c6437c0a9808682c7001c08a860920aa0bec13f8285000a36ac7258a70810f001c0ac91330a22183482a811516de092457d86410c1204f428b90df0c3e104489b91250bc636f40434159800e44cc08a86090a2204f400b860d0622437c0a9861f226e19145c94153800e18341908641022a182489985170b7e066444493a9055a0014afb8276822b001c8998511022a001c304814fa372001c8998511080e10448924137a26605c40bd8181117e48b47b08ef9200e0ba46b493ca826b14440034127aa7e11f404181352466049a09ac135010646140938555060104d6238940a824f049ca2a412f9f760d52093c007004a31aa091c0070c12183472c866f0cf5046e00f80832c7a0f8208ccb4d08d62e32055c0071e92143436a8093012202ac49b4117872600f2050c5530aae027405040eb82360e2a070cd1d08323bda06cc47114cd034e3048006819b04f45e78cb9197a1cb453f40cb97620c445f94097a89211f200fc0070c1a007a026c4152309007e00386f7012e4dbc347854f0a96020c065804d003e130c2ec818d135e049c4a2814f03e5032e37b86b30936126425d85a10bb5025e2a79512803f1bdc00f804d26de0fd47dd804d000e)))) (q (q (ReplayFast.packedGroup 6 0x3c0bf801381ea02847fe92692805003e00785ab0126153406985b10006004c09b802904ce00748ef81f5013e2af2014c0e7026e104c0188ccb03e5007613391df013e0e1a009c0b9001e034c794800f0b56024c2d8826723be173c05c86b907ba092c074400f8b56153406985b100061ac4050897f003a05fc4e9800f03ea0d4cb1c8a7300c1003e2d585b1003a1ac4050817f04ce024c00980bb003a00fc2d5854d0d6216c4050816b01a625fc049826700b2274c6cb91df122a027c00783e522fd003e04480df001e10647bb909d2afe419a007c14f1b06376c6a1830b0bc6003a00ec6b10d6e16c4050816b09fe034c2084001800200cc01c4001abee000400e815a800304cc03a802901f200ec017902d005600a407c805f00ca00bc02e804500820074063803b00d2089400081b9229a33e47c0829321a208d41c0906d1faa4ca43cc4045805203e401780ed1d1900be063802900d20114015c0c7007600a407c802f006600740158fbb00ce471c8e293870102472c08380912c8204bc04c4069805e057c057816f0141019601780c7007600a407c8033003a00ac7dd8067028201e4b208042808b01a404d802f018e00ec01480f9006600740158fbb00ce03b407b80d7044a029404b964100f201ec20a8f771cfe3c3c032804508860414688813910fd01ee7b78e7722ae43bc03281df089e3c1c0828041037202dc04a9167099e0ffc03d840d05ae45a2052c05f2bed026e02f803b20461054afb901880d300bc00e80290736031c01d80f9006600ac7dd8067008604bca894067800616cca298abc808700cc015801d00cd00d601a8ea71c1a3ddc0528f58806b019401a907d1db6390404d909c806b078416f8347006a39fc7878ef308c610a201ac34705be078420a844f015a107420484290bb249042038ecf006a3bba000c02901f2017400e803b037200048b98cf9080601a40214001808206e40f0802901ee03e411280ef2bee3e04b048105000249841f6877903d243b2077c1b71f0102b68b08f0722ae43bc80c8e77014b01a404dc44f0372010a04bd147229a10548a0408f807a04ac4eb407982f2043a02fc05f0276017c092802901f200ec00f85b30306006a02fc01f1f9a1332014c0290c72023c02f4029826600cc015801d012e017c00f80831f76034c01d80c7019219dc067807906ee0e1c01480a880f30074015802f1fe6025c06980c90cee033c019812f00be007c04180ef1f7600ec06380790052009435c80b90291025e099805f01a6026cb208011012d026e04180c7014a000c024949f2301025e00e802b005e3fcc099805f003e020c01980d3238e031c1d88103004a047418c8e2b01a23564043847d013501e623e80ac80bf04cc077803301a6471c01d80d7018e0324017802b003a3fccafb826721aa118407980970bb6066437b847d000638ac2a980f11da2064c0548029021a02bc50684f104f65904243805f0a4a01e4405872b01f629cc31240fba7d656f401b8a9281e357dc86a9512812f034cafb8033238e099c86a85d7012e544a077c03301a6471c07f80f104ce04cc2ec85d52ade0c8204cc033003a00ac7dd80c7019200bc55e8dc3268e0a8c06840758162021c050405f94e60692003c1590832001a02dc555171500ee06980fd01ea00cc8e382670bb203bc07d80c90056086cab99512803701fc02e817902ea05f400d81211c9a332c64182670073034c8e3401b80fe01740bc817d00b6021c6e9801b00fa458200dc07f00ba05e40be805b010e0fac133801b1ba6201487f8245050a41b200dc05d00fe05f40bc83eb04ce016c0b2808701a600eca1f803922fe04cc00d815708824034746401b80fe05e46e9807d04ce006c40285fd028d006e099807f02f2374c03e826700ea01dc7c080b902ae0c8480682a71d1a02643a0926101a6054c00d805f06fe23547ea407d8bb241b4142828121fe42940698cf080b7017403f817d02f2287c15380610356016c37c81cf1ba6225c746406180fa4cbc518405b81a600ee01d8641143d00ee03f805d02f2175c0438345007500e603f805d010e00e403f80b902f2099c041801f098a1adc3a7403b8076374a01cc07f00ba05e401c826701a602e40b2805b035601fc0bc82670df2071c02f8f811dc23f5202fc4cf0821016e6658af5237a104a01dcd3b025900e6069805d00b60fac03f816502ea02e42e78af502961be40e3809d2bee50d4919827900be00e401d90a480bf017c3fc87d502c601847ea851f2055058e053838f2bf2462c618414b80b64d2c0a58952825b01fc051906c800f04b400341598b22001a001c003000d055e161800682a707dc0034047808e001a0a7c2bb000d052e17780068293052c003413f827e001a05dc0bb000d01260248006828f38740034143a232001a09bcef5000d04a665880068243217c003411586da001a089ceaf000d043e8df8006821b268400341099612001a083d3f3000d040eab4800681d7419400340e79d32001a067d1fb000d030628c800681731bc400340b18dae001a057c6d5000d0296368800681471bcc00340a18dea001a047c01f0df1021e1bc800680fb0e3c92c405d80ba001a031c517000d00e60908021800e01fc1bc8039004201f4031881f0e56021c003839f029e183459583110d15021e0038b1b0c1a) (q (ReplayFast.packedGroup 6 0xa22021c015155204cc59f8a3101a62cec1848b4328be21143c88043048e208c013832100e60a043f5802504762ffc5394043802a2aa45188133167e0c240698287002f00941d64015802e04cc0138b3f0006029c0128a3101a611c459d8147039a429400a804320f9005e51882a7168601340998b3f004e034c59d86c5001a013c11d85b70d0a210c42288410e5620bc411919d2852575c80b92630dfe2c6c1fd840703de154c00b82311fb2121c3e2404f8266034c038404d946204cc59f80d31676010e33f80270bba010c0018025028e029c0e6804988e20c6a021c67f0bba0c4402180251635010e021831106122aa41a08b3b0096097c006802700e219d4855404388662e6a020c011007a0c444f9403580820e3c01a80431f6201041cf862501a628f40628a1b00e208ec0b0846108e2018409091ea808328c41cb8a1f131e293c312804110d20362021c625008601244c7800314ae293c2378a1f0083034c293943d14b2010452d4049840a010e00191eb00c2287c312838f146611bc293823b01a650f451e80419d22027201ac035004a28ba01ac025071e291a017cb27073e2cea00fc37f01d50046013801f026650f4008402d805e2fec2358c34801b0094006864d02663d1a006c02d001a19340998b3e805b0034328864d0c860d0437d823b005a04cc31d806f120a325c14e8c8b02021ad42e68e2d05d204c2016c133255500361ca86510c9a0e3c2ee86fb0266310c0388ad8800b0034002402981720012013c0a3000900960438004803304cc0ab88be802b04cc0ab93de802302cc559951300c6007c084813b23e6001404580830b16018c9018025002248cc24c86b30276007c04380d103360054021836b024e11f406985570236016200ac3bb07020bdc71286348023001403192030d6e1abc09d8109003e020c04380110222034472f8eed2b9e0352008c005010e031c10a8e29274e01b2007c00f1986286a007c305004d001e00280a304cd00160038011001e001400a84b901a60064afb81428033001479a8006802b00b400c8011000e003c1fc80d32cfa044c0244011800a001c1d8800f026a001c00280b1019e3e6400880150f1205c408a82912446050a00ac0070006014a008c007019e00142fb8f34800f003c06080d3001e04d4029800501620134007801102ce01fc002801501c21e240b6815102aa018c058858706620f749c681330b9e015c0718103000e03a4234846b00aa03940958a08800f01fc0038029083236bc72a96111a0500a68948e630b1a5842008c0050f1a02c4198810306e60dc464f8e4b206a04cc71080110345005600a800f000a02c40b893490f1a0cc41e9810306e60dc464f8e4b206a469407b82c5001e018cafb8133005100560078005016201040b8878d006a0052020c00501620104026c331155d01062ec8133039100d60028c9f1b362182017c47108d23002002c0d3006a04cc23e807f005e012c002402f808201340178471055631a2026c62518e2097c5dd404188d211ac2008624805311f403f802900d63ae201ccb270256272201bc38f011d00d6060800e805700dc5138a59004f0c34312400f81a6003c50f8133001e0c8407390e1144600dc208803480272a0cb1c400f81ce043c01593490072009c3208013027e007c049903f24d24c7c063811d001d00e68db93a901421ab408f402b8266034c015807f2576034c015807f01ce1044b2a803910d24f542ec85d5059900ae073802a805311a42358b0b005230d4312830521b100e623e802b00fd00be06c847d00fd009e0698133021e009c89c9183017a00bc193913b008243343128039217e01346258051225e013c30b8cf4809b043c0139139230602f4193802f227601340288e59071e3c5201cce4b007101460879183018636d2027c6350d5a0282026c10f004e44e48c180bd064e00bc89d8041219a48cc61e865118864aac9e2829d01520232020c10f1b25009e013813d021e0104022c0a7071e30c2020c55d172200fe1c78c40807702fc33a4039ad3249a466e4027804e10448934027807200ec002810f2362438405080b1004e3ec412f80ca804f02840588039021e19d431c8027008200fc37c4041802e07f42ab839f019900fe00b8675013a01ba013c0b10d5e154c269855d0aca3d8c0539467004e027491e403b826e1dca01cc4111d06028435880b10f3900d62039126806700c4085847119de0e7c5f34031987a11c4618402f817a19ea015c02b158e58f4893402ba23a106c6d6402987e211a4072401d814e11c45c6400d801a003c00e8199034604cc9a4800d0c820b9200ec00d269204cc2ea82e5001e05fc00080b900a24d24006817907f200c41ee951301a207441c18ba2801b034c000800f02f24d240bf813324d2013c00691b704aa05bc04386410bb21744014801d2242140c09491c680533784024401d8822035c06380c9269223d41dd80970df2322c00e809d0052005c0c1809700363e04758810524de1d9c40b802b2baa40ba015c0db010a0e842b64029805200ac7c084d322e500ae0ae80e3006a045c0958ec8805305348c290331d2606e40ae401d818e03241dd80972692007402d9179009a02b200ec0c701920eec04b80d72692005c05a8bb5007e34043b2810503d60f241ce83a117a5003e2d885ab0dee) (ReplayFast.packedGroup 5 0xf41f88133004e1904000854d08fa006c8b085d900fa26bc19e8d72801f04cc01386410bba0d0412f82ff001b21a4016831a800704cc003802700121904007825f068217740018015001a0bfc1b390aa802b5154001c133000e009c007825f068217740008003028e4f14024923c801f00041cb800b004a270a005c38f000100260128009072a0002004ca7d02664aac003825f0012000c0998001071e2b4c2ee81470006009c0244009aa8a287c004802514f900260008395002204cc000800d065a097c65f80090d8a2b6456583f108d61a0c42188450fea208c2f386a51a6d002600895e880030004003c1330069000600880010266034c004800700062e4408c8020800f00440048015026600040698b8d062223e40148027003a0e4c01090ff003626e45c88a830642055c18181250032002c0c4800703a24d8400f8152801304cc23e8025000204cc0698003172211845c68b27005e005c0b0804d1569001e0138dd3000e009403e40018266000400480a7000600545cd804f004a2caa000c009014e000c2ee80150cfe0c44013800f0046000488386750c7200ea000c011004e2a0c755935505ce000413b4023804e00541888009014e000c011907d04be010c0128b2e8087004433f8027002a0c4400791070bba002405380030cea18e40a290f5080a048c9a190e91d3e42dc308839107460b6403b8475008e02ac98f92290331008e007867f004e00541888009014e000c2ee8321236242ac434825f004638dc11d8685108621044178393233a270491889aa80472a0c0138fab004603dc18f400f8cfe009c00a83110012029c00185dd0c86191411d86390b7e048c71b943f1c96003c44488bf064e4f7c8d9800711825a442d9400fa0fa178c87a40098bba162c09980270096190c00484710c8a08ec71b8e591c9650fc23e83148013012c32180430266009c2ee8015173600940a3819700121f4c007832120f9002600881330c86041c2a98b610b16005411d8393072226f455c943d16a2038c004809c809704cc0218025004e162c00a85dd00a20c442388689109620842168595040e0154597825f00960c6a02ac133004e00542ee8147072201541908809154d0156099858b08fa154c08385dd028e00541c98133004e4294ae9825f0c3e149c4d540518266009c2c58b9b032e051c071831a808700940088015009e04cc2c58b2b08e2010a027c00d04be0e7ca72870110ea1a9c3c3404d80e208ea021c47d0041005e1c8801594620054554813301a62cfc19080270612005c0128147039a41f200bc015155204cc59f8a310612034c59d8b4328be21143c88043002e))) (q (ReplayFast.packedGroup 3 0x2741c78c3d186200c41928c3a8027000c099803501a6005c00880410026005200bcba906222f9a00ac13301a600d400186c9002a30f40188849187500561888393141d004e008813301a6000c0008033003604ac01c839f13ad003e00881330002000c009847d001d004e09980d3000600041c78030801f04cc069802721fe006c19091b100262a0c3209187229a1be437e918501ba0274007401181a60004001803e801f004401b400580220012006c01100790026001928e800f46ec001c0090006002c00385dd02661904013800f004a0bfc5d6825f0019003e0128009287a0044003800b0012000c0078b9f08d6) (q (ReplayFast.packedGroup 2 0x16002800301a60112002c02501a60004001801108e200142a9842d10361fd4003838f001a0e5c4eb943d17fa499c04e400581a6000c00491bb001e041c09980d3028e009c01a847d000a2014293861e8023000409980d30006583a007c0110266034c00080350006003c015864100e21be402980170026) (ReplayFast.packedGroup 0 0xd3000600140058001072a0e5c56a886913ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40881 : (runProg 6 (evenMask 217) (s40881,get4 s40881 0) p40881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7445 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z5029,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1768 36),(R (R Z5605 u96 96) u102 102),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3923 u96 96),(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R Z5161 u84 84),Z973,Z973⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z5753,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2888,Z7019,Z2888,Z2888⟩⟩,⟨⟨Z386,(R Z4300 u90 90),Z7724,Z386⟩,⟨Z1187,Z5287,Z1187,Z1187⟩,⟨Z2239,Z6720,Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),Z7145,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4704,Z7834,(R u76 Z590 76)⟩,⟨(R u93 Z1487 93),(R Z5398 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2448 u103 103),Z6813,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3491,(R Z7283 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,Z7469,(R u65 Z24 65)⟩,⟨(R u76 Z802 76),(R Z5063 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5623 u96 96),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2745 u61 61),Z6927,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z287,Z4094,Z7617,Z287⟩,⟨(R u93 Z1064 93),(R Z5190 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2125 121),Z5779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z7046,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4425 u96 96) u102 102),(R Z7747 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5318 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2313,Z6740,Z2313,Z2313⟩,⟨Z3324,Z7166,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z635 93),(R Z4924 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1562,(R Z5433 u96 96),Z1562,Z1562⟩,⟨Z2489,Z6838,Z2489,Z2489⟩,⟨Z3545,Z7320,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R Z7508 u44 44),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z5085 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5646 u96 96),Z1931,Z1931⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6967 u44 44),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4170 u84 84),(R Z7649 u28 28),(R u7 Z317 7)⟩,⟨Z1118,Z5214,Z1118,Z1118⟩,⟨Z2177,Z5812,Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7072 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4456 u96 96),(R Z7772 u44 44),(R Z491 u90 90)⟩,⟨Z1341,(R (R Z5350 u90 90) u96 96),Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z6759,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R Z7223 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z4951 u90 90),Z680,Z680⟩,⟨Z1614,Z5465,Z1614,Z1614⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6859 u44 44),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3619,(R (R Z7358 u28 28) u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7542 u44 44),Z88⟩,⟨Z930,(R (R Z5126 u84 84) u96 96),Z930,Z930⟩,⟨Z2030,(R Z5727 u102 102),Z2030,Z2030⟩,⟨Z2851,(R Z6993 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),(R Z4256 u90 90),(R (R Z7693 u28 28) u44 44),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5260 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z5845,Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z7113,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4587,(R Z7808 u44 44),(R u76 Z573 76)⟩,⟨Z1376,(R Z5379 u90 90),Z1376,Z1376⟩,⟨Z2409,(R Z6783 u28 28),Z2409,Z2409⟩,⟨Z3425,(R Z7252 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z5002 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5491,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,Z6885,Z2626,Z2626⟩,⟨Z3670,Z7406,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R (R Z7449 u28 28) u44 44),(R u1 Z12 1)⟩,⟨Z761,Z5039,Z761,Z761⟩,⟨Z1791,(R Z5609 u96 96),Z1791,Z1791⟩,⟨(R u116 (R u114 Z2694 114) 116),Z6911,(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3967,(R (R Z7593 u28 28) u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5167 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7024,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4308 u90 90),Z7731,(R u1 Z395 1)⟩,⟨Z1195,Z5291,Z1195,Z1195⟩,⟨Z2271,Z6725,Z2271,Z2271⟩,⟨Z3255,Z7149,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z594 76),Z4732,Z7847,(R u76 Z594 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5402 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2453 u103 103),Z6821,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3501,Z7291,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7474,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5069 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1883,(R Z5628 u96 96),Z1883,Z1883⟩,⟨Z2761,(R Z6936 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4126 u84 84) u90 90),(R Z7627 u44 44),(R Z296 u102 102)⟩,⟨Z1077,(R (R Z5195 u90 90) u96 96),Z1077,Z1077⟩,⟨Z2136,Z5783,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z458,(R Z4431 u96 96),(R Z7751 u28 28),Z458⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5323 u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6744 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7184 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z647,Z4936,Z647,Z647⟩,⟨Z1578,(R Z5438 u96 96),Z1578,Z1578⟩,⟨Z2498,(R Z6842 u28 28),Z2498,Z2498⟩,⟨Z3564,(R Z7328 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7517,(R u1 Z44 1)⟩,⟨Z875,(R Z5094 u84 84),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5650 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z6976,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u84 84),Z7668,(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u122 122),Z5818,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3031 57),(R Z7078 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4465 u96 96),Z7779,(R Z517 u12 12)⟩,⟨Z1361,(R (R Z5365 u90 90) u102 102),Z1361,Z1361⟩,⟨(R u126 Z2384 126),Z6764,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩,⟨⟨Z687,Z4961,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5470,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z7549,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R Z5144 u84 84) u102 102),Z940,Z940⟩,⟨(R u36 Z2041 36),(R Z5733 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2856,(R (R Z6997 u28 28) u44 44),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4272 u90 90) u102 102),(R Z7701 u44 44),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5266 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,Z5850,Z2223,Z2223⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7120,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4635,(R Z7814 u44 44),(R u76 Z577 76)⟩,⟨Z1381,(R Z5383 u90 90),Z1381,Z1381⟩,⟨Z2425,(R Z6789 u44 44),Z2425,Z2425⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z5009 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R Z2637 u52 52),Z6889,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3675,Z7418,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,Z7456,(R u1 Z16 1)⟩,⟨(R Z780 u12 12),Z5050,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5614 u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2719,Z6918,Z2719,Z2719⟩⟩,⟨⟨Z247,(R Z4069 u96 96),Z7602,Z247⟩,⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z5764,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z2910 116),Z7030,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4320 u96 96),(R Z7736 u28 28),(R u65 Z415 65)⟩,⟨Z1200,Z5308,Z1200,Z1200⟩,⟨(R u76 Z2278 76),Z6731,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7155,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4910 u84 84) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5411 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6825 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3510,(R Z7297 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7482,(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z5633 u96 96),Z1897,Z1897⟩,⟨(R Z2769 u125 125),Z6941,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),Z7634,(R u7 Z304 7)⟩,⟨(R u30 Z1084 30),(R Z5200 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5787,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z2957 121),Z7056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4436 u96 96),(R Z7758 u28 28),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2330,Z6750,Z2330,Z2330⟩,⟨Z3341,(R Z7198 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z655 30),(R Z4942 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1592 93),(R Z5442 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2505 u128 128),(R Z6847 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3575,(R Z7339 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨(R u114 Z897 114),(R (R Z5117 u84 84) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1986 7),(R Z5713 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R Z6982 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R Z7678 u44 44),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5239 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z5822,Z2204,Z2204⟩,⟨(R u121 Z3045 121),Z7094,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4539 u102 102),(R Z7793 u44 44),(R u76 Z522 76)⟩,⟨(R Z1365 u28 28),(R (R Z5370 u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u102 102),Z6768,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3388,Z7239,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),(R Z4982 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1675 1),Z5479,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u114 Z2590 114) 116),Z6869,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3651,Z7383,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5149 u84 84),Z958,Z958⟩,⟨(R u36 Z2047 36),(R Z5744 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2866,Z7004,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z363 71),(R Z4279 u90 90),Z7712,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5270,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨(R u116 Z3106 116),Z7127,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z581 76),Z4659,Z7822,(R u76 Z581 76)⟩,⟨Z1390,(R Z5388 u90 90),Z1390,Z1390⟩,⟨Z2430,Z6801,Z2430,Z2430⟩,⟨Z3447,Z7269,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),Z5016,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1723 36),Z5506,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2643 116),Z6893,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,Z7428,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7464 u44 44),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),Z5056,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1825 36),(R Z5618 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6922 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4086,Z7612,Z270⟩,⟨Z1053,(R Z5186 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2117 121),Z5770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2917 116),Z7040,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4355,(R Z7742 u28 28),(R u65 Z424 65)⟩,⟨Z1207,Z5312,Z1207,Z1207⟩,⟨(R u76 Z2287 76),Z6736,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩,⟨⟨(R Z625 u29 29),(R Z4919 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2482,Z6832,Z2482,Z2482⟩,⟨Z3521,Z7302,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,Z7494,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5080 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u102 102) u103 103),(R Z5637 u96 96),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z6961 u28 28),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4150 u84 84),(R Z7644 u28 28),(R u7 Z309 7)⟩,⟨Z1108,(R Z5205 u90 90),Z1108,Z1108⟩,⟨Z2164,Z5799,Z2164,Z2164⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7063,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4443 u96 96),(R (R Z7763 u28 28) u44 44),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5345 u90 90) u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,(R Z6754 u28 28),Z2339,Z2339⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨Z1598,(R Z5457 u102 102),Z1598,Z1598⟩,⟨(R u57 Z2524 57),(R Z6852 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,Z7348,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7528 u28 28),(R u65 Z69 65)⟩,⟨Z919,(R (R Z5122 u84 84) u96 96),Z919,Z919⟩,⟨(R u7 Z1993 7),(R Z5717 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2847,Z6987,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z335 7),(R Z4192 u90 90),(R Z7689 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5244 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z5834,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4551 u102 102),Z7800,(R u76 Z529 76)⟩,⟨Z1372,(R Z5374 u90 90),Z1372,Z1372⟩,⟨Z2405,Z6773,Z2405,Z2405⟩,⟨Z3417,(R Z7244 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z704 u94 94),(R Z4987 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),Z5485,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z6878 u44 44),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3661,Z7391,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,Z7582,(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R Z5155 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2054,(R Z5749 u102 102),Z2054,Z2054⟩,⟨(R Z2875 u103 103),Z7015,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4296 u90 90),Z7717,(R u71 Z367 71)⟩,⟨Z1177,Z5278,Z1177,Z1177⟩,⟨Z2234,Z6713,Z2234,Z2234⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7132 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4670,(R Z7827 u44 44),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),(R Z5393 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2437,(R Z6808 u28 28),Z2437,Z2437⟩,⟨Z3471,Z7275,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),Z5021,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5600 u96 96) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2647 116),(R Z6897 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3712,Z7437,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7446 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5031,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1770 36),(R (R Z5606 u96 96) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2658,Z6906,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3931 u102 102),(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5162 u84 84),Z976,Z976⟩,⟨(R (R Z2080 u102 102) u103 103),Z5754,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7021,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4303 u90 90),Z7726,Z387⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨Z2240,(R Z6721 u28 28),Z2240,Z2240⟩,⟨(R (R Z3234 u61 61) u64 64),Z7146,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4711,(R Z7837 u44 44),(R u76 Z591 76)⟩,⟨(R u93 Z1490 93),(R Z5399 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2449 u103 103),(R Z6814 u44 44),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3495,Z7284,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7470 u44 44),(R u65 Z25 65)⟩,⟨(R Z808 u96 96),(R Z5064 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5624 u96 96),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2748,Z6931,Z2748,Z2748⟩⟩,⟨⟨Z290,Z4111,(R Z7619 u44 44),Z290⟩,⟨(R u93 Z1067 93),(R Z5191 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2126 121),Z5780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z7047,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R (R Z4427 u96 96) u102 102),(R Z7748 u28 28),Z436⟩,⟨(R Z1231 u84 84),(R Z5319 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6741,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z7167 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z637 93),Z4932,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1563,(R Z5434 u96 96),Z1563,Z1563⟩,⟨Z2491,(R Z6839 u28 28),Z2491,Z2491⟩,⟨Z3546,(R Z7322 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R Z7512 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5086 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z5647 u96 96),Z1937,Z1937⟩,⟨Z2825,Z6971,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),Z7654,(R u71 Z318 71)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨Z2180,Z5813,Z2180,Z2180⟩,⟨(R u57 Z3022 57),Z7074,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4459 u96 96),Z7776,Z493⟩,⟨Z1353,(R (R Z5351 u90 90) u96 96),Z1353,Z1353⟩,⟨(R Z2347 u125 125),(R Z6760 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,Z7226,Z3376,Z3376⟩⟩,⟨⟨Z682,(R Z4953 u96 96),Z682,Z682⟩,⟨(R u30 Z1620 30),Z5466,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6860,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3620,Z7365,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,Z7546,(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R (R Z5138 u84 84) u102 102),Z932,Z932⟩,⟨(R u36 Z2031 36),(R Z5729 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2852,(R Z6994 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4261 u90 90) u96 96),(R Z7694 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5261 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z5846,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R Z7114 u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4594,Z7809,(R u76 Z574 76)⟩,⟨Z1377,(R Z5380 u90 90),Z1377,Z1377⟩,⟨Z2411,Z6785,Z2411,Z2411⟩,⟨Z3427,(R (R Z7253 u28 28) u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z5003 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,⟨Z3671,(R Z7407 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7450 u28 28),(R u1 Z13 1)⟩,⟨Z774,Z5040,Z774,Z774⟩,⟨Z1805,(R Z5610 u96 96),Z1805,Z1805⟩,⟨(R u116 Z2697 116),Z6912,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4058 u90 90),(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5169 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5760,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7026,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4311 u90 90),(R Z7733 u28 28),(R u1 Z396 1)⟩,⟨Z1196,Z5295,Z1196,Z1196⟩,⟨(R u76 Z2272 76),Z6726,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3256,Z7151,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z595 76),(R Z4904 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5408 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2454,Z6822,Z2454,Z2454⟩,⟨Z3503,Z7293,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7475 u44 44),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5629 u96 96),Z1885,Z1885⟩,⟨Z2764,Z6938,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4127 u84 84) u90 90),(R Z7629 u44 44),(R Z297 u102 102)⟩,⟨(R u30 Z1078 30),(R (R Z5197 u90 90) u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2145,Z5784,Z2145,Z2145⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7052,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R Z4432 u96 96),(R Z7753 u28 28),Z459⟩,⟨Z1235,(R Z5324 u90 90),Z1235,Z1235⟩,⟨Z2323,Z6745,Z2323,Z2323⟩,⟨Z3335,Z7187,Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4937 u90 90),Z652,Z652⟩,⟨(R Z1579 u29 29),(R Z5439 u96 96),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2501 u128 128),(R Z6843 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3568,Z7331,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R Z7518 u44 44),(R u65 Z62 65)⟩,⟨Z878,(R Z5095 u84 84),Z878,Z878⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5651 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2829,Z6977,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),(R Z4178 u84 84),(R Z7669 u44 44),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R (R Z5236 u96 96) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u122 122),Z5819,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4467 u96 96),Z7781,(R Z518 u12 12)⟩,⟨(R Z1362 u28 28),(R (R Z5366 u90 90) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),Z6765,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z7234 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z6865 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7378,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,Z7551,(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R (R Z5145 u84 84) u102 102),Z942,Z942⟩,⟨(R u36 Z2042 36),(R Z5735 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2860,(R Z6998 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u90 90),Z7705,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5267 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,Z5851,Z2224,Z2224⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7121,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4639,Z7818,(R u76 Z578 76)⟩,⟨Z1384,(R Z5385 u90 90),Z1384,Z1384⟩,⟨Z2426,(R Z6796 u28 28),Z2426,Z2426⟩,⟨Z3443,Z7266,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z5010 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R Z2638 u52 52),Z6890,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R Z7419 u44 44),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R Z7457 u44 44),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),Z5052,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u103 103),(R Z5615 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨Z267,(R Z4070 u96 96),Z7605,Z267⟩,⟨(R Z1047 u29 29),(R Z5183 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2099 57),Z5765,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2911 116),(R Z7031 u44 44),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4327 u102 102),(R (R Z7737 u28 28) u44 44),(R u65 Z418 65)⟩,⟨Z1203,Z5309,Z1203,Z1203⟩,⟨Z2280,Z6732,Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z7157,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R Z4913 u84 84),Z599,Z599⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5412 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6828,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,Z7299,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7483 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R Z5634 u96 96),Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R Z6949 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4138 u84 84) u96 96),Z7636,(R u7 Z305 7)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),Z5788,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4437 u96 96),(R (R Z7759 u28 28) u44 44),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R (R Z5342 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6751,Z2332,Z2332⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4943 u90 90),Z657,Z657⟩,⟨(R u93 Z1594 93),(R Z5454 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2506 u128 128),Z6848,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3577,Z7340,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R Z7525 u28 28),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),(R (R Z5118 u84 84) u96 96),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1987 7),(R Z5714 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,Z6983,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R Z4185 u84 84),Z7679,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5240 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z5829,Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4542 u102 102),Z7795,(R u76 Z523 76)⟩,⟨Z1368,(R (R Z5371 u90 90) u102 102),Z1368,Z1368⟩,⟨Z2401,(R Z6769 u28 28),Z2401,Z2401⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),(R Z4983 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1677 1),Z5480,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2596 114),(R Z6874 u44 44),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3653,(R Z7384 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7571,Z141⟩,⟨Z961,(R Z5150 u84 84),Z961,Z961⟩,⟨(R u36 Z2048 36),(R Z5745 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2869,Z7009,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4283 u90 90),Z7713,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5274,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z5869,Z2230,Z2230⟩,⟨(R u116 Z3117 116),(R Z7128 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z582 76),Z4662,(R Z7823 u44 44),(R u76 Z582 76)⟩,⟨Z1391,(R Z5389 u90 90),Z1391,Z1391⟩,⟨Z2431,(R Z6802 u44 44),Z2431,Z2431⟩,⟨Z3449,Z7271,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),Z5018,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1725 36),Z5507,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u116 Z2644 116),Z6894,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3707,Z7433,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7465,(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R (R Z5057 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1831 36),(R Z5620 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6924,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4087,Z7613,Z271⟩,⟨(R u93 Z1054 93),(R Z5187 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),Z5771,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2920,Z7041,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),Z4358,(R Z7743 u28 28),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5314 u90 90) u96 96),Z1212,Z1212⟩,⟨(R Z2289 u100 100),Z6737,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z628 93),(R Z4920 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1553,(R Z5416 u90 90),Z1553,Z1553⟩,⟨Z2484,Z6833,Z2484,Z2484⟩,⟨Z3522,Z7307,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7496,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5081 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u103 103),(R Z5643 u96 96),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 Z2807 126),Z6964,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4154 u84 84),(R Z7645 u28 28),(R u7 Z314 7)⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨Z2167,Z5800,Z2167,Z2167⟩,⟨Z3018,(R Z7064 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z479 76),(R Z4451 u96 96),(R (R Z7765 u28 28) u44 44),(R u76 Z479 76)⟩,⟨(R u30 Z1294 30),(R (R Z5347 u90 90) u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2342 u125 125),Z6756,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨(R u30 Z664 30),(R Z4948 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1604 u96 96),(R Z5461 u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2525 57),Z6856,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,(R Z7349 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7530 u28 28),(R u65 Z70 65)⟩,⟨Z922,(R (R Z5123 u84 84) u96 96),Z922,Z922⟩,⟨(R u7 Z1995 7),(R Z5723 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z6988 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4203 u96 96),(R Z7690 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5245 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z5835,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3056 121),(R Z7103 u44 44),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z531,Z4562,Z7802,Z531⟩,⟨Z1373,(R Z5375 u90 90),Z1373,Z1373⟩,⟨Z2406,Z6774,Z2406,Z2406⟩,⟨Z3418,Z7247,Z3418,Z3418⟩⟩,⟨⟨Z705,(R Z4988 u96 96),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6880 u44 44),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3663,(R Z7394 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3899,Z7583,(R u76 Z178 76)⟩,⟨(R Z968 u84 84),(R Z5156 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,(R Z5750 u102 102),Z2076,Z2076⟩,⟨(R Z2876 u103 103),Z7016,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4297 u90 90),Z7718,(R u71 Z368 71)⟩,⟨Z1182,Z5282,Z1182,Z1182⟩,⟨Z2236,Z6714,Z2236,Z2236⟩,⟨Z3211,(R (R Z7133 u28 28) u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z587 76),Z4671,(R Z7829 u44 44),(R u76 Z587 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5394 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2439,Z6810,Z2439,Z2439⟩,⟨Z3472,Z7277,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z5022,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5601 u96 96) u102 102),Z1765,Z1765⟩,⟨(R u116 Z2648 116),Z6898,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3713,Z7439,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7447 u28 28),(R u1 Z6 1)⟩,⟨Z754,Z5034,Z754,Z754⟩,⟨(R u36 Z1771 36),(R (R Z5607 u96 96) u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z6909,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3947,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z5163 u84 84),Z982,Z982⟩,⟨(R (R Z2081 u100 100) u103 103),Z5757,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7022,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4304 u90 90),(R Z7727 u44 44),(R u1 Z389 1)⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨Z2241,Z6723,Z2241,Z2241⟩,⟨(R (R Z3235 u61 61) u64 64),Z7147,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4716,(R Z7843 u44 44),(R u76 Z592 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5400 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2451 u103 103),Z6818,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3498,Z7286,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z7471,(R u65 Z26 65)⟩,⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1871,(R Z5625 u96 96),Z1871,Z1871⟩,⟨Z2757,Z6932,Z2757,Z2757⟩⟩,⟨⟨Z294,Z4114,(R Z7623 u44 44),Z294⟩,⟨Z1072,(R Z5192 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7048,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R (R Z4428 u96 96) u102 102),(R Z7749 u28 28),Z440⟩,⟨(R Z1232 u96 96),(R Z5320 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6742,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3327,(R Z7169 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z641 93),Z4934,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1572,(R Z5435 u96 96),Z1572,Z1572⟩,⟨Z2493,(R Z6840 u28 28),Z2493,Z2493⟩,⟨Z3547,Z7326,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7515,(R u1 Z42 1)⟩,⟨Z859,(R (R Z5087 u84 84) u90 90),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5648 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,(R Z6972 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R Z4173 u84 84),(R Z7663 u44 44),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z5218,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u122 122),Z5814,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3029 57),Z7075,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4462 u96 96),Z7777,(R Z514 u12 12)⟩,⟨Z1355,(R (R Z5363 u90 90) u102 102),Z1355,Z1355⟩,⟨(R u126 Z2377 126),Z6761,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4955 u102 102),Z683,Z683⟩,⟨(R (R Z1631 u28 28) u64 64),Z5468,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),Z6862,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3627,Z7372,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,Z7547,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R (R Z5140 u84 84) u102 102),Z935,Z935⟩,⟨(R u36 Z2035 36),(R Z5730 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2853,(R Z6995 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4262 u90 90) u96 96),(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5264 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,Z5848,Z2221,Z2221⟩,⟨Z3069,Z7117,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z575 76),Z4607,Z7811,(R u76 Z575 76)⟩,⟨Z1378,(R Z5381 u90 90),Z1378,Z1378⟩,⟨Z2413,Z6786,Z2413,Z2413⟩,⟨Z3428,(R Z7254 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z5005 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5493,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6887,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3672,(R Z7413 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,Z7453,(R u1 Z14 1)⟩,⟨Z778,Z5041,Z778,Z778⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5612 u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z6913 u44 44),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4059 u90 90),(R Z7596 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5170 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2093 57),Z5761,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z2905 116),(R Z7027 u44 44),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4317 u96 96),(R Z7734 u28 28),(R u1 Z398 1)⟩,⟨Z1197,Z5296,Z1197,Z1197⟩,⟨Z2274,(R Z6727 u44 44),Z2274,Z2274⟩,⟨Z3257,Z7153,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4905 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5409 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7479 u44 44),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5072 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5630 u96 96),Z1893,Z1893⟩,⟨(R Z2766 u125 125),Z6939,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4128 u84 84) u90 90),Z7631,(R Z298 u102 102)⟩,⟨Z1079,(R Z5198 u90 90),Z1079,Z1079⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5785,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7054,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,(R Z4433 u96 96),(R Z7754 u28 28),Z460⟩,⟨(R u57 Z1239 57),(R Z5325 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,Z6747,Z2325,Z2325⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R Z4939 u90 90) u96 96),Z653,Z653⟩,⟨(R u93 Z1590 93),(R Z5440 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2503 u128 128),(R (R Z6844 u28 28) u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R Z7522 u28 28),(R u65 Z63 65)⟩,⟨Z885,(R Z5097 u84 84),Z885,Z885⟩,⟨(R u7 Z1981 7),(R Z5652 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,(R Z6978 u44 44),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),Z7672,(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R Z5237 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u122 122),Z5820,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),Z7090,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4523 u102 102),(R Z7787 u44 44),Z519⟩,⟨(R Z1363 u28 28),(R (R Z5368 u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6766,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z7237,Z3385,Z3385⟩⟩,⟨⟨Z693,(R (R Z4980 u96 96) u102 102),Z693,Z693⟩,⟨(R u1 Z1672 1),Z5472,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z6866,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R Z7379 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R Z7557 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z5146 u84 84) u102 102),Z943,Z943⟩,⟨(R u36 Z2043 36),(R Z5736 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2862,Z7002,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),(R Z4276 u90 90),Z7707,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,Z5852,Z2225,Z2225⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7123,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4647,(R Z7819 u44 44),(R u76 Z579 76)⟩,⟨Z1388,(R Z5386 u90 90),Z1388,Z1388⟩,⟨Z2427,Z6799,Z2427,Z2427⟩,⟨Z3445,Z7267,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z5011 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1713 36),Z5504,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u116 Z2640 116),(R Z6891 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,Z7423,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7461,(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z5053,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1819 36),(R Z5616 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2732,Z6920,Z2732,Z2732⟩⟩,⟨⟨Z268,(R Z4071 u96 96),Z7607,Z268⟩,⟨(R Z1049 u29 29),(R Z5184 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2112 121),Z5766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2914,Z7037,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),Z4342,(R Z7738 u28 28),(R u65 Z421 65)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨(R u76 Z2281 76),Z6733,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7158,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4914 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5413 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6829 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3517,Z7300,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,Z7487,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z5078 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5635 u96 96),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2771 u125 125),Z6954,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4145 u84 84) u102 102),Z7637,(R u7 Z306 7)⟩,⟨Z1103,(R Z5203 u90 90),Z1103,Z1103⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5794,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7060,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4439 u96 96),(R Z7760 u28 28),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R (R Z5343 u90 90) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6752,Z2334,Z2334⟩,⟨Z3352,Z7209,Z3352,Z3352⟩⟩,⟨⟨(R u30 Z658 30),(R Z4944 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1595 93),(R Z5455 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,⟨Z3579,(R Z7343 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R Z7526 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5119 u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5715 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z6985,Z2839,Z2839⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4187 u84 84),(R Z7684 u44 44),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1137 7),(R Z5242 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z5830,Z2209,Z2209⟩,⟨(R u121 Z3047 121),Z7099,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4543 u102 102),Z7797,(R u76 Z525 76)⟩,⟨Z1369,(R (R Z5372 u90 90) u102 102),Z1369,Z1369⟩,⟨Z2402,Z6771,Z2402,Z2402⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩,⟨⟨(R Z702 u94 94),(R Z4984 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1680,Z5481,Z1680,Z1680⟩,⟨(R u116 (R u114 Z2598 114) 116),Z6875,(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,⟨Z3656,(R Z7388 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3883,(R Z7578 u28 28),(R u36 Z157 36)⟩,⟨(R Z964 u84 84),(R Z5152 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z2049 36),(R Z5746 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2872 u103 103),Z7011,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4286 u90 90),(R Z7714 u44 44),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z5870,Z2232,Z2232⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7129 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4663,Z7824,(R u76 Z584 76)⟩,⟨Z1392,(R Z5390 u90 90),Z1392,Z1392⟩,⟨Z2433,Z6805,Z2433,Z2433⟩,⟨Z3469,Z7273,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z5019,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1746 114),(R (R Z5598 u96 96) u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u116 Z2645 116),Z6895,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3708,(R Z7434 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7467,(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R Z5058 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5621 u96 96),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6925,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4091,(R Z7614 u44 44),Z272⟩,⟨(R u93 Z1058 93),(R Z5188 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2121 121),Z5772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2923 116),Z7042,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4359,(R (R Z7744 u28 28) u44 44),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5316 u90 90) u102 102),Z1224,Z1224⟩,⟨Z2295,(R Z6738 u28 28),Z2295,Z2295⟩,⟨Z3321,(R Z7163 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z631 93),(R Z4921 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,(R Z5417 u90 90),Z1558,Z1558⟩,⟨Z2485,Z6834,Z2485,Z2485⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z7497 u44 44),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5083 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z5644 u96 96),Z1925,Z1925⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6965,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4158 u84 84),(R Z7647 u28 28),(R u7 Z315 7)⟩,⟨Z1114,(R Z5207 u90 90),Z1114,Z1114⟩,⟨Z2171,Z5801,Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z7068,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4453 u96 96),Z7769,(R u76 Z481 76)⟩,⟨(R u30 Z1305 30),(R (R Z5348 u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2344 u125 125),Z6757,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7221,Z3372,Z3372⟩⟩,⟨⟨(R u30 Z666 30),(R Z4949 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1608 30),(R Z5462 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6857,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3613,(R Z7355 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7539,(R u65 Z71 65)⟩,⟨Z924,(R (R Z5124 u84 84) u96 96),Z924,Z924⟩,⟨(R u7 Z1996 7),(R Z5724 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,Z6991,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R Z4204 u96 96),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5246 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z5837,Z2216,Z2216⟩,⟨(R u121 Z3057 121),Z7106,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z535,Z4575,Z7803,Z535⟩,⟨Z1374,(R Z5377 u90 90),Z1374,Z1374⟩,⟨Z2407,(R Z6775 u44 44),Z2407,Z2407⟩,⟨Z3422,(R Z7249 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4989 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5487,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6882,Z2613,Z2613⟩,⟨Z3665,(R Z7401 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3903 u84 84),(R Z7584 u44 44),(R (R Z190 u84 84) u100 100)⟩,⟨Z969,(R Z5157 u84 84),Z969,Z969⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5751 u102 102),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2877 u103 103),Z7017,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4298 u90 90),(R Z7719 u44 44),(R u71 Z369 71)⟩,⟨Z1183,Z5284,Z1183,Z1183⟩,⟨Z2237,Z6715,Z2237,Z2237⟩,⟨Z3231,(R Z7134 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z588 76),Z4698,Z7831,(R u76 Z588 76)⟩,⟨(R u93 Z1484 93),(R Z5395 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2443,Z6811,Z2443,Z2443⟩,⟨Z3475,Z7278,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),Z5027,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1766 36),(R (R Z5603 u96 96) u102 102),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u116 Z2649 116),Z6900,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3716,(R Z7440 u44 44),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7448 u28 28),(R u1 Z7 1)⟩,⟨Z758,Z5035,Z758,Z758⟩,⟨(R u36 Z1773 36),(R Z5608 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u114 Z2693 114) 116),Z6910,(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5165 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7023 u44 44),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4307 u90 90),(R Z7729 u44 44),(R u1 Z392 1)⟩,⟨Z1194,Z5290,Z1194,Z1194⟩,⟨Z2269,Z6724,Z2269,Z2269⟩,⟨Z3254,(R Z7148 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z593 76),Z4727,(R Z7845 u44 44),(R u76 Z593 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5401 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2452 u103 103),(R Z6819 u28 28),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3500,(R Z7289 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,Z7473,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5627 u96 96),Z1879,Z1879⟩,⟨Z2758,Z6933,Z2758,Z2758⟩⟩,⟨⟨(R Z295 u102 102),(R Z4124 u84 84),Z7624,(R Z295 u102 102)⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨Z2131,Z5782,Z2131,Z2131⟩,⟨(R u57 Z2946 57),(R Z7049 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R Z4429 u96 96),(R (R Z7750 u28 28) u44 44),Z450⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5322 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6743,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,Z7182,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z644 93),Z4935,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1574 u29 29),(R Z5436 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2495,(R Z6841 u28 28),Z2495,Z2495⟩,⟨Z3550,Z7327,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7516,(R u1 Z43 1)⟩,⟨Z864,(R (R Z5089 u84 84) u96 96),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5649 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2827,Z6975,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z320 71),(R Z4174 u84 84),Z7667,(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z5219,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),Z5816,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3030 57),Z7077,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4463 u96 96),(R Z7778 u44 44),(R Z515 u12 12)⟩,⟨Z1358,(R (R Z5364 u90 90) u102 102),Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6763,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7232,Z3380,Z3380⟩⟩,⟨⟨Z685,Z4958,Z685,Z685⟩,⟨Z1659,Z5469,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7373 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R Z7548 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z5141 u84 84) u102 102),Z938,Z938⟩,⟨(R u36 Z2036 36),(R Z5731 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,(R Z6996 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4263 u90 90) u96 96),Z7698,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5265 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,Z5849,Z2222,Z2222⟩,⟨Z3071,Z7119,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z576 76),Z4619,(R Z7812 u44 44),(R u76 Z576 76)⟩,⟨Z1379,(R Z5382 u90 90),Z1379,Z1379⟩,⟨Z2423,Z6788,Z2423,Z2423⟩,⟨Z3430,(R Z7256 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z5007 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6888,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3674,Z7416,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,Z7454,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z5048,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5613 u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6916,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4060 u90 90),Z7598,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5175 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),Z5763,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z7028,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z405 1),(R Z4319 u96 96),(R Z7735 u28 28),(R u1 Z405 1)⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨(R u76 Z2275 76),Z6730,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7154 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4908 u84 84) u96 96),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6824,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3506,Z7295,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7480,(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R (R Z5073 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,(R Z5631 u96 96),Z1894,Z1894⟩,⟨(R Z2767 u125 125),Z6940,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R Z7633 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R Z5199 u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5786,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7055,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4434 u96 96),(R (R Z7755 u28 28) u44 44),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5326 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2326,Z6748,Z2326,Z2326⟩,⟨Z3339,Z7195,Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R Z4941 u90 90) u102 102),Z654,Z654⟩,⟨(R u93 Z1591 93),(R Z5441 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2504 u128 128),(R Z6845 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3574,Z7338,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R Z7523 u28 28),(R u65 Z64 65)⟩,⟨(R Z887 u50 50),(R (R (R Z5116 u84 84) u96 96) u102 102),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1984 7),(R Z5709 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z6981,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z327 71),(R Z4183 u84 84),(R Z7674 u44 44),(R u71 Z327 71)⟩,⟨Z1129,(R Z5238 u96 96),Z1129,Z1129⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R Z7091 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4526 u102 102),(R Z7791 u44 44),(R u76 Z520 76)⟩,⟨(R Z1364 u28 28),(R (R Z5369 u90 90) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6767,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z696,(R Z4981 u96 96),Z696,Z696⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z6868,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3649,Z7382,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R Z7563 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z5147 u84 84) u102 102),Z954,Z954⟩,⟨Z2044,(R Z5737 u102 102),Z2044,Z2044⟩,⟨Z2864,Z7003,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),(R Z4278 u90 90),(R Z7708 u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z5867,Z2226,Z2226⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7124 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4654,Z7820,(R u76 Z580 76)⟩,⟨Z1389,(R Z5387 u90 90),Z1389,Z1389⟩,⟨Z2428,Z6800,Z2428,Z2428⟩,⟨Z3446,(R Z7268 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z5013,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1714 36),Z5505,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2642 116),Z6892,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3691,Z7427,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7463,(R u65 Z19 65)⟩,⟨Z788,Z5054,Z788,Z788⟩,⟨(R u36 Z1822 36),(R Z5617 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,Z6921,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4082,(R Z7608 u44 44),Z269⟩,⟨(R u93 Z1051 93),(R Z5185 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z2916 116),Z7039,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4343,(R Z7741 u28 28),(R u65 Z422 65)⟩,⟨Z1206,Z5311,Z1206,Z1206⟩,⟨(R u76 Z2284 76),Z6735,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3263 u125 125),(R Z7159 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z621,(R Z4916 u84 84),Z621,Z621⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5414 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2481,Z6831,Z2481,Z2481⟩,⟨Z3519,Z7301,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3818,(R Z7491 u28 28),Z35⟩,⟨(R u65 Z845 65),(R (R Z5079 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5636 u96 96),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u126 Z2800 126),(R Z6955 u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4146 u84 84) u102 102),(R Z7639 u44 44),(R u7 Z308 7)⟩,⟨Z1105,(R Z5204 u90 90),Z1105,Z1105⟩,⟨Z2163,Z5798,Z2163,Z2163⟩,⟨(R u121 Z2963 121),Z7061,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,(R Z4442 u96 96),(R Z7762 u28 28),Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5344 u90 90) u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,Z6753,Z2336,Z2336⟩,⟨Z3353,Z7215,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z660 30),(R Z4945 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1597,(R Z5456 u102 102),Z1597,Z1597⟩,⟨(R u57 Z2518 57),Z6851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7347,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R (R Z7527 u28 28) u44 44),(R u65 Z68 65)⟩,⟨Z917,(R (R Z5120 u84 84) u96 96),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z5716 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6986,Z2842,Z2842⟩⟩,⟨⟨Z334,(R Z4191 u90 90),(R Z7688 u28 28),Z334⟩,⟨(R u7 Z1139 7),(R Z5243 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),Z5833,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3048 121),Z7100,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4545 u102 102),(R Z7799 u44 44),(R u76 Z526 76)⟩,⟨Z1370,(R Z5373 u90 90),Z1370,Z1370⟩,⟨Z2404,Z6772,Z2404,Z2404⟩,⟨Z3415,Z7243,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u94 94),(R Z4986 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),Z5483,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u114 Z2599 114) 116),Z6877,(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,⟨Z3658,Z7389,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3884,Z7581,(R u36 Z160 36)⟩,⟨(R Z966 u84 84),(R Z5153 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2050,(R Z5748 u102 102),Z2050,Z2050⟩,⟨(R Z2874 u103 103),(R Z7012 u44 44),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4295 u90 90),Z7715,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5277,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z5871,Z2233,Z2233⟩,⟨(R u126 Z3207 126),(R Z7130 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4666,Z7826,(R u76 Z585 76)⟩,⟨Z1393,(R Z5392 u90 90),Z1393,Z1393⟩,⟨Z2434,Z6807,Z2434,Z2434⟩,⟨Z3470,(R Z7274 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z5020,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1758 114),(R (R Z5599 u96 96) u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u116 Z2646 116),Z6896,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,Z7435,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7468,(R u65 Z23 65)⟩,⟨Z799,(R (R Z5060 u84 84) u96 96),Z799,Z799⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5622 u96 96),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6926,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4092,Z7615,Z285⟩,⟨(R u93 Z1060 93),(R Z5189 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2123 121),Z5773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u128 128),Z7045,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R Z7745 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5317 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2310,Z6739,Z2310,Z2310⟩,⟨Z3323,Z7164,Z3323,Z3323⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨Z1560,(R (R Z5432 u96 96) u102 102),Z1560,Z1560⟩,⟨Z2487,(R Z6835 u44 44),Z2487,Z2487⟩,⟨Z3525,(R Z7316 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R Z7502 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5084 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5645 u96 96),Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z6966,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R (R Z7648 u28 28) u44 44),(R u7 Z316 7)⟩,⟨Z1115,(R Z5209 u96 96),Z1115,Z1115⟩,⟨Z2173,Z5810,Z2173,Z2173⟩,⟨(R u57 Z3020 57),Z7069,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4455 u96 96),Z7771,Z484⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5349 u90 90) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6758,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨(R u30 Z669 30),(R Z4950 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1609 30),(R Z5463 u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6858,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3616,(R Z7357 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z7541,Z87⟩,⟨Z926,(R (R Z5125 u84 84) u96 96),Z926,Z926⟩,⟨(R u7 Z1997 7),(R Z5725 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,(R Z6992 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R Z7692 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5258 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z5844,Z2217,Z2217⟩,⟨(R u121 Z3058 121),Z7107,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,Z4579,(R Z7804 u44 44),Z545⟩,⟨Z1375,(R Z5378 u90 90),Z1375,Z1375⟩,⟨Z2408,Z6778,Z2408,Z2408⟩,⟨Z3424,(R Z7250 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4990 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z6884,Z2625,Z2625⟩,⟨Z3668,Z7404,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3915,(R Z7588 u28 28),Z194⟩,⟨Z971,(R Z5158 u84 84),Z971,Z971⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5752 u102 102),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2878,(R Z7018 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),(R Z4299 u90 90),(R Z7723 u44 44),(R u71 Z370 71)⟩,⟨Z1184,Z5285,Z1184,Z1184⟩,⟨Z2238,Z6716,Z2238,Z2238⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7136 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4702,(R Z7833 u44 44),(R u76 Z589 76)⟩,⟨(R u93 Z1485 93),(R Z5396 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2446,Z6812,Z2446,Z2446⟩,⟨Z3489,(R Z7279 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z5028,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1767 36),(R (R Z5604 u96 96) u102 102),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2652,Z6904,Z2652,Z2652⟩,⟨Z3718,Z7443,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40881 ok40881)
