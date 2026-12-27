import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s20488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351439925288) (lf 155653) (lf 155653)) (node (lf 62126769446953) (lf 16643981402) (lf 62126769446953) (lf 62126769446953)) (lf 15504007363) (lf 3416479)) (node (node (lf 6346382602072256233604) (lf 125355869110316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4765294659) (lf 7453178237092054122508) (lf 4765294659) (lf 4765294659)) (lf 16175177901) (lf 1026937272333533268)) (node (node (lf 118209782145171) (lf 954868681233039424) (lf 118209782145171) (lf 118209782145171)) (node (lf 59928551661581) (lf 8560199070791429079082) (lf 59928551661581) (lf 59928551661581)) (lf 1007725) (lf 8264916049926136627228)) (node (node (lf 10625612834976808796176) (lf 131955086458956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136904298930391) (lf 3350935) (lf 8855473069064303984668))) (node (node (node (lf 7158066364012550996100) (lf 7896026213243641315372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855785096552431766) (lf 1080989262411546724) (lf 855785096552431766) (lf 855785096552431766)) (lf 61029808136231) (lf 94567060045864)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (node (lf 11953940561512599404548) (lf 8560036929110215540756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1657386792527921200) (lf 123154631229530)) (node (node (lf 972878684649324680) (lf 1008911876761583680) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16175079629) (lf 1044939579503476798) (lf 16175079629) (lf 16175079629)) (lf 1157561459784024256) (lf 7527136358968959959068)) (node (node (lf 1876131) (lf 8855446078252865290324) (lf 1876131) (lf 1876131)) (lf 104576584816600607743361050) (lf 3375445) (lf 954863182198259752))) (node (node (node (lf 188423) (lf 918828888023990316) (lf 188423) (lf 188423)) (node (lf 1556634) (lf 720652914447876108) (lf 1556634) (lf 1556634)) (lf 66527500754985) (lf 11543085063)) (node (node (lf 14161207443) (lf 963870382929657910) (lf 14161207443) (lf 14161207443)) (node (lf 12027664488512300269574) (lf 828753601236353050) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023651) (lf 15301959780)) (node (node (lf 51129505521677) (lf 8412670172889455689804) (lf 51129505521677) (lf 51129505521677)) (node (lf 1744981) (lf 1071984267011932264) (lf 1744981) (lf 1744981)) (lf 3260685) (lf 112160655638556)) (node (node (lf 1333122667527872550) (lf 1026938369496268886) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 14832803997) (lf 3514795) (lf 954875276826345512))) (node (node (node (lf 221195) (lf 963864885371519020) (lf 221195) (lf 221195)) (node (lf 35738221944865) (lf 6493929528659879837704) (lf 35738221944865) (lf 35738221944865)) (lf 109412288176133265261609034) (lf 12886007872)) (node (node (lf 1745045) (lf 1080963973644107830) (lf 1745045) (lf 1745045)) (node (lf 1908933) (lf 999900283084193824) (lf 1908933) (lf 1908933)) (lf 16577781943) (lf 864776894657396764)) (node (node (lf 4228128799) (lf 13690945612) (lf 4228128799) (lf 4228128799)) (lf 122609976533143) (lf 3391773) (lf 9150548916650155622428)) (node (node (lf 11611234445) (lf 1117010363385987158) (lf 11611234445) (lf 11611234445)) (lf 1585320401323098144) (lf 3408241) (lf 1026938369496236072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450951569448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281685164) (lf 125359358771296) (lf 131954281685164) (lf 131954281685164)) (lf 107598678076773038304280644) (lf 3539325)) (node (node (lf 81605370723245044590002182) (lf 1080958476085968940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 13624713411) (lf 8560036924712169029644) (lf 13624713411) (lf 13624713411)) (lf 1080994217999302828) (lf 116557561544788)) (node (node (lf 14563860629) (lf 8412679173491640680512) (lf 14563860629) (lf 14563860629)) (node (lf 13758980293) (lf 972878686393663536) (lf 13758980293) (lf 13758980293)) (lf 761917) (lf 8855211860285916020764)) (node (node (lf 10805813393) (lf 963886875604074580) (lf 10805813393) (lf 10805813393)) (lf 16711885015) (lf 3522881) (lf 131951865233436))) (node (node (node (lf 4630618117) (lf 7527136367765052981292) (lf 4630618117) (lf 4630618117)) (node (lf 12953526455) (lf 131956697071716) (lf 12953526455) (lf 12953526455)) (lf 9076870068535266394310) (lf 9060433960)) (node (node (lf 1187981) (lf 8412634131997808754742) (lf 1187981) (lf 1187981)) (node (lf 117111747289283) (lf 6494001593950499291158) (lf 117111747289283) (lf 117111747289283)) (lf 17248952553) (lf 1106010)) (node (node (lf 10404098780955983101962) (lf 8855464081656258527296) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1974417) (lf 1044942878038360132) (lf 1974417) (lf 1974417)) (lf 3318163) (lf 8412580074508629049372)) (node (node (lf 125355869618308) (lf 8855464092651374805076) (lf 125355869618308) (lf 125355869618308)) (lf 6241869901) (lf 3490133) (lf 100062672109608))) (node (node (node (lf 1237127) (lf 8855355984270085161004) (lf 1237127) (lf 1237127)) (node (lf 4362575901) (lf 101166210834470) (lf 4362575901) (lf 4362575901)) (lf 66528037642281) (lf 963870384875814966)) (node (node (lf 1243008891726479364) (lf 1026920777310224438) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15503777987) (lf 909828290133966874) (lf 15503777987) (lf 15503777987)) (lf 991349) (lf 136348502524010)) (node (node (lf 85837127663781805736230924) (lf 116561923440716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 102762974726246480931749908) (lf 3293455) (lf 8412670146501176623132)) (node (node (lf 94569476931722) (lf 8412724221582542372950) (lf 94569476931722) (lf 94569476931722)) (lf 53332690034775) (lf 3457381) (lf 112157300195368))) (node (node (node (lf 1269899) (lf 1026915279752085548) (lf 1269899) (lf 1269899)) (node (lf 1441187618913386528) (lf 828750301493461000) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7584194667) (lf 112159514902604)) (node (node (lf 14295408773) (lf 7822338327135587500096) (lf 14295408773) (lf 14295408773)) (node (lf 1908873) (lf 828759099599880230) (lf 1908873) (lf 1908873)) (lf 1693419988264583272) (lf 1008892084880736284)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (lf 9076770979996205891734) (lf 3244321) (lf 85769021243420)) (node (node (lf 15906218125) (lf 136353804124246) (lf 15906218125) (lf 15906218125)) (lf 141302345490593) (lf 3252619) (lf 1117010363385823272)))) (node (node (node (node (lf 1335431) (lf 131948912394280) (lf 1335431) (lf 1335431)) (node (lf 3691405331) (lf 126458870415456) (lf 3691405331) (lf 3691405331)) (lf 15906676963) (lf 963856091224653852)) (node (node (lf 1302663) (lf 131952938975276) (lf 1302663) (lf 1302663)) (node (lf 14161600707) (lf 8560081960708442816524) (lf 14161600707) (lf 14161600707)) (lf 16108085478) (lf 14227767307)) (node (node (lf 10805747849) (lf 9150548936441364922432) (lf 10805747849) (lf 10805747849)) (node (lf 5302214727) (lf 7969849220534656024624) (lf 5302214727) (lf 5302214727)) (lf 1941725) (lf 7527091322972686172188)) (node (node (lf 15101075617) (lf 1008922871206723668) (lf 15101075617) (lf 15101075617)) (lf 1777877) (lf 3211591) (lf 963864884028997672))) (node (node (node (lf 1122437) (lf 8412580083304722071596) (lf 1122437) (lf 1122437)) (node (lf 136902151184567) (lf 9150666050922397696102) (lf 136902151184567) (lf 136902151184567)) (lf 9076870068535266164902) (lf 131950455947304)) (node (node (lf 1450129) (lf 954863182601158710) (lf 1450129) (lf 1450129)) (node (lf 15369674949) (lf 7969786155846221561878) (lf 15369674949) (lf 15369674949)) (lf 958547) (lf 1080987063388209163)) (node (node (lf 10671579283) (lf 1080969471202246720) (lf 10671579283) (lf 10671579283)) (node (lf 5839167571) (lf 1071965575314260038) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 9150449837458353291292)) (node (node (lf 127005875298467) (lf 8855473099850629562452) (lf 127005875298467) (lf 127005875298467)) (lf 6510321693) (lf 3440987) (lf 954868679756480552))) (node (node (node (lf 9740061023700435124228) (lf 8265096202707324796972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11732417495893667069982) (lf 127555697860712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 136905372803303) (lf 1116992772206690358)) (node (node (lf 14295408787) (lf 1008906379203444790) (lf 14295408787) (lf 14295408787)) (node (lf 1630405) (lf 828753601639006240) (lf 1630405) (lf 1630405)) (lf 8121147495) (lf 1117024658043895920)) (node (node (lf 720662262378037388) (lf 963882477557563468) (lf 720662262378037388) (lf 720662262378037388)) (lf 972894631594852500) (lf 3162391) (lf 9150539909450900865052)) (node (node (lf 59926672416781) (lf 123159664394326) (lf 59926672416781) (lf 59926672416781)) (lf 123160269340830) (lf 3457383) (lf 1008922871206674472))) (node (node (node (lf 42334217707533) (lf 11543461932) (lf 42334217707533) (lf 42334217707533)) (node (lf 141300197695649) (lf 828759097586614280) (lf 141300197695649) (lf 141300197695649)) (lf 7584194661) (lf 112159515033676)) (node (node (lf 10256777044239291965446) (lf 918839884214009920) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 58829979639883) (lf 882806693175001126) (lf 58829979639883) (lf 58829979639883)) (lf 141303956185305) (lf 1080949679992406044)) (node (node (lf 10671579287) (lf 9150611993433217990732) (lf 10671579287) (lf 10671579287)) (lf 66526426882133) (lf 3424553) (lf 8486511165991677591580)) (node (node (lf 7449485359) (lf 125351439925338) (lf 7449485359) (lf 7449485359)) (lf 9445746397716005191840) (lf 3449251) (lf 737320)))) (node (node (node (node (lf 1597579) (lf 16643981352) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 1035953265735155812) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 1080949681536499740)) (node (node (lf 2214731789) (lf 7896071254737473241142) (lf 2214731789) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 7969903243938975268876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1974385) (lf 1080981567373705302)) (node (node (lf 14564139169) (lf 1116998268757950528) (lf 14564139169) (lf 14564139169)) (node (lf 7449731143) (lf 891817192172601406) (lf 7449731143) (lf 7449731143)) (lf 17249018049) (lf 8264961085922410414108)) (node (node (lf 1859747) (lf 14227816532) (lf 1859747) (lf 1859747)) (lf 2040025) (lf 3342663) (lf 1080958476085461032))) (node (node (node (lf 1220741) (lf 9150449846254446313516) (lf 1220741) (lf 1220741)) (node (lf 2039993) (lf 16107044970) (lf 2039993) (lf 2039993)) (lf 66527500755045) (lf 954857688062918700)) (node (node (lf 10134659219) (lf 954863183674900534) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289221) (lf 972878684648833046) (lf 117111747289221) (lf 117111747289221)) (lf 1007715) (lf 125353654567012)) (node (node (lf 18143888236557) (lf 131954281152576) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295916739) (lf 1044953873154637912) (lf 14295916739) (lf 14295916739)) (lf 3326217) (lf 8265060165114212745244)) (node (node (lf 26940786663433) (lf 1117009263874359380) (lf 26940786663433) (lf 26940786663433)) (lf 15101305045) (lf 3318163) (lf 105560230330408))) (node (node (node (lf 1188972292932182022) (lf 8855392013067104190508) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12819292319) (lf 8559919828922833928200) (lf 12819292319) (lf 12819292319)) (lf 16175145189) (lf 954868683179196480)) (node (node (lf 1286293) (lf 8855464076158700388406) (lf 1286293) (lf 1286293)) (node (lf 1908935) (lf 8560081971703559094304) (lf 1908935) (lf 1908935)) (lf 16712130791) (lf 16644104312)) (node (node (lf 990879889489035404) (lf 1026932871938129996) (lf 990879889489035404) (lf 990879889489035404)) (lf 52232775721031) (lf 3162395) (lf 8412679153700431380508)) (node (node (lf 90673421238059478307651596) (lf 8855473100950141190230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1843297) (lf 3441003) (lf 1080980466318344232))) (node (node (node (lf 81000834017446539126980612) (lf 123156845821996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1153027620231119008) (lf 972878683709308936) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7315693613) (lf 13691314252)) (node (node (lf 12282224791) (lf 954868680159297600) (lf 12282224791) (lf 12282224791)) (node (lf 13691871370) (lf 999900283486847014) (lf 13691871370) (lf 13691871370)) (lf 1121531562716496056) (lf 7527046286976412385308)) (node (node (lf 14966579351) (lf 1080976068272013388) (lf 14966579351) (lf 14966579351)) (lf 1549304248956297302) (lf 3457325) (lf 123155772080156)) (node (node (lf 35737416605737) (lf 131948912394330) (lf 35737416605737) (lf 35737416605737)) (lf 7181492323) (lf 3187075) (lf 1080987063388209192))))) (node (node (node (node (node (lf 286725) (lf 1080989262411497512) (lf 286725) (lf 286725)) (node (lf 132504104607917) (lf 8486529217773582450784) (lf 132504104607917) (lf 132504104607917)) (lf 15504007331) (lf 3441021)) (node (node (lf 7526974222789667537028) (lf 1035922479409578028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 5033730115) (lf 6494001588452941152268) (lf 5033730115) (lf 5033730115)) (lf 15906676941) (lf 1026937269984591883)) (node (node (lf 7896026205551422750854) (lf 8855392024062220468288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12249124504285601153092) (lf 855785096081817648) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1007677) (lf 8412490002516081475612)) (node (node (lf 10625756950164884652048) (lf 136353133035596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15101272279) (lf 3408193) (lf 126454307012636))) (node (node (node (lf 872488965) (lf 8264961094718503436332) (lf 872488965) (lf 872488965)) (node (lf 1107989974287311014) (lf 1117018059967381604) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 108203214782563847118798886) (lf 112159246352424)) (node (node (lf 9731940489) (lf 7822338321638029361206) (lf 9731940489) (lf 9731940489)) (node (lf 11953940565911115702276) (lf 8560081965106489327636) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16175194345) (lf 125353386082394)) (node (node (lf 972878685320429704) (lf 123158187999296) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15101173905) (lf 1071961177267748926) (lf 15101173905) (lf 15101173905)) (lf 3162371) (lf 7822284264148849655836)) (node (node (lf 1417349) (lf 123159530176596) (lf 1417349) (lf 1417349)) (lf 1810525) (lf 3391829) (lf 963870381587218472))) (node (node (node (lf 319495) (lf 8265060173910305767468) (lf 319495) (lf 319495)) (node (lf 12752076954) (lf 101164466003980) (lf 12752076954) (lf 12752076954)) (lf 66528037642341) (lf 11543085067)) (node (node (lf 14161240211) (lf 8855401025763917086774) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106338197510) (lf 828759098794573850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635) (lf 1117019160485757030)) (node (node (lf 85837127663781805736280084) (lf 954875278302806092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 51133264076869) (lf 3162383) (lf 7896161312436369653788)) (node (node (lf 1333122667058085896) (lf 117654858448982) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 14832738461) (lf 3375461) (lf 963882476215304232))) (node (node (node (lf 352267) (lf 8855401020266358947884) (lf 352267) (lf 352267)) (node (lf 1441187619047702576) (lf 828747002958528520) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 109412288176133265261609002) (lf 12885426187)) (node (node (lf 10537312389) (lf 12214681654) (lf 10537312389) (lf 10537312389)) (node (lf 1613961) (lf 1044936279357980704) (lf 1613961) (lf 1613961)) (lf 16577650871) (lf 918820090991149084)) (node (node (lf 6375612447) (lf 8412724216084984234060) (lf 6375612447) (lf 6375612447)) (lf 9076798002144061571270) (lf 3490077) (lf 117658213859356)) (node (node (lf 15906218155) (lf 14362165334) (lf 15906218155) (lf 15906218155)) (lf 15101321437) (lf 3457393) (lf 1035945568885194792)))) (node (node (node (node (lf 1106053) (lf 1080990361923141672) (lf 1106053) (lf 1106053)) (node (lf 131953275011216) (lf 1035951066711900256) (lf 131953275011216) (lf 131953275011216)) (lf 13134604257418583777378) (lf 3383707)) (node (node (lf 1187975) (lf 1116987273641803820) (lf 1187975) (lf 1187975)) (node (lf 14161584323) (lf 8560054939110678544396) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 1080980467862077524)) (node (node (lf 12416458903) (lf 8486466149786613104704) (lf 12416458903) (lf 12416458903)) (node (lf 13758980237) (lf 999900284157935664) (lf 13758980237) (lf 13758980237)) (lf 14020074998952721350716) (lf 9150359765465805717532)) (node (node (lf 15100813469) (lf 8855401042256591503444) (lf 15100813469) (lf 15100813469)) (lf 15101272277) (lf 3547567) (lf 136349911810076))) (node (node (node (lf 4630683653) (lf 7822284272944942678060) (lf 4630683653) (lf 4630683653)) (node (lf 1515703) (lf 136354743648356) (lf 1515703) (lf 1515703)) (lf 9076870068535266394278) (lf 125353386082344)) (node (node (lf 1187977) (lf 8855355989767643299894) (lf 1187977) (lf 1187977)) (node (lf 125908377182403) (lf 828753600967917590) (lf 125908377182403) (lf 125908377182403)) (lf 16175145137) (lf 737291)) (node (node (lf 85232590831888008332066826) (lf 125357211287616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16175079569) (lf 972886383511928902) (lf 16175079569) (lf 16175079569)) (lf 3449251) (lf 8486367050803601473564)) (node (node (lf 1368103) (lf 9150611997831264501844) (lf 1368103) (lf 1368103)) (lf 6241869853) (lf 3277145) (lf 1080963973643681832))) (node (node (node (lf 1368199) (lf 9150503889449974857772) (lf 1368199) (lf 1368199)) (node (lf 4094009373) (lf 101166881873968) (lf 4094009373) (lf 4094009373)) (lf 13282196226605860028456) (lf 1008906378532012043)) (node (node (lf 1243039678521843716) (lf 12214550582) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 15503909063) (lf 999900282681540634) (lf 15503909063) (lf 15503909063)) (lf 958565) (lf 1106026)) (node (node (lf 88521223397525) (lf 963882476483821644) (lf 88521223397525) (lf 88521223397525)) (lf 102762974726248130400518164) (lf 3178773) (lf 8486457122796149047324)) (node (node (lf 1417261) (lf 8486511197877514797142) (lf 1417261) (lf 1417261)) (lf 53332690034719) (lf 3506533) (lf 1080976068271767592))) (node (node (node (lf 1400971) (lf 94565114265644) (lf 1400971) (lf 1400971)) (node (lf 106115691323553) (lf 8560009900915381501960) (lf 106115691323553) (lf 106115691323553)) (lf 7315742821) (lf 1008918476045942860)) (node (node (lf 1237015) (lf 918839883140268096) (lf 1237015) (lf 1237015)) (node (lf 1044953874094915720) (lf 7305703377987562766374) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1693419988264583256) (lf 1026906483658653724)) (node (node (lf 10805829783) (lf 8486529206778466173004) (lf 10805829783) (lf 10805829783)) (lf 9076798002144061472918) (lf 3277089) (lf 1080949679992815644)) (node (node (lf 1062946280693907596) (lf 1026943867054456922) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101304993) (lf 3375481) (lf 14362001448)))) (node (node (node (node (lf 1597575) (lf 868392) (lf 1597575) (lf 1597575)) (node (lf 1515669) (lf 15033253984) (lf 1515669) (lf 1515669)) (lf 15906709733) (lf 1026906486007955484)) (node (node (lf 86871083401350) (lf 136350985551916) (lf 86871083401350) (lf 86871083401350)) (node (lf 15235342531) (lf 909828289194442764) (lf 15235342531) (lf 15235342531)) (lf 1966319) (lf 1008923973335646294)) (node (node (lf 12416458901) (lf 117660629778496) (lf 12416458901) (lf 12416458901)) (node (lf 6375989323) (lf 8560181059691454447664) (lf 6375989323) (lf 6375989323)) (lf 17181802716) (lf 7822239228152575868956)) (node (node (lf 8265006124671624773776) (lf 1026937269984641108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16711950553) (lf 3227975) (lf 1008900880973791272))) (node (node (node (lf 10000375941) (lf 8486367059599694495788) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (lf 9076870067985174806694) (lf 136348502523944)) (node (node (lf 1204243) (lf 8265096208204882935862) (lf 1204243) (lf 1204243)) (node (lf 14295801989) (lf 8560081966206000955414) (lf 14295801989) (lf 14295801989)) (lf 1007735) (lf 1117015861950873696)) (node (node (lf 711654513434574986) (lf 1116998268758081600) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6107603027) (lf 999910180299456586) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 105563585773596)) (node (node (lf 100066766635142) (lf 9150621005030519259220) (lf 100066766635142) (lf 100066766635142)) (lf 6241820749) (lf 3473755) (lf 963875879145439272))) (node (node (node (lf 1188959098322862084) (lf 8412670155297269645356) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953575607) (lf 6124949611188743929864) (lf 12953575607) (lf 12953575607)) (lf 16175145191) (lf 12214919222)) (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (node (lf 14564253893) (lf 7969741125347505913888) (lf 14564253893) (lf 14564253893)) (lf 8121147479) (lf 16107233392)) (node (node (lf 990879889489084564) (lf 8855401037858544992332) (lf 990879889489084564) (lf 990879889489084564)) (lf 990909030104334484) (lf 3211543) (lf 116558702215196)) (node (node (lf 11068316686594672508940) (lf 8855464093750886432854) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 15034212510) (lf 3342697) (lf 1026937269984591912))) (node (node (node (lf 42334217805837) (lf 8486511174787770613804) (lf 42334217805837) (lf 42334217805837)) (node (lf 141300197630113) (lf 7305703361494888349704) (lf 141300197630113) (lf 141300197630113)) (lf 7584194637) (lf 1080976069815566412)) (node (node (lf 10671546515) (lf 8855355995265201438784) (lf 10671546515) (lf 10671546515)) (node (lf 58829979607107) (lf 891813892429758502) (lf 58829979607107) (lf 58829979607107)) (lf 1153058410315186392) (lf 10469310492)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (lf 66526963769431) (lf 3457321) (lf 1008892085552283676)) (node (node (lf 7449468967) (lf 1080989262411497562) (lf 7449468967) (lf 7449468967)) (lf 1859683) (lf 3473785) (lf 1026943867054456872)))) (node (node (node (node (lf 1335443) (lf 7084369473998944649260) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 8855473108646722584676) (lf 105015777091751) (lf 105015777091751)) (lf 61029942616135) (lf 1080949679992307723)) (node (node (lf 3288473613) (lf 8265006136212335362102) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 8560199054298754662412) (lf 1613893) (lf 1613893)) (lf 1657386792662171752) (lf 1117010364392734806)) (node (node (lf 828750302433935496) (lf 12885639232) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1843405) (lf 909831590682116158) (lf 1843405) (lf 1843405)) (lf 17248952545) (lf 8412535038512355262492)) (node (node (lf 11476983971) (lf 8412724220483030745172) (lf 11476983971) (lf 11476983971)) (lf 52232909840411) (lf 3162443) (lf 1116987273641295912))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (node (lf 16711688377) (lf 16643981418) (lf 16711688377) (lf 16711688377)) (lf 57731273498665) (lf 94565113888779)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172895966150788) (lf 999900282413105174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1007699) (lf 1080989263955099748)) (node (node (lf 18143888187405) (lf 136352327729216) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295916691) (lf 1071975470918910040) (lf 14295916691) (lf 14295916691)) (lf 3178765) (lf 8412634117704157593628)) (node (node (lf 57727649128487) (lf 14227947604) (lf 57727649128487) (lf 57727649128487)) (lf 15101305037) (lf 3408225) (lf 1080969471201902632))) (node (node (node (lf 1187977) (lf 116559775957036) (lf 1187977) (lf 1187977)) (node (lf 105565935550622) (lf 6124985639985762959368) (lf 105565935550622) (lf 105565935550622)) (lf 16712016101) (lf 963875882433953856)) (node (node (lf 14295474325) (lf 125356540198966) (lf 14295474325) (lf 14295474325)) (node (lf 1630345) (lf 855785095008075808) (lf 1630345) (lf 1630345)) (lf 16712130775) (lf 16643981323)) (node (node (lf 1302559) (lf 112157300310092) (lf 1302559) (lf 1302559)) (lf 52232775720983) (lf 3195163) (lf 8486466129995403804700)) (node (node (lf 11068532865973856059404) (lf 9150621006130030886998) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 53332690018337) (lf 3457387) (lf 1117009263874179112))) (node (node (node (lf 95118293049477) (lf 1026915280154820652) (lf 95118293049477) (lf 95118293049477)) (node (lf 1153027620231053472) (lf 999900281473581064) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7315497005) (lf 13690830859)) (node (node (lf 14429708439) (lf 8265096213702441074752) (lf 14429708439) (lf 14429708439)) (node (lf 13624688778) (lf 1044936279760633894) (lf 13624688778) (lf 13624688778)) (lf 1153058409375531192) (lf 7822194192156302082076)) (node (node (lf 14966841503) (lf 1117004865827848268) (lf 14966841503) (lf 14966841503)) (lf 123709622509781) (lf 3506477) (lf 1026906484061798428)) (node (node (lf 62125695672361) (lf 136347495776346) (lf 62125695672361) (lf 62125695672361)) (lf 15504023779) (lf 3219847) (lf 1117015860944044072))))) (node (node (node (node (node (lf 548869) (lf 1117018059967332392) (lf 548869) (lf 548869)) (node (lf 132504104607889) (lf 1026943867457142880) (lf 132504104607889) (lf 132504104607889)) (lf 1876069) (lf 3473789)) (node (node (lf 7527046280383705464964) (lf 8855473077860397006892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 5033746499) (lf 828753600296828940) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 1035944471588290644)) (node (node (lf 10805764245) (lf 116561118134336) (lf 10805764245) (lf 10805764245)) (node (lf 12249124504285601153036) (lf 891813893100847152) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 893021) (lf 8486276978811053899804)) (node (node (lf 123705863954589) (lf 963886874530332756) (lf 123705863954589) (lf 123705863954589)) (lf 16711885015) (lf 3440961) (lf 1080949679992946716))) (node (node (node (lf 4630585349) (lf 8855256905078282829868) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974287310998) (lf 15301689444) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 108203214755541699262988326) (lf 116557292929064)) (node (node (lf 10805715085) (lf 918834385582129206) (lf 10805715085) (lf 10805715085)) (node (lf 14295802051) (lf 6493974572352735019030) (lf 14295802051) (lf 14295802051)) (lf 16175194289) (lf 125351037190155)) (node (node (lf 972878685320413320) (lf 8486529200181396406336) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1974497) (lf 909834889216999492) (lf 1974497) (lf 1974497)) (lf 3187075) (lf 7896071240443822080028)) (node (node (lf 1876141) (lf 8486529211176512684116) (lf 1876141) (lf 1876141)) (lf 6510321755) (lf 3424597) (lf 1026920777309929512))) (node (node (node (lf 581639) (lf 8412634126500250615852) (lf 581639) (lf 581639)) (node (lf 1392794) (lf 972854493581082636) (lf 1392794) (lf 1392794)) (lf 62129454227497) (lf 954863185621057590)) (node (node (lf 945840594210685075) (lf 117659958689846) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12027736550504384708614) (lf 855785094605422618) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859795) (lf 15436144742)) (node (node (lf 85837127663781805736280076) (lf 8855392030659290234956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102762974726248130400632900) (lf 3244303) (lf 954848888949997596)) (node (node (lf 1400875) (lf 1117010363385856086) (lf 1400875) (lf 1400875)) (lf 1008927826794610844) (lf 3391845) (lf 1008918473160097832))) (node (node (node (lf 614411) (lf 9150548925446248644652) (lf 614411) (lf 614411)) (node (lf 1441187619047702560) (lf 6125039683181291503624) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 109412288167125515646877738) (lf 954875280248963148)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (node (lf 15637979273) (lf 1071957877122252832) (lf 15637979273) (lf 15637979273)) (lf 2039929) (lf 954848888546983964)) (node (node (lf 2080595991) (lf 1008918473831350348) (lf 2080595991) (lf 2080595991)) (lf 8191327264458147414166) (lf 3522845) (lf 1008892084881145884)) (node (node (lf 11879686285) (lf 9150666042126304673878) (lf 11879686285) (lf 11879686285)) (lf 17248821471) (lf 3482023) (lf 117654858416168)))) (node (node (node (node (lf 1204357) (lf 1117019159478976552) (lf 1204357) (lf 1204357)) (node (lf 131954281685136) (lf 8855473106447699329120) (lf 131954281685136) (lf 131954281685136)) (lf 13134604257418382426180) (lf 85764591550475)) (node (node (lf 1302673) (lf 11543593004) (lf 1302673) (lf 1302673)) (node (lf 15235326147) (lf 828759097855049740) (lf 15235326147) (lf 15235326147)) (lf 62129856929895) (lf 1117009264881107028)) (node (node (lf 12416376969) (lf 963875880487796800) (lf 12416376969) (lf 12416376969)) (node (lf 13758931085) (lf 1044936280431722544) (lf 13758931085) (lf 13758931085)) (lf 2105581) (lf 94568469331996)) (node (node (lf 123708011454621) (lf 9150548947436481200212) (lf 123708011454621) (lf 123708011454621)) (lf 15101272277) (lf 3195205) (lf 864785690750451752))) (node (node (node (lf 9463472261) (lf 7896071249239915102252) (lf 9463472261) (lf 9463472261)) (node (lf 16711622839) (lf 1080990361923174502) (lf 16711622839) (lf 16711622839)) (lf 8781695141208057757862) (lf 125351036780555)) (node (node (lf 11879587985) (lf 112162400469046) (lf 11879587985) (lf 11879587985)) (node (lf 14295867589) (lf 8560036930209727168534) (lf 14295867589) (lf 14295867589)) (lf 17248952497) (lf 1138778)) (node (node (lf 10671595675) (lf 8855473088855513284672) (lf 10671595675) (lf 10671595675)) (node (lf 131956429389968) (lf 999907981276201030) (lf 131956429389968) (lf 131956429389968)) (lf 3482023) (lf 864776897476165660)) (node (node (lf 56628540153895) (lf 125358553464916) (lf 56628540153895) (lf 56628540153895)) (lf 6510321749) (lf 3359067) (lf 12214255656))) (node (node (node (lf 1630343) (lf 112161729380396) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 101166881923120) (lf 1564735) (lf 1564735)) (lf 132506789404901) (lf 1008906381418037302)) (node (node (lf 10537312403) (lf 8412724203990356328502) (lf 10537312403) (lf 10537312403)) (node (lf 127008023044291) (lf 1044936278955327514) (lf 127008023044291) (lf 127008023044291)) (lf 958549) (lf 868363)) (node (node (lf 86322065875085) (lf 8265105227498765598796) (lf 86322065875085) (lf 86322065875085)) (lf 990910679573217476) (lf 3227925) (lf 954848890023739420)) (node (node (lf 26941055131661) (lf 1008923971389489238) (lf 26941055131661) (lf 26941055131661)) (lf 123710025162911) (lf 3539301) (lf 13690830888))) (node (node (node (lf 1663115) (lf 1080958476085837868) (lf 1663115) (lf 1663115)) (node (lf 141300197744817) (lf 6494001586253917896712) (lf 141300197744817) (lf 141300197744817)) (lf 7315742797) (lf 1026932874287022156)) (node (node (lf 10256632915856606773254) (lf 8265060184905422045248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1663051) (lf 7969786164642314584102) (lf 1663051) (lf 1663051)) (lf 1693419988130267224) (lf 1035913683047612444)) (node (node (lf 12819112095) (lf 1026932872340865100) (lf 12819112095) (lf 12819112095)) (lf 1777753) (lf 3162407) (lf 10469720092)) (node (node (lf 3288719403) (lf 123152416637018) (lf 3288719403) (lf 3288719403)) (lf 15101272225) (lf 3408249) (lf 125351037190184)))) (node (node (node (node (lf 1204363) (lf 1117024657037197352) (lf 1204363) (lf 1204363)) (node (lf 1507476) (lf 131956428636256) (lf 1507476) (lf 1507476)) (lf 15906676933) (lf 1035913685262712860)) (node (node (lf 1187857) (lf 7527136373262611120182) (lf 1187857) (lf 1187857)) (node (lf 14161633475) (lf 999900281742016524) (lf 14161633475) (lf 14161633475)) (lf 16108085478) (lf 1026938371845161046)) (node (node (lf 14563942549) (lf 1026926274868363328) (lf 14563942549) (lf 14563942549)) (node (lf 7449731147) (lf 8560262124484747264048) (lf 7449731147) (lf 7449731147)) (lf 17249018097) (lf 7896026204447548293148)) (node (node (lf 1368227) (lf 116555346821204) (lf 1368227) (lf 1368227)) (lf 1843417) (lf 3260743) (lf 1035922479140667432))) (node (node (node (lf 1155205) (lf 864785693569187884) (lf 1155205) (lf 1155205)) (node (lf 1581241) (lf 136354877866086) (lf 1581241) (lf 1581241)) (lf 1908841) (lf 1105960)) (node (node (lf 1812111379) (lf 8412670160794827784246) (lf 1812111379) (lf 1812111379)) (node (lf 15369543813) (lf 855785094336987158) (lf 15369543813) (lf 15369543813)) (lf 974947) (lf 15033491552)) (node (node (lf 1286173) (lf 12885770304) (lf 1286173) (lf 1286173)) (node (lf 6107619411) (lf 1044946176573243466) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 7822338307344378200092)) (node (node (lf 126455045701766) (lf 126458065109076) (lf 126455045701766) (lf 126455045701766)) (lf 6241820701) (lf 3490139) (lf 1008911876090232872))) (node (node (node (lf 9740061023700435124228) (lf 8486457131592242069548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953575583) (lf 6493884492663606050824) (lf 12953575583) (lf 12953575583)) (lf 16712016103) (lf 12214255627)) (node (node (lf 117108525670547) (lf 8486529194683838267446) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277897) (lf 8560036935707285307424) (lf 13356277897) (lf 13356277897)) (lf 8121147447) (lf 16107044875)) (node (node (lf 990879889489084556) (lf 117661435084876) (lf 990879889489084556) (lf 990879889489084556)) (lf 990910679573102740) (lf 3227927) (lf 963856088204754972)) (node (node (lf 11068532865974057410602) (lf 9150611998930776129622) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 123160269340830) (lf 3359083) (lf 1035944469373550632))) (node (node (node (lf 80999653353768227677749252) (lf 1008900881645305900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 869299194036617376) (lf 855785093397463048) (lf 869299194036617376) (lf 869299194036617376)) (lf 7584194605) (lf 1117004866834595916)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 99739700883462732043010058) (lf 909828290939273254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1153058410315186360) (lf 6715389547731715719196)) (node (node (lf 14966579355) (lf 8855473095452583051340) (lf 14966579355) (lf 14966579355)) (lf 66526963769429) (lf 3391789) (lf 8855446047466539712540)) (node (node (lf 7449600047) (lf 15301640282) (lf 7449600047) (lf 7449600047)) (lf 6913040483) (lf 3506553) (lf 1035951066443415592)))) (node (node (node (node (lf 1597587) (lf 7527091331768779194412) (lf 1597587) (lf 1597587)) (node (lf 101717107859607) (lf 9150621013826612281444) (lf 101717107859607) (lf 101717107859607)) (lf 61029942616103) (lf 10470088732)) (node (node (lf 2214731785) (lf 8412580088802280210486) (lf 2214731785) (lf 2214731785)) (node (lf 55531042086981) (lf 6494001592850987663380) (lf 55531042086981) (lf 55531042086981)) (lf 13577312605488510992432) (lf 14362402902)) (node (node (lf 972865490509791368) (lf 8412724209487914467392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1974477) (lf 972881985465417790) (lf 1974477) (lf 1974477)) (lf 17248952513) (lf 8486322014807327686684)) (node (node (lf 15235080355) (lf 8486511196778003169364) (lf 15235080355) (lf 15235080355)) (lf 104576584825608357357961290) (lf 3457357) (lf 11543085096))) (node (node (node (lf 1613957) (lf 7822338316140471222316) (lf 1613957) (lf 1613957)) (node (lf 12819194011) (lf 136355548954736) (lf 12819194011) (lf 12819194011)) (lf 66528037642343) (lf 94567328989228)) (node (node (lf 14161191059) (lf 8265105215404137693238) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 1044936278686892054) (lf 1630279) (lf 1630279)) (lf 811091) (lf 15301927012)) (node (node (lf 33537319477269) (lf 954875277229064268) (lf 33537319477269) (lf 33537319477269)) (node (lf 14430134467) (lf 1044957171689521246) (lf 14430134467) (lf 14430134467)) (lf 3195149) (lf 918820093004709916)) (node (node (lf 57727112241161) (lf 131955623329876) (lf 57727112241161) (lf 57727112241161)) (lf 15101304989) (lf 3440993) (lf 1116998268757737512))) (node (node (node (lf 1138699) (lf 8265105209906579554348) (lf 1138699) (lf 1138699)) (node (lf 1581121) (lf 6493920521460625080328) (lf 1581121) (lf 1581121)) (lf 16712081641) (lf 1026926277485690944)) (node (node (lf 1220741) (lf 8855473083357955145782) (lf 1220741) (lf 1220741)) (node (lf 15637995657) (lf 891813892027105312) (lf 15637995657) (lf 15637995657)) (lf 16712130743) (lf 16644137080)) (node (node (lf 2214846491) (lf 1080976068271882316) (lf 2214846491) (lf 2214846491)) (lf 48934106488855) (lf 3244315) (lf 963856089278496796)) (node (node (lf 11068532865974057410572) (lf 126458199326806) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 1585320401457348696) (lf 3506539) (lf 14227767336))) (node (node (node (lf 112710479093893) (lf 8855464070661142249516) (lf 112710479093893) (lf 112710479093893)) (node (lf 1153027619828400288) (lf 1044936277747367944) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16175177957) (lf 963886877550231636)) (node (node (lf 14429905047) (lf 8412670166292385923136) (lf 14429905047) (lf 14429905047)) (node (lf 1679437) (lf 1071957877524906022) (lf 1679437) (lf 1679437)) (lf 1007723) (lf 7895981168451274506268)) (node (node (lf 1318945) (lf 13691076684) (lf 1318945) (lf 1318945)) (lf 14564384981) (lf 3522861) (lf 8855464061865049227292)) (node (node (lf 62126769446957) (lf 868442) (lf 62126769446957) (lf 62126769446957)) (lf 15369789635) (lf 3375485) (lf 15033172008))))) (node (node (node (node (node (lf 548899) (lf 15301640232) (lf 548899) (lf 548899)) (node (lf 105564995944592) (lf 8855464099248444571744) (lf 105564995944592) (lf 105564995944592)) (lf 59930430971973) (lf 3506557)) (node (node (lf 7527046286980976582794) (lf 126455380754476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 13356277955) (lf 8191102043237306908684) (lf 13356277955) (lf 13356277955)) (lf 15906480301) (lf 116557293109332)) (node (node (lf 10134659209) (lf 8265105220901695832128) (lf 10134659209) (lf 10134659209)) (node (lf 100344827939107644646129676) (lf 909828291610361904) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 892989) (lf 774704904928591900)) (node (node (lf 12953329823) (lf 8412679184486756958292) (lf 12953329823) (lf 12953329823)) (lf 1777879) (lf 3473729) (lf 10469851164))) (node (node (node (lf 1409392645) (lf 100067101294636) (lf 1409392645) (lf 1409392645)) (node (lf 1107986675685179542) (lf 9150666049822886068324) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 131407143297191) (lf 117656804573224)) (node (node (lf 11879456909) (lf 8265060179407863906358) (lf 11879456909) (lf 11879456909)) (node (lf 15369543875) (lf 828750302432985110) (lf 15369543875) (lf 15369543875)) (lf 16175177961) (lf 9329000538)) (node (node (lf 1269787) (lf 1026926275271098432) (lf 1269787) (lf 1269787)) (node (lf 1843345) (lf 999906881764573252) (lf 1843345) (lf 1843345)) (lf 3252619) (lf 8265006121918684200988)) (node (node (lf 1876101) (lf 1026937270387376212) (lf 1876101) (lf 1876101)) (lf 6241869909) (lf 3473749) (lf 1035927976698888232))) (node (node (node (lf 1122439) (lf 918828889097732140) (lf 1122439) (lf 1122439)) (node (lf 4362575917) (lf 101166210785318) (lf 4362575917) (lf 4362575917)) (lf 66527500738601) (lf 954863185889493046)) (node (node (lf 1220629) (lf 1008906378532306998) (lf 1220629) (lf 1220629)) (node (lf 14430036163) (lf 882806692369694746) (lf 14430036163) (lf 14430036163)) (lf 16510632146) (lf 15435874315)) (node (node (lf 85837127663780156267462668) (lf 9150539935839179931724) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 102762974726248130400632852) (lf 3260687) (lf 8265096193911231774748)) (node (node (lf 11611234467) (lf 14362034262) (lf 11611234467) (lf 11611234467)) (lf 1826911) (lf 3424613) (lf 1026932871938015272))) (node (node (node (lf 1155211) (lf 117659287601196) (lf 1155211) (lf 1155211)) (node (lf 11806208975238779502624) (lf 6493974564656153624584) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1941613) (lf 112159246467148)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (node (lf 1908953) (lf 828755801064947750) (lf 1908953) (lf 1908953)) (lf 13872496543863466164312) (lf 963856087935942684)) (node (node (lf 6375596059) (lf 8855446073854818779212) (lf 6375596059) (lf 6375596059)) (lf 9076798002144061571222) (lf 3178785) (lf 1026906483659063324)) (node (node (lf 15906250925) (lf 131955757547606) (lf 15906250925) (lf 15906250925)) (lf 15101321377) (lf 3391859) (lf 1080981565829988392)))) (node (node (node (node (lf 1597573) (lf 15435874344) (lf 1597573) (lf 1597573)) (node (lf 3691405347) (lf 9150621011627589025888) (lf 3691405347) (lf 3691405347)) (lf 13134604257418583777348) (lf 954848891969896476)) (node (node (lf 1302667) (lf 9150666019036560490540) (lf 1302667) (lf 1302667)) (node (lf 13624729795) (lf 8191147079233580695564) (lf 13624729795) (lf 13624729795)) (lf 16108085478) (lf 14228185172)) (node (node (lf 14564139159) (lf 8855401031261475225664) (lf 14564139159) (lf 14564139159)) (node (lf 8707854107422429315212) (lf 1071957878195994672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105565) (lf 7084369465202851627036)) (node (node (lf 12953329809) (lf 117661971955796) (lf 12953329809) (lf 12953329809)) (lf 16711885013) (lf 3162439) (lf 954857684640038952))) (node (node (node (lf 10000343173) (lf 8265006130714777223212) (lf 10000343173) (lf 10000343173)) (node (lf 12953526455) (lf 15435907174) (lf 12953526455) (lf 12953526455)) (lf 9076843046387410583718) (lf 126452897726504)) (node (node (lf 1319057) (lf 7896161326730020814902) (lf 1319057) (lf 1319057)) (node (lf 15369609413) (lf 828759098526138390) (lf 15369609413) (lf 15369609413)) (lf 958563) (lf 1026943869671735392)) (node (node (lf 10537361555) (lf 126456722931776) (lf 10537361555) (lf 10537361555)) (node (lf 1728595) (lf 1044943977549987910) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 8855301932278463594524)) (node (node (lf 88859811084653856798556166) (lf 1035944469642133588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510321741) (lf 3391835) (lf 918839882200645672))) (node (node (node (lf 1122313) (lf 7896161321232462676012) (lf 1122313) (lf 1122313)) (node (lf 35738356211759) (lf 1044931878828441648) (lf 35738356211759) (lf 35738356211759)) (lf 15638257893) (lf 1080963973643681803)) (node (node (lf 1220755) (lf 8486511180285328752694) (lf 1220755) (lf 1220755)) (node (lf 1035945575395639430) (lf 6494001599448057430048) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023543) (lf 1138794)) (node (node (lf 88521223348365) (lf 8412679180088710447180) (lf 88521223348365) (lf 88521223348365)) (lf 990910679573217428) (lf 3277077) (lf 8855392004271011168284)) (node (node (lf 33538124898317) (lf 8855446079352376918102) (lf 33538124898317) (lf 33538124898317)) (lf 15034212566) (lf 3359079) (lf 963886874261880872))) (node (node (node (lf 1155085) (lf 1116987273641672748) (lf 1155085) (lf 1155085)) (node (lf 106115288670369) (lf 828753600028393480) (lf 106115288670369) (lf 106115288670369)) (lf 7315742765) (lf 1035940073541779532)) (node (node (lf 10256777031044682629126) (lf 8412634137495366893632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 58829979623499) (lf 855785095410728998) (lf 58829979623499) (lf 58829979623499)) (lf 141303956300009) (lf 85769020833820)) (node (node (lf 14966595743) (lf 8855464088253328293964) (lf 14966595743) (lf 14966595743)) (lf 53332287348821) (lf 3309863) (lf 8412724189696705167388)) (node (node (lf 4228259887) (lf 15033172058) (lf 4228259887) (lf 4228259887)) (lf 17248821409) (lf 3424633) (lf 7114276904)))) (node (node (node (node (lf 1335435) (lf 16107044904) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 1062977070778040516) (lf 85771235967004)) (node (node (lf 1140957193) (lf 7822284278442500816950) (lf 1140957193) (lf 1140957193)) (node (lf 15235375299) (lf 1044936278015803404) (lf 15235375299) (lf 15235375299)) (lf 1958118) (lf 1035945571099918422)) (node (node (lf 14563844233) (lf 105560230543424) (lf 14563844233) (lf 14563844233)) (node (lf 6375989319) (lf 882809992917844030) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 819740900128636956)) (node (node (lf 1400995) (lf 1117009263874228308) (lf 1400995) (lf 1400995)) (lf 16711950553) (lf 3293511) (lf 94565113888808))) (node (node (node (lf 13221601413) (lf 8855301941074556616748) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 1117024657037197418) (lf 16711688377) (lf 16711688377)) (lf 62129454243941) (lf 327691)) (node (node (lf 1812127763) (lf 8486457137089800208438) (lf 1812127763) (lf 1812127763)) (node (lf 125908377247941) (lf 891813891356016662) (lf 125908377247941) (lf 125908377247941)) (lf 974931) (lf 15033171979)) (node (node (lf 18143888236565) (lf 9150666030031676768320) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430150867) (lf 999917876880851032) (lf 14430150867) (lf 14430150867)) (lf 3260681) (lf 7896125283639350624284)) (node (node (lf 126456052375686) (lf 1080980466318524500) (lf 126456052375686) (lf 126456052375686)) (lf 6241755165) (lf 3539291) (lf 1035933474257109032))) (node (node (node (lf 1188972292462395396) (lf 954857686116761644) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106115691372703) (lf 8190984947447971807240) (lf 106115691372703) (lf 106115691372703)) (lf 136905372803301) (lf 12214951990)) (node (node (lf 14295408787) (lf 1026920777712959542) (lf 14295408787) (lf 14295408787)) (node (lf 1777863) (lf 828759099197227040) (lf 1777863) (lf 1777863)) (lf 7986798647) (lf 16643981319)) (node (node (lf 990878240020267148) (lf 1008918473160212556) (lf 990878240020267148) (lf 990878240020267148)) (lf 1761367) (lf 3277079) (lf 8265105201110486532124)) (node (node (lf 11068532859376786292748) (lf 125358687682646) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14967029918) (lf 3391851) (lf 116555346772008))) (node (node (node (lf 81000833945388945089052676) (lf 8855446056262632734764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1153027620231119024) (lf 891813890416492552) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7315693645) (lf 1117004867103031372)) (node (node (lf 14429642899) (lf 7896161332227578953792) (lf 14429642899) (lf 14429642899)) (node (lf 112163810721930) (lf 972878685722574886) (lf 112163810721930) (lf 112163810721930)) (lf 1153058410315055288) (lf 7084324429206577840156)) (node (node (lf 12819095703) (lf 126457528238156) (lf 12819095703) (lf 12819095703)) (lf 1549291054346977364) (lf 3440941) (lf 9150593952646429409308)) (node (node (lf 1450033) (lf 15435874394) (lf 1450033) (lf 1450033)) (lf 7181475939) (lf 3539321) (lf 123152416636968)))) (node (node (node (node (lf 1597603) (lf 7822239236948668891180) (lf 1597603) (lf 1597603)) (node (lf 135802505322663) (lf 126459138850916) (lf 135802505322663) (lf 135802505322663)) (lf 57731273252903) (lf 10469212171)) (node (node (lf 3288473609) (lf 8486367065097252634678) (lf 3288473609) (lf 3288473609)) (node (lf 55531042021381) (lf 828753600833699860) (lf 55531042021381) (lf 55531042021381)) (lf 1657386792662171696) (lf 14362001419)) (node (node (lf 972878685320429716) (lf 8486511185782886891584) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1679505) (lf 999903583229689918) (lf 1679505) (lf 1679505)) (lf 17248821441) (lf 100066027552796)) (node (node (lf 1417379) (lf 1008922871877861460) (lf 1417379) (lf 1417379)) (lf 104576584825608357357961242) (lf 3490125) (lf 918834384642424872))) (node (node (node (lf 73735) (lf 7896125292435443646508) (lf 73735) (lf 73735)) (node (lf 1556650) (lf 792708309462679560) (lf 1556650) (lf 1556650)) (lf 62129454243881) (lf 1080958477629521964)) (node (node (lf 10403111059) (lf 8412679167994082541622) (lf 10403111059) (lf 10403111059)) (node (lf 56630687883331) (lf 1071957876451164182) (lf 56630687883331) (lf 56630687883331)) (lf 111830139851395718072385586) (lf 15301640203)) (node (node (lf 33537319477261) (lf 8265096220299510841420) (lf 33537319477261) (lf 33537319477261)) (node (lf 14430134419) (lf 1071978769453793374) (lf 14430134419) (lf 14430134419)) (lf 3244301) (lf 8855355975473992138780)) (node (node (lf 57727649128457) (lf 136353669906516) (lf 57727649128457) (lf 57727649128457)) (lf 14832804045) (lf 3490145) (lf 12885426216))) (node (node (node (lf 106507) (lf 8412679162496524402732) (lf 106507) (lf 106507)) (node (lf 35738356162593) (lf 8559955857719852957704) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 105562445267008)) (node (node (lf 14295408773) (lf 126456051843126) (lf 14295408773) (lf 14295408773)) (node (lf 1777861) (lf 972878685319921696) (lf 1777861) (lf 1777861)) (lf 16577781975) (lf 774704900767809564)) (node (node (lf 2214846487) (lf 1117004865827717196) (lf 2214846487) (lf 2214846487)) (lf 52232641372183) (lf 3375389) (lf 8855401011470265925660)) (node (node (lf 11879686315) (lf 1080981565830152278) (lf 11879686315) (lf 11879686315)) (lf 12986944728738600517664) (lf 3285391) (lf 1008923970718318632))) (node (node (node (lf 112711552966797) (lf 9150611975841031946284) (lf 112711552966797) (lf 112711552966797)) (node (lf 1597507) (lf 1071957875511640072) (lf 1597507) (lf 1597507)) (lf 16175177933) (lf 1008922873824018516)) (node (node (lf 118208171532435) (lf 8486457142587358347328) (lf 118208171532435) (lf 118208171532435)) (node (lf 42336231399437) (lf 1044936280029069354) (lf 42336231399437) (lf 42336231399437)) (lf 1007707) (lf 774704903854850076)) (node (node (lf 53330676293661) (lf 9150666036628746534988) (lf 53330676293661) (lf 53330676293661)) (lf 14564384981) (lf 3309887) (lf 125354795368476)) (node (node (lf 35737416572945) (lf 16107044954) (lf 35737416572945) (lf 35737416572945)) (lf 15369789603) (lf 3391869) (lf 1035953265466703912))))))
set_option maxRecDepth 524288 in
private def p20488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7a5ffc46b17fd307e2cb85c5081212f41a24c1d88b2105a60dc2b118330cdc1a84c1785620d5260ac6030baa1192609c337069d304627180fd0449303e2b1860497170ac45c54c0d8b7616f42cb8c0b8bd20d1c25b84ea98130ffc1fe802097fb0ec45fe4bcb86ea0d1c063815902fa0f822bfc3a70afd09965e58264980f17a45aa4c0583fa0762601cbc709cd30062ce85b297ff01940318bf497fb018402f8bfb849205fc0a24bf9979e16c45fbc5e909d52fd61fb846497e7147c289457f86660e822aec03701051526057855c84a30b0c5f2805083df07bc12f85490afe09425f8c3bd02b12fbe016808297db121c1874bdb96fa2e040c94bd582f60f525b0c06702ad0a4e1498291098d2d4e0b6809296a302c45ea4b4580a6182e29f80768abb0f9c0c945278252149c2ae460984aa024a303c47f16e118061be8337177517fe14082c08bf705ec5ef45f98172040a2a5c1770092024a254c4a9094e144a0ccc19903510a1e14382ce8193152c06445f181520c34042428d8a1616241324079851a0a2c263404580be01e2002c04500090dae06e836a8bcb017c5ed4051807e014202bc03f00ad014e01f805288cb13f4232446389fa118a230c4fd08c10e7627f839c881b132c206412980c204a2095c06102550b1602282c485870114161407580be01d2160c045058106be02181ae81df010407740f1808203c217ac06505e901de02f8076869713341a54349899a0d221a3c4cd068d13a626484e8874313fc1d0439f89fe0e7a2efc4ff16c113b626484ec868b13341a245db96a62d422e3c2471689103e265840e8813132c204440b8996102a2b8c5f10ae117062f885c68b3718042ff45758c0215d22b0c6010ac100262fc80088b1717e42cd45898b1616222bec58b0af915962c585648b7f17042df45b58b8216d22d4c5c10b51167e2e0859e8ac717042b145d58bca176a2e8c5e50ba116762f2859c8b9317942e445d38c1617522e7c60b0b9d16062c085d28b57177c2d5456b8bbe15aa2c6c5fb0b19142e304850a8c0b181c28545ff8bfe142a2fec5fd0a15180e302850a8a47180c28540098a460022076c04101d904de0ae8136979f13fc5e74b938a2a2e4a042c067010906ce02581b2836b012c0da41b7809606da0e4c06b0391040e02481028107019c041408180ce0202043c067010d2d5e0348b56826701a4099413780c202d409b81288af317942bc45b98a3e0eea167c04d059d15fe2dc857e8ab317e42ac4beb817600825f4c1950351151e07d83688a4b0b2c1b440898a8e022203cc52500f1153e2ef854e97cf123440b4be58b1e14c25f1c06b01250be603682f885f701b417d4be1809a2f7a191c32301252f7e058809297bb0c7c0494bdb804601e22f3c1fb03fa1efa25fc6010bce12fa02cc03f00b12f66115822497af00fc012805297ab12ac10645998b021662292c52501112f4e5e5826897a30a9c5b9453f8a6a14fa5e7c3a5066a0f241cf4bcd838215cc2f94543848e07e413440a780ce029c0f28542979717a42c24bc989d22f1e28585ed0c0217fa2b9c5e50ae514be29785a88bdf2e341ef45af8c0216ba2f4c5f10bdd15262a480888b47031c10a45978c02168a2b7c0d9042915b621c8b6e8a8b15a429ac5e90a6914f62fd853c8a8700d4040453b831a09f2294c08900ee14962a185f90a7500162b6856f0a4a14a42988597000901562a28088800b001402a45938bd2164a5e2c0af01252efe025821b177d15562f48554800b001416145518bf215425e1c089178614c22b3c58f0acd03b60b280ec8ab717ec2ad458f8bf2163a2ebc5510bf214c22a6c6010bad149e293854d01912f0e2fc85429783012c5dfc19503652ef602581950369178e24e852d8a5a178a5ddc2ad077e0d320cec19d098d14be29785f4977303f41134bb781b20472295c5ef0a5616141314bb589ba08b427b423189ba146411884f6976714241324bb181fa0da25d7c19900412eb60cb803503512eae06c8ba497530cdc5cf4ba782f6096a5d2c23904292e8e06d815297430cdc1bf8b9f87822e7606d834e973708d42d6c0e1042913ae26484ea8713136c1c48519046e13da2d2c5f10b49157e2d6860b0abd2e66057827c972f00e40d445a18b422e5630585ac972711742794205840a024a5c8c4e7171f0f745c6c5ef0be216f25c5c4170a220d325c4c19704892e1e1228b8580d6065c0e44b83851e0bda5c0c51709f5155e2ef855696ff142c2e385f10c0506660cc84c686cf1304262836687a305bc1e84b7d8a3213ea5bdc4d909f10f96045809103250dae067819f00410bde03682f686cb0dac261836487c70f941f1851296f30b441b24b7780da0a2418482f696eb142c13185ff0c02160a5b9c1a7034200825b8c3c30a252dbe26484e908162db62f685c58c0217125b5c1d516d3142c2bc85e50c092d9e24383bb8776144a5b2c4c302e205cc1124b6389fe0ea417783a096c30e941cf4b5f817a030c0a94b5d864e024a5adc51704662d661cb84f696af030c09949cf898a130c0d9842e9317262c4d08371139d262e1b9837513152d5626484d509d52d4e124824b106d2d4639782470e112d3e19c833b00412d362378810969711d45a4c1fd09412d1e1d284ff07920cd41ce4b4583fa11d40ea4b43835a0702273c4c909cd) (ReplayFast.packedGroup 6 0x13ea6c4c3751199361e1228d6102652fd60e28bf49b0b11746c1c39909f517ae1d687188b9f173c2f5456d87ea13442b64d81888e1f726bfc17f04d130962668c249afb01bc0ee4d7b88a213d21b1c4df05960d8a6bcc46d099a35d66ba8522852f0a5414b4d7786e20dd44e4484588d621126bac5c11a0535ce12982409ae335c423c8477108d35c643d847b12d92116237846d108935be03986050b3e0c1a6b6cd6d1ade1cd41d787469adf0ec41db893e9adb0ecc1d683b50e7135ae01a80829ad305fc1464d6788da11ac4774d6588da11ac4b84d6389be10a23abc3710ead358612c823e9abf08fc0b981329abb13f41fb846b1ab72dfc2054d59852a0bea5c6c3df171a139a5f5c06d069a0d3c1448bea9aaf17642e08cb695ab134c56a4d3b88e234ea6aac375179613b26a9c12702a9354626a8bc89a9f0cf40104bd397a613aa5fac46b17e9353607e8d0a9a97111c4094bcb878617b42fa85970b7e2f2a25ec4df06c512c62d485ca895f12f425784b108ca32ec1d044bd8bfa30545ca84bc9a930cfc0104d47855e328a6a2c2251a8705c405f81328b432d1c2d085489a830dc46404d3f8b7e0f8269ec5ed09d134ee2218d398b3617b4276449b8a9a178424d4d3789b60e141b14d3581620832699c259044934c60108d2f867e131a696c3330afe16841a245f98bf2048a695c46b18b534a61f08b8d09d9349e24689b49a4b05a40494c1589fa3052622c17f1889348e11782209a4311a45134d1f8bda139a68ec17f0285346e234846b140d28de51b847114452b561b98c808abf10e42af4aa395462b52137c09d030502b6056826e9a0711ac6814c8b8772322a68cc17507a5345e0ba813299cb0dec6724caf8a3a2cda629c46b18a531762348cae986710dc62e4549875a30ca0b7c16f0a91326e28b8c9a8c7b11ec31e4d1581b232d2689c17516ad34461fc84648007108400144bd897a0e8213dc23d04f5343e5b481d89a1b0df41a64d0b870e0d92137c26f032532e62fa8cb89a13128462384ec8bf317e409240058152021a001c0030009341e0bd83d29a0b2cd45a0845f15fd340e14e8c529a033404681847308e225b2681cd01144211dc4bc4d0188d211b4235896e99ff215c23a89b699fb0ee41a74cfb89c20fec2144bef81462fba67cc6f90e060a7437d4cf7832e06a267ac403004133ce0cd81c899e30ef428d8cd299df05dc12d469388ee10222afc4d107ea157c274467f8d2619fc1b9867c8d270dd41b8869299db11dc5b74ceb87860562674c3bf06a5339e1d383330689311662283e099cb01240268cc506c9338e024812099c307f4123826899bf0bfc03b4cdd8be613b266dc3c90d39336626984ea99af05fc1f04cd586be06e431346598cb207f43454cd38902144a668c08b041931de1d38c76999f0fdc235840a999b1314260836888630fd4204442d8a3a144a128c431098210b2003c35707a9000e003800304a1332e0be811a999311f420b4cc7804a014c5a8c2a10b1a14ca59bc20304f91a16342862496170cc41a2469789ba08b466146858d0a06b4322465b84720e646628049009a0d940258b37165a2aec57c835d0cb6136426e86970c9206b4313465b966e0134596804915760d741b284f709f22e4c28c86990cb62d4431382011615331604883d2959f2cb42108b3e94cb29940dd8a66954706f40df8ace94bb2a8c52e81bd1539330e0258049044d06be1fd842e800b00140d74cc18eb20dcc3b74ad9801e004c00c801f169e0d4256acad903722b5265fc28905ed32f60408b7101090a5e14b84c6997717542d9455f8bda171420441458abe051265cc4d109cd2eee27184c6871f0e3c5dd4cb787ee102265ac22b042932ce0b68be2996314440aa815300660212651c3fb194532be24683f908c132b615382b5004132ae23c824703f20772654c4d90a3213d2653c2b105d52abe5578ae904322c0a652caff152e07345864ca3889e105a650c0c7068d327e26c84f4993b31141ef4c9b870231a264cc19104f9325e0c88278992b16a41a24c9387663202648c47d0a25323e1778b4698f711ec63d4c8d981a0f7a31ec46d0c79322e1c5834c991313545b74c878a2207aa642c06700d20f0407381569907137c292437b87720dec6094c8197ee148a63fc3f7081531f622484e898170eb426483750c0a148c2d48c0a98f711bc3384c7985de0e7263bc333068d31d6177846498e712040f545e38bc6180a638c6030b9210222f2c5d508c5127e301852d093d14fe01180530a7e1792637c06700d20ef40c5815498db03640a84c6b8a5e0d1a634c4db09ed3096612834498cf132427385ed18cb17142cd84b90815318e0cd81b498c30f54046832c98bf02c41964c5d88e230d262dc3f716dd31662218c57881e31565b684e8973b0ef41bd83371739314e1fb840c98a32f8c04980690489313e2648c4d96aa091c5e34c4b848e07f45ba4c49893a311e29685f285eb0e6c17a412982ca02dc0944c458b7e1812621c03d004131062008c3f89c2131a61ec31908360b0a61dc171017e040a61cc253047d30de1e1807f02b12e061cb8b80986b0fd42054c3386620dbc1a34c318772144a22bc4dd08ae30be28a84f4985b131420b4c2b8b821762614c6030a5a1282613c0a9010930962d486049847145c2894c21874a)) (q (ReplayFast.packedGroup 6 0xccc1ed85df073a127c093845f1a1e0552675c479068e031c6be8cea99bb172466e4d579aae118a5b6cb6d09d935d626584fd1ae938ae23c846b10ad31fe2738b6d96da31fa681c5c518fd30062588d02860730041814d7989fa35e26decdbd0445387e116845516f536366c689a29bbb387c6ee407d80fa33aa714c5c1186537f66fe8a149c4f0eb41d289989af7145426e822d1af52e4e26d838517251276100849c9c4b0e1427c449d888a1272711c2470996142c2be85c708be127a687c06f1a1d37266e4846908de11ac43e446387ee118a5bfc4fd16fe32da710c1db0afa1732687c24703fa343a4c9c3ad074a264a70fc5c118fd387627f84fd13f1179630183f70bc9386e1fc84d7091a108e0d684229b270ab46dd4d2d922a091c4344bf585de0c0a1a5c0c706951756177829d19ce34b42d381270baa2fd41224c25853a30926b8c29d1b2521164228d709c332e542e14e1785260b3a6aec4cb1ab938561238d5c9b1f13f42378d8e9c2713341d68d3897f3134c5fc4e0583f2142c5ba857d1bf3093446381d49bd30cf45b94dd383fa07ec3d84bd1849a231e0e2823e85f70bec18e88c705f7381417d86b517a10bee17d893f1c0a37a426489a3142a374c6f689229ba721e4509884310ea07f412385fd172a37e40938dd304813816702831d1c0a231e4638de909ca37b42904e09867a0b1c14c4e059bd20bec49f8e051c121b2c5e84e0990ea211c4dd888d06ea38246f689349c1313246268d1511c5381617d8de91c0a2f445c381270d5219e434782ef06ea264469685b105362fdc6d884d10d89381617d893f1bd221d44238e05133221c41ba8e091bda246a704c4c91c11383662384a09c0b211c17d893f1bd221d4702885b137a38346f689049c1b13240fe8247185211243ee4e059bda0dd442384c91c0a383442688f5189a34544564e0d86ea34545c38127132216c42f48bf709da135422487ac9c0b211c4c088911272091c2fe8b951c1a26426f4cde91c21127e0fe8247093d37a66f48df59756285a6f4cde91bdb08d42b74de99bd20abc46384831bda0c742904ded88b62e1c20b8069025e04b41fe8e049bd30e9443a82fb193a2eac49d8893137e091c26685fd172a38346fa4bd19bda069c6f48b87183a04bc5e84e1197562802707c33d098d342622481fb1a1138360938b869c17345445d4e09989a345446545e383fa178a703c22d042938160d08e0516e50e7e5ca839e9c0b1a5c0e4825b047d380e48d824710e108ee1cc823b16f908ce11984f89c03096c1204dff83fa12726fec48d142137ee0ca842e9bf325a44c889ee9bef143413e4d6387f6358a60ec47d1839255e26f89569ac70b2c6b14d4189a635024abc2cb085d24fe4ab893e971f2e3c275483d907a11ec2368856907b250c237883c8bbf0ccc2ef4df58afe260c1778a3a93230ccc5b1493f927e0ebc1d2893c927f24fc1d489909bb30fec61f487589fa3762421c87508da11bc421487592ca11ec43a4de987fe0ff46f44cb98b5232e267fccff08d211bc42c4df389aa134445b4df183f2098a612c331184934b61d38d2c9bdb01a400b8db8985b135426888de85f70ac417d44f18992320217dc3c1185a0bec6f6438f8a1a105a17dc3c10906231c27882fb071d30b60738c2c9bdf022c1964deb82da054a616c3c11bd630b44638b9b0a410bee24183c106722e1c0a682fa985b30b41e08ded81b637ae1aa835316c20ce419d81a70b5a2dcc08c808b010a0562616c3c1185a039c6ac8352848701a403582429bd300840978db890cb21bc5e7886496c301a45b04de783120564051811c9bcb135426988989bc713fc27e89fa922f13fc27e89169bc30ebc1d288a485f70bec1874c9d993a11b46e8c46f10993276446847b12f92e8e6e8846f08d22242424c4ff0bfa2e541e083c9179e3274093817d1745211e423846d08de11a4424482588de11a44124dbb8782036c1c88354985b11f41e0830f0952105c2628dbb170d13c61aa835309e230b243bc46908de21da6a3c4831a8d231e2418b70914f231c1d488a69bbf049c1d04ddd8aee16141318269049a05f411f8159038a01bc0ec4ddb849a05f41334dd989fe27f26ebc39916f5364e27f8d929bab166c2c18268860b01cc1824dd3849a2dd26e8ca3908ea22326e7c3ad074a2652423c84712f211ec4444dcd87620ebc39e484788e611d44234dc99b9211d4238887a9b9713544714dc9944211e44444081806602026e3c3af074a256a6e2c3b1074a1da26e1c88d08f2289268ec3b11a3937061e488c49b7f0ebc1d289589b7b33cc11f4d879b0e02ec1224dbb829a0d4a6dcc1c9048936de4b183a913d5300e2648c029b6b17bc2754db3888e1bca6d8c47d07f6113420b4daf89be131a6d6c391069d369e6d383af07621cea476cdad11da0edc3934dad875e0ec43904dab888e1efa6d4c3b70dd1369e4b183b70edd36966d28969076e1de26d2c3af07621d026d1c999075225224a0c46d08d625026d0cda1074a0eac3a34da193220ec43a2452b8a5613a262ac46b18aa32da6cfccb7192b32542e54d97876a365a6cec1b30865366e1d383ad13d9366614e8c249b2f0e9c1d687649b2b0e9c1d989609b270ccc6124d91853a307a6c7c2470c09255e1d383b3075a255a6c6c3a7075a27ba6c5c51508ba) (q (ReplayFast.packedGroup 6 0xac460e4d81875a0dd46da4c47988e13a253bca6f084229da635cc6b09cd35f62708cc29af311f46bac2b119451ace1ab867f0d1a0dbc3594d1d849234724c9c07f1325118e23584629ae3365c6d04cb788d632da5adc4dd16b507be0b081ee98cb132c6324d518752148a687c2011c1a31f267ec38d19f9099613284e891f305fc1d883de91d7019c036830e819b0084066812f067e343a051c0a301090aae1fe82ab082d23a647488eb076623e26a7c18d17e134ee19983489a7313842174d2f875e21ba696c16d02a1343e07b80c499eb138c7074ceb832a265a474c3a7075223a266ec2ab06720d4a66dc47b08de23c2658c4df1a5d324e034806b048932261fe82f6990303640ac4c4d80da3132069c12f01a6055a629c3ad07c131460458206989b0a240104c25852a0bda611c04902ee03046a7810297772eec5898de89827091c6f84c0794f22c240dc8af697f303640904bf3836a265a5dcc4c91a712e7623d81dc9693389c6c64b1389c634ba56ac0d3004117c62648c2d190100de01b85f0956705e40914a7395d60d7c5544a7194e60d7c53049fb95660d7c58949f9875e0f824f0c4411025271635a8cdb0d5126e653e8b0d03722bea4cbc4e3177102f605e84c6926724cc57481bd14e1264e1e18bec92f31b6431a84410d89257e26984d113b924ce0dd81bf14dd24462648371192521b61de8bf28f7736546d140138016004c023804d05760baa364cc3b023917565c2823e89e7135447244a9811a096a127c24f1a2a12a40738b8700122e7461d83bd06aa062c171811c89530e34004424f9bda093a24fc3a707662292244c3a70766256a127c24f064a0022195c4e108550a7e27e89ba849f3724127852906563654244829f093e25e4444899313f1127e24f85d51301127e4ae886d048e35d214fc875053e127c43885d51099122648d89350baa23d2195c8750a52368c195429f911a21d414f4381888e1eea195c85b120a26f414fc247099634ea127c009077a093c2948845070212a414f888b0d9227ec19984f30a3e0cac24444f39bc6257c499432b8656147c0c683bd0a2632c40968c50853f093c2948381053e12a61278529070226fa244c4890a250e0600483bd0a2e0e04611848909b612a427945298636002214fca010baa260a127c24f108a2eac6f68de3137e257c14f85291bc6260c2ea893311150a7e14f89109327091c6b8424f975637b4127439f873e17f24c6c5971941093e1278a3a90bf0024303c51b10bd093e00489e9137e0cc4127851b0c0d217e1de8512849f224c49d82471bc6093c2658009077a28f40fe8a01074e363c2cd85a90b6a160c1a380c710be049c71183a0930f27f41d389ba92bf257c1d383a9128d257e4cb83b312bd24ce4dc893312f6091c6cc4911938a30944af485f8482376c0a9452986660cd44c642fb87820d3a004c00905f6282417d8009144a37b442f85291742002417d89928a5314a45d0885e8a5314a400482fb09fa22042378d151222236c26a84c9190224661ba89ac922324ac123888090bf002417d885f074a27d242fc52909fa002417d8b87024e217c488886f13ad2446237888091330dcc4c3486f89922b5242fcd2d097e2424123885e8a53002429448658a3a081413e484f87522592424c4df098e1f962008cf481930dc44e840098012284c3f280091a2a234c26a80c90ff9208622387fc85530aa41a947e5801237d2064c3f708d60322295ccdd081507561b98375109d002600480e7042a08d40ea420f88d631fa0eac20f170e049c0ea84ff074a12fc68a8ba10a5621843c888210c8311ac1fb8447191114ae26584790a561f9448688c1088e091c6a8452b88f20fdc29584d516de177e22387ea8a57132c3d18899088e385225fc37317f1075610780e707820bec3f881d510e2246c70189fd03f2111c6ee42f386fa304a107c0e7042a08d45d58b871bc6093c09384cb041e27ec499888b074a091c2fe8b95179e2e844f0420f9756083c1d28a00853f2464123886e841f2eac0738b87024e38441fb8de3049e0f042658ba1053e083c1b68355053610342e185c9172a180c5e7824712210a7e5d088650b6217042068211853636ea107cba1099624ec4f48247109107562358dc2801337b400440c9888e2dba004c1d505f614ac7138d1506ea21d42648009111a24d44718dc3189900261ba8875099211ac00485231c26110c6ba8c07115a0c744724009970e049c1fb837510ea132409a8e030666177c12386410c86209c26a8b5517ee17b42d88597097e15fc1a38ce7041e0844179829f001203222efc37508d6228426a8dab18fd14ae48284c91c5621d4713885b048e166c2f68e0b09aa360427441d583aa14a65d582fb145507565d58a171bda0752133c33d080236ba0eacbab049e34540ea424f88f211ac44541d59756224c5d5852b11ce28ec6f18b49048208fc09381c5075a132c09a86d70db624ec50082471b1e35e4257850b0c0616d4178857d0b92177c1e58267049e076c0ea8c53013600a42944b49849a099e1d6893b1402091c6bc898304ce0c7451e452b975626fa24fc24708f2132c2cd85e108862d2222fc44303fa14aa133c4cb09fe11e41d682470b36160c0fe8267078607f423c83ad0996091c30185790a461694199817d19d605f41d68d8f0b6a) (ReplayFast.packedGroup 6 0x2dfe2658b7e9ceb0dd463b4e7389a2110427449b7936e11b44a24db39b661dfa211c3f9084515562aa85689ce31b84224872e8aab15547084d69876235a2737c3af076e1dd2736ca3d1032080449d4e399c720ed41d687268137250c2348944808b009c04d80449cd728e42358a2891c3236423588e0926324a423589309cd3135446240df89a6271a068c0d101be0082720c15d1c8137fe23a8dfe9b2311dc6c84b53815e2d4a292c4df0a490c4e01283129a1b0ea4686408980c60222127c405049d2fee1d88bfa9ccb0e447324bad83c22eb2154c3bf0551383604b8e0c9b470d646d14c1b86fa306a726c14b1c9935062668d40895f13fc257430587620c12684c47b1a11367e2358d9e83df02840f74d5788d6355a5d7c039175d390604c8e409c2305947084e15839a38525f1c17317c5399e261822681ab039406a87e497b72f6c2fc4c1f875e0a741ba8c1e85e703841794d298722305a130c2611a5117be2f78cd8995311546544e6581be0acc1a84e63854a0d32730c38d173d312662484e886970a6c1a54d918766364272fc24b08ea148a6ebc4551bad080e28e82029cb728d451e848d1475380e1158e031bd12da61258073076e2da40ee42af855e30726d7c3fb1b5d386e21f8e1a833b06741134e599cb6396442d879d0472397c22a888709320db46348519041233ac41381ad036e2ba272fc36f10cd30461298c109cb7216c72c836f10ce396c72ec2010f39396e1c4883a9cb30f6452e4c7f86e631fa72bc37319b1394e19884d318d532067298c809cab057c0c14e53877a341a417c24b049220ba550c23504290c4e550826e85eb0c4c17a4b3782aa00cc0a9451b8a3608d40c88b369ca311dc2368a249c9f02ec0994e4d817605a409940838066020a292c3870a4934ce00d800d03510eee23f851b0775179623585e4979b112463e8201179903e607c8d329c970a7434942b9857233a2724c4b916dd265e1158c108d5327bc166c6ad09a227dc26a88cb09a6271c35484cf01fa0e0c4cb81b11c920cf416683689c9308ac724803900620482724c021019e32d24cbc22b132d391e16581ae9b570fec5dd422589860892101c20304ed0c0e1d4846d05de0c0c6864d6f866e07b2696c24b08f635ba156c2ad101932ae1588351098a307263dc4470fbd0d161b88344988b0a6c207434586620a741d98344904320845044c43817636aa61ec1731a59021e185808691ef0dcc1ba88f697cf0c7417b4aa397ce204a0cec19d03692a862b485351523027402940598bae0162544c1df04152a0e0bb810294d701e46214a6583ca00da47ec91d06ea23f252fc375103d248e482892306ea24ea52ec89310f20dd442d4a598f3a11044434a55850230f2078c15f06ba03c229fc0970a7d03ce07980c494a7092462249b9848a05cc11f41bf937206fc52a81bb14a506fe0de81bf150526e65488a8914b124ce49989b894b72a8c5328a6a8b0329742c08a5f03722a822c0c5810376296a618c14119552a6617780731531244626989108d7311dc23686b8953b0cc41b8834691d7120c4754a318a3630c2475c3bf056e23aa350c2b1146119ae1dc838b182d19a6350866b074a19a2350c3a9075e1a8231ecc7b0c7a21322c0c1bd037e2a72225c48716e10146011844b00a2160429c4c4b88ea312a639c06700d631ca617c4dd185d391619281929c87124c1284c4587623112119c4dd073208ca720c139030538fe24184169c7b034407b837f024138ee27e846d076e166a71cc8fb07621c8a6e3c3b1075a1d2213dc76d076227ba0f5c27b03d5213e6e3884f13d937166e28773075627b271bc4fd08d213c271ac24b0762166a719c29d196d31662388c5897cb2f946d04e3197ca015a2aec0a9061a1572638c3f518e12dfe2358b7e84cb135413244d78cfe1a6a211c4d70845115e11684569c5f2bec55e8219164138b605d8d169c5710042634c1f983e347a713c1c704892c4e123826283db0efc15b834c813f2c4c0104089807e027c0f680889763138c5d84b9189a60f245c840a3877a04ca016c02d0145389601a8c269c4700ec1a64d0d866a31e2623c4d518f92d461e0835294630cdc68640038632000a50ec02505060bfc5a88051812e0142406c3bf06a9202e26683b50b351ffe3ff8a1d100a205421b880c9007311c25047ff9462202c401843d0ffd202e21c8443101528c622084470892286a50eca31144e10fc50e4a31887611145184a8983722a2270ac02300e9384e11a81229c2302dc0774e0f888e1bc2095c0b702550b0e1ae8376850b0a1418882c29c1b008c0294a0397c608fa242c485082d066e0cd81b2934b280c4d2837514390b3e14782ce9c1708a4701c039042930861e48c209beb14bc66c4df189b638926f4c021019e08526c1c2390a2a360a617c22d185d33ae1158ceb17e5319e22184710996319c25a84b31ab53776070839106a1376e07382149b8703646f34db5849a06ac111449b84520852230c49b08c12fce1158bf28bcb132c2f24dad884210745974a2388e61f224bdca2308ee25ea5e2c16900d22f126d5c14d0265368e18b85fe9b430c4414282c0968b0bfc5a2426f87b6058c13740bf817e345a6cccaf704322c726cac4e30d392c6659184211631348e02580491a45363e1e080db1b5915162a280529b1b)))) (q (q (ReplayFast.packedGroup 6 0x246240809101160e440b78e7719ca28c40be83dd0d6a064c14d8b9f098613144e2834b0d2a36fc1b985ee86970134025834b086a10e4223842f0c5d0d2e26a84e90bda171420784770cf1052632984d50236084c1a5816f1cee0f7414d81490c6219cc35d844708ee315a0a4c29b09aa19840a48c590c56112468743dd9b7610041f2434b80b21a3a130c04d008e0e44653416f8092011c1c8860e829311c4239866c8227046c11c81130c65050e11c868c816f196431c4059816e0c9402c80090bae06940a186bd088e18d20a1c1a50ca6175c05b86bd09aa1ad41ba84eb0bda364418e8678816f194c2eb866109ca02dc02c81430bda052435a837502de18c40fc863f034a1aec2238d910ce61484225416f86ea0eb433081fd040218840d2862b0886098463341498cfa01620a1c049008e2d541b683750c221ad2089c11b0cc208e431186d0816f19fc32980590db2135405b817d03161ad41d683751cfe13aa05bc0d90092011c08e8395070e1a7426a836d09d617b42cb86b5075a02dc6288c3702260f243338345034a1a8a089c4eb0bea16fc1ee86b4816f0db427585f50b7e1ad41ee804d0096012402383c914e629c417389fb037a18a202cc6530696175c33786130c3a022c1068047009a18541b6866102361354124861904d216142f484e9086a160c2b083b50092016408e816f1a161a64623862680b3012c0248047018e044c0a18149154a299c52d8165016e025c02c461986da046c024804702fa2b4a30ac66104921354045804b00922d545e985f702fe162435a8263072a083457682191561184e33786610bae0d2c329837116aa17dc2c486750d6a184c1248d7e8c270f94023804906e22d542f685970d6a1524063811d075a17d42df8cd105ce186435a804d009237bc1ee89fb088610f43098d470c2919d62eb865306e219bc1a5839519a20244025804915da2ac410c825b162119be1a586350cc2080436946338d36022c026804b009218cc10681ad15522bac1ae8aec8c47080431945d78cfe1b62229c5d71c210d2e33f86d90c3a194c365862306960dd419286b486970ed45d98b550bda165c1a58453063a19ba1a5c04d008e19d41a582ea97672ecc30e46758122022c0248047176d188e36586530c3a188c33a4bb79c8a0472311c623176719841da836d072a2d5435a8a698bea05fc69f46238cc2012c192831d0d6a0f94311837502fe29a233ac67f0d960c7433a46cb8cc21b2c124861c8d970c941f284cd0ca6046c024804715a60db41cc86d90c3a2d542f68e3b0d952b4e109811c94d306b456948f988ee307a34bc3711bea0ed473e467f8472046a33ec395008e0124308c18b176d183e070811c8237046c330869714d21ad45d98ccb0cfa19fc2698e570bea16fc6468cd50c1e05fc30888f899ab01240238e81022a0852646ca690122022c024804719c632340914ccb94d2024404583871d0a338c646c0d903252ece048808b0092011c1c88ce30246036c0c94a6982361a3c1ca8a688d2f046c34b868d154f0e44534c0e119c5046e34b811b0db114be2cb85488237046c35a852f072a338c0238049024602447268e008a5f011c024811b0d6a0e54091817d19c6031c330804b0442330c1268d9506e233642f685f70b2e16245d98a9c823719840248047075a0dd4534817d02fe3a1408d8e83018e14ba534ca6906ea0f646468d151986133c6c08611809a0f9456e8049154e0d7c3084a6986ea0f646658e87191a34946cc856f0c231984026804b0092011c1f28611154e2b745688a69049233545e94c8d86ea0eb40268049070e342c67183c7018e3232743cccb0cc205f40bf8e831d0b0124023838702453a0e02480470c223a0606c811a99970dd41d68049008e336419885ed0b2e0d1c0638ccb075a0dd466c8e7f9a7e17d26cccd251b012f6e6cc8ab88a5f33642978a9c8d2f1a5c5ed4bf989b213da5edcbdb08ba022c10686610122012c024825b0da6194c31a8201155d2f6e6f8809101160124023839917f22f6a681c46b1a0539f61b88b0a9cd30fd421b84089a4b134c26a864899eb0b542174ce3808e338a428c391195507560ea885d06e221425b2c0691a492a0602f806515012b2e5b28e4e952b2b8454a8139159510a6249842898e7205c44881f912712fa61b889d8813f333404f4bd9944227cc4d4899112dd2efe0fc8201111d26ae26584cd1355279e2698e68895b08040fe86de88030e2c10fc3b906a904365a7835281f3279c48982010fd5027e67a809e806300c4083810d042900c60ca81b500620ba40238bc105b6324c200403189260b8c02d8325063a00c40238bbd1b622fa42408bd9177e2f0410f82150ade038407c84ad078a144a07ccc7301f2024a5ecc195177a06cc2708bd89cf7278c5098a3b097e27f2737c0d106a12ade1ac8ab698ff134c63f4d498a4a0cf46a44e3183160ef40a94c4186ea1f6214ac295188136a61e98364902b0dc41ba87de880313840ca84290802380a3dec23504e91e6e40a879b03fa1ef21c0c929070224da5e4c3af1b51016602c80ee92cf39bc39f83b112cd2ab62648bc880870d6c70840418082010c5564dad968236b457d4d1d8bfe00947184c0f9a3a0ec46074e199c322d8a73cce7912e211ec43f4e7988f211dc42545fd88e617f273bc3910559) (q (ReplayFast.packedGroup 6 0x2c41054849909210f43fa83ad0fa921263fc83ad0fb120565a687988fcb28b423788848cff262c224865b902a19fa013c4350cb60fec07a8c93092633ec01382c90b711f3e62f8b9906591d5e37984410f0517be0688cfc882f10d41558c93082e131426085ee8baf13f42cd8e3b1ba103d62eb80f50cb51c0e37982490f7d1b6664984350db103d664984350456069c0d080f519920a9c1f246d984fa129c20b46d3856236ea368ca1108821ff21ffc2b107220ffa365c4c906ea0dc43048b6912991ad64da84410fb903d664986b501ea129a2ebc65b08fa328c1538c930bad1b1616a8031035d1b0e4d18373131d1af647b890706e223ea090c0bd02411aee4218375107918263ab874687ff10d41558c93082e13141ff86088d6b130435146b387922842101c203195d175e0d085b88407324c2eb82028d472ef4113469d87fe034234dc37f1add1a6627e89108d2b091c12487028d2700c4175468f86ea1f52007c01f001e06a232dc65b087310e44038441143d1a360828220887310e4223880e8d0f324c0494675875a0ecc3e2465b8c4a196a336cb8700122d5a32dc6490cda34543438675064a0c746b684eb0bda165c2ef865b0d091a2e19480928d0f0c9433e46858fba111c4d6467d8cfa19fc22386819132266a33fc7cf06e61f4233ecd7706e20dd463d466d8596199433646798f7e111c495467589a6177e2ef89d6865719d419540d58782131406a834e8ceb388c1a745ef8bde0d4a2a5c54b024519ce1d4894c8cdf0a94010466d9a9a341c4cb466784a635146b946498c92111c2218816813f040404f466599260f361658d4d079a0982330c47b16d1196e54e80c7196919660d88d388ca7049c25f89f28ca313f451246499452112440346459b8e0ed43b7463f935211243e946398492202a31ac33d0a7518ce1b5823e8c630a74207462f80fe0f0c0aa462b8a422dc228fc51f1931038e1e180e28c5332ec686462787622ab2312c22b0b5905160a283a08c47170c2e984628573031415c80208c430d4c19d83390c3b068c30cc19f004118561d28b908c2705cc6f546119a6604ca086c4d31559002e005810c8c1f002c5b2409f8016027a304c00b1cdd17ee0058d488bdf002c5d740d18016034206ac00b01a9175e0058b528b77002c5f145b98016380a2c0c00b1b55153e00587e48a77002c424452f801629aa26bc00b17bd129e0058c088903002c698444b8016280a217c00b17890f960058de8819b002c06643df801631321eec00b17750dae00586088647002c191434b80162f72197c00b10c90cae0058bea84fb002c6564273801632ca138c00b0bf50816005820484db002c1b5426b80162dca049c00b012509860058b5c8043002c010420780162d3a0dfc00b139d06f60bf8ce082df0f242f7414389a60dc45fb411b81b230da08ac3b3053a23e425a84b7192a1a4a089cd911a3d038e03f899302ae0bb46ef40cb89aa2ab2045c3311b3d013610d819a8097002c0718ad4804f06c4195400b804e002c11b800b0226196c01383891389012611a851f192d011e24185b88017002c31a401396562bdc2108b3a8023147c29d400b81961ad40138235154e002c1b680110936330c6be80c70db2365434786c512f232e42a4401180160e1c1b68027046a2a9c06586b50db20854063869d0ca62d542f6852f0d1d002e0658027046a2a9c0058261009a01246628d0a8017009c11a80470092048c0be800b0746032c35a804b0022348c661826b099e24cc21a86d91cfe139a008c027046a338c06380470092048c0be8aa700160e8c06586b500221a34009869b0a92165c2dd83e08027009c11a8aa700221a343288ce3018e011c024812302fa002c1d180cb0d6a013468583c707be16ec2cb8347065e149436181ad037d0046013823519c6031c0238049024605f4553800b0746032c35a804d0022342c1e383df0b7a17a45aa8c0d0c890046692817d004e01340258049008e301c5958af714f22ae413581bd163a2e3410c835f0c91002e0a18aa7008e012c013811b001609c41398933019605bc13082e7180d002e01382350196046c045804b008e002c0088513002624cc20981a919a6081a009c08b042a079c08a80130415081e243832c8237009c11a811b040e012c023826d05ce24ca136c0270a3a022c1368a89047d046e013808b00160044289827d03ce046c10542618d66135a103c0270092011c709416f809a01240b78d0a837f012c57b416f819633120a4c1fb1005032e0658143846a009a08dcc910351032e1ca80ca82270e5c065c0270092011c0c88122816f10ec218401388fe11f42538012812312346ff4071887a13440384027823608ac013407188d21234624405989fe3542013c11b0ca6016404881130992135410981a5004e01c415883dd02dd01c6330804d009618943458639016e11245e6847518921a14245844f04a1009e04582070cc2012c024804700160c7422c88510cca021419286250c7211ec0df86b50b02091c0fc802700e201cc1d780cb0a9e14dc0298a61147e29b410c8b748227024402c81130cfe1164130868c8227016408d81430122194c08d839104c2113c22d86c30226084c6724091823608e436c800b002206a408d821300b2194c26a814901221a04312844709d217b42e28ccf0d0d) (ReplayFast.packedGroup 6 0x13cc70e8547108e132428584f10b1215f43a7475f886a25623a7c847129a1d7c1b8874f1206251431f88588ebf211c3af890f12a6218c31fc073182607e4302cbd103b10a6614c82c98892110c403429981e60a643ba83b501f726a422387d880b70e5464982350322012402d8123024a03ec130405b846a147c6498435042a00c4721805b059209b4105412582460494541429981e606f470e825105310c160cf85fa84a3009c16580f3064e094214cc02701e613cc14c882109e10a660798e6a837b009c21a863f12b2009c31f89310892351c0798435034a211c1fd87710992324c0de8235042a031c06781a104d609f416481bf05320bb444c85230c0a16942cf8305153a1f72182c6e70f861f7c18287908b0b132429185e919b213c426a87a2837b03cc31f867f126211246a381a5108e1dc426489790b0a148c27e87f70dde1ee40de879692f3009c2f48cd916aa1e8a498c63f086a009c498895994b606840d94931804e03cc34b898b0c7e351c0d288470ee21eae70e84f08c7f1dc407980270262112422187f3100218fc3d283750f5504c63b880f3117a135425e84fd0de204c427846f18cde25e41ba8447135119be3378a06897b03cc5108447102104c607988bd09aa1dc401384351b921bc431f8a0712620dd41658387026212f41e38b8e926303cc45e86f1140e18fc3b8898b13a62d542f685f50b2e16fc2a480c710de2a8449846f181e6111c23588108ddb1bc421e84490dd91cee39d88b3876e2562457c9d908821f9a2dec8af0b7a22ca457c37506e622ba3bace0f0ef91dc60798d6d0ee21dd46a384430c891dc63ba843d133a0eb41da8770933b26741d8874a916322c43a683b30e7922c61da83b71285151e4588546919f124c6b147ab89aa38da3c0c46914451bc637884410f011a2e013868b0f5522f601388d9088e1eaa410c94d088e208245bc447145120c641884470ff20dcc3f3486f940e335c3be4831940e0dcc4e947758eea1d3c1d889a08eeb0eb41da87748fc71f8c2208be9136120864d4837113a51b0e26984d5117d1a5e26984d511851a2e22088dc8d0f254c23689de8cdf111c3fc4125824a02e40914251886a1a1c24982508a8f25141db874e840b081c34b40f3840a151c0d18c93033e1a2c2d68207042603cc3378ddc8d2f0e441a783911cc6034233ec23f1372096a2a3c5471bda0ca41028547004e324c33c867d04b51a1609780208cfb04b44dc816d03c231b233cc241025a024a2efc4d111a916f61b888bc81931b0c1ba80c88a8f0ca410281a5064a151c33e82050f92280c6d98a710d0a177c33c882102861a5c124817f0b7a21bc610840713e91f2611a82028a8f08140d28205004e151c21c472984da08522a3c387192610d416581310a8e024a098c19f037d03fe19f80ff02620312128c251033626e234ec6ef00e61f22340cd770d0108161028a7908fa217a2ebc27d18390aae1998c78840b0c941028a7905560db42eb44178d2a20c439442ab992610d423e8d8d05561a746554353882e0d4a3abc4fd053e0dd450946b5936a0dd450842058bae081435a46d1925a1b8412386de8baf08143ab86d107620c742eb470590661c14123872a9067092412588328be3233c1ba88b68baf1d5c2eb824b14b1175e64e8027185a17c42eb89e113891ad636883750d6929e621c8205864a0812539c8d306ea22ea3e2c17b02ee0d92102c0090409151e26f82cb0a8d1a4e349875307661d02349c3b5076e2522197c32f11660ec43894205840a1a4c6bc831d064a1f12538cdb3076a1a123e2cda7088e1b2e5e487c507621b8a349c205063a0c946b6420589ca13242ea8d471b620a6c53882050d96140c5c38127064a39ec53688f50e6620ec349891a94db092453646cb804e1754538820513ce351c6bc84e5193a21d419284f114ba1b0c32d86bd03f21b2a538c5d51b620ad415382350342324c1f24a6d848e1c322eacb870c2205cc2ea4a6b88de2892533cdfb037d29866e68772910b13f447147af910a0ed43d74a5b89be391a322cdc70c8a266a51fcc93066e39942928a3181ee14ea501c4fd1a9619424fdc17f0a85105e06b84168baf132427585d70bd9273e1d684f0936f0ee417949938342081a4aec3c101ce33741a7876b867609aa39fc95d0e7e0ea43b5495d876e0eac4ae48a5876e0eac45240f3826203ca39dc76707521cea418c24b106125661d5895891630ed41d9873e914722c41d488a2840b06846498db1007a0fec26f82048dd30ed41d686e8925b092c124878c8d270bbc69645eb84aa1752197c3b50bd5081603c8480831f08d412a836b031e0cba0c3c51d04ee09e40c38204835f1a4c0d74815932611044d847e58fca110421e88148137026c23989b6910700d401c81588fcb220c3f247b78f6e1124220892c910711a423a8882938b13f451745ef840e17ba4cbc01d0b71264e3ea843d0fb11f8e4a6843d0faa0dc43f1494d8fb20dc43f348858f820edc37247af87661b8a34cc7b90f5e1ec434c87b28feb1104442468f929a25e421e868f0fe925e662087f8929b11242208a0d06ea26c247bc1a1034e081c6ee40f5811a082a013c02701ea23dc22488fb888228ca47bc02701ea23da3dbc817087a1eda47bc817087a203a44cc4fd102521264248449088226c41d68a0c90cb))) (q (ReplayFast.packedGroup 6 0xc6c01647c1877a036c69447b989aa007c27485ed1a0624aa3dbc4d51a551eae14887aa8dbf01fc36f47ab803e1eac35e892b0f5f135410747ab89aa007c69e8dbb053617142d78cb71b261b4c3d1c8ef123a242464789148f4324ac26a879f803e083a3cccb7f11b50d4e26a84fd155907b647581ed056e0d4c40646b183c608fa30dc6b117fa186a29dccb10a751e5e22789588f1b13f426486e10f6a1c9c3c6479583722c0a3c8c3b117711e0600e86348ef311bc23488368eeb0eac1d487408ee311bc23688288edf2ab471b846f106d1d7e4b5807112dd1d3e4a1805913291d0e23688aa8e7f11bc236881c8df7092412386fa8e2f229438880590e2d1bd612482470de91c964168725120e1c9e2378e348d33025c34c411586ea0452280c0971c2912ce25985008c2b0dcc30a4723889e358a390c44f14b51c76642895c8e1f11c473446f180c22a02376c4c913550aa619c82a88dbf0eb46aa444b86d6112a365c3ad17951a861db8d2c88c311a4230469980522d122f2c4fd0bc914062808e48800707cc001469791c211c423488d68c1318241ba83730e851a3e12588568d171c3c125881a8ceb20bc393466f905a092c392408b8ca6022c6f281130cd720ac125872281171014284824704921bf467c808b0df5194e3298721049620a2329c24704921be2302ca6d0e6616c6125883a8b0b161441a824b0e59161612382490e0d15f63a081130ea5151e3bf8249125513c60a18c8a89d722b41db871e897b1dfc1d589f4887b267c1d8874c887326b41da877e881326b41d68a0884f709ec1d283ab0ef10e063a183ab13090b2638d83ab11910a6645a83ad119909466cd8dcf133d06fe0df876907521cf20dfc3ab076e256a0b7cdcd14c20edc4b2414385660a942f7413193ce2ab207dc4c90a462ab42e084b509a6135420488be81e70e8c334805b869a0d5419c80d0803f007c0d280fb026203cc02d816f049637b4376405b804e007c0d38d4701f603cc02d8235042a068406786d90a1a1f3a07dc01f034a007c09880f3004e03ec0a182990f6e091c0b7c699087a11243ca4143826203cc00480fb8bb6112449686df048e39c206ac89f04921c7200fc4e501e61ffc00f80d5004e016a06ac027003e03cc16484f30262324c21a84e50ffe0e0412382490eea0ef406c83950316054c093816f0a8e30ec08e803101aa03ec1b8814309d616c42f68597037e093c1a28c370af906fe43e8c3717b103565cf8dbb01aa130c67a416f81e61394128801f81e6007c45e84f1003f03cc27287ff059205bc00f40e38536038a0b7c44701e6205a0a8c7850496222200fc2c901e6281c0988509004e324c21a801f0efa036400481a3033e10e40df86f10a8e194c1228bad02a205f40b789f2803f14240138c93086a092c124887d1252068c5cd82350de203ec10a872916aa031c067801f0bda14ec2cb8a9d0a8d10e61038d8e837f0b2c26f80cd037e38aa1ffcbcf13e906f63b78249123904c60138131087a11240de87a7004e06f444283ff086a03cc098843d089210e425e8d47119e1e843cf89110f450ffe1ff843889e3112422180270f4906f60de8439859204c20dec1310892226427884391aea144435084350562351c098843d089212f40de8c93034e1e440d082070ee20db43658449004e1612278c4f10262112444c44f18872351c0988449037a13c433a87d1075e1f02278c027087210d4098843d089212f40de84d50992166c2f681a109d6196c0d9c1b314b510e621c83ff87fe0e440708511182d10e6098844901e610f425e81bd101213f426a8438897b11a44048d470f0106f60de844199260ac43358c8b06a7035c19c826a837b04c4224843d004e06f44078299877a062c06c815317e2220c1ca8d470ebe06940428c3b1b8506f60988449087a0a64407413181e604c445e80f3088204c4345829108820d4c0de413189e204c422080f3097a13f4735866f09aa181406d8ba11cee151c697857c8c0b19bc37889cf01f513c60988441052110e6424868f09e104c626a844101e6132430284390262038473b8e1d0e7e34042cd85ed09d628fc4184439887218162208353037a1324302874f09fa03cc37684410d2e0ec42cd85ed09aa1a3c2754441888203cc272879704a309443ff479781e61104013875f11f6205a220c44101e622dc40b4441804e03cc2798395192618143cb80d903160ef44ae815317e2220c61d8de70882351c0d28084888303cc45788150e9e13f4488831b08811e5e07984c90c0a0d4c14c87e30dda20543a784eb076a13f45e3479181ce2d440d3899285230694004401f803e0a440df44418f9611044ba46998fea1e6234bc7f9088228321a9c0f3056206840d38c93040e322c1a98027086a1dc41be869706da181434c84f109fa1d3a1a9c3a312ce120c1a9477185620d445c583fd01a11d3e0798811088228b234cc2b1034e324c0d0820719161814079843507f6351c5c5896706da1eaa302c0f30c0a06943f246059a8e0694423457d8f96111c4b745478fce111c4e9429981e6009c26481bd053206946a3884700b61d7c2a3844911321ebc285857d0d321d3c37287c10f1e01cc6e9860518951d3e264850b0afa350437387910f8607f462580730c09076646381d88a8f009c07981bd05321d7c02d81a51a8e) (q (ReplayFast.packedGroup 6 0x13f426a801f00e202d40b3860503aa35b464e8c0283ab2d542fa85bf09fa135400f82f307461b84601846f0edd059e00480b5834a02d400f81670f5e1b844b94167816a01c400f82490f5e1dfa05ac1a5003e00b45d080b502ce13543cf8972838713f44a0857c82cf13f426a846d027a032c1d7820f133502d601684d50f3e02d20a0c7c712de08043af40b58a1205044b9813516aa17b42d7859713ea00ae1998c7719ce2644177839d005602d40b3852682832e844d6413d89fa11b41d980ca80e313f426a801f00e21dc409e88ed0c0a300a09ec00900e306943d0403d89fa11ac62a8343155900b609e8071005a0c6c01e411b90b60dc4433407d8316046a01ec36d09aa007c27485f70b1217b42ba84fd007a06940f681d5048e11bc32d80cb182607e42a1824d001218240a081d8807b135401e8d2b0d0100f61b680e1055900b6038807d007a070c220802d08de11b441e8371107d00b609e807100fa0db40e1802d007a110437b824f8492091c37d83710df9070e03e8071027a007c27e81c303aa1aec12380cb001235b20e1c03d00fa01c41b684d5027a007c27485ed0b5e13f4070871d0ed60684158885101e6211c556402d83160ef406c8bf1005a054a03ec1a5007b01c426a813d003e13a42f685c50386340401e824f057e1bdc124840906e201f439b42bf89fa007c62d8778849f00f40ac807109aa007c27485ed0b8a333c0eec9ad06e2275a0e1c325007901f67198758807b01c426a813d003e13a42f6803d1a56132466082491c7616c201ec07109aa007c695803d0d0101c609e801f00fa093c038832103860ed426a84e90be614b43868b4b0f11070e127807d064201c419d84d5027a007c27485f70b1217b42ba808b8ea6216c4de85050a1233840fe814103b901c60e1824f00fa022c19d813d06420c6c26a801f09d217b427e8847057e2ab431c85db072a08242568b1500e2113c3824321864a022a15fc01f107a1bec556424f834a070e03e833b09aa007c0e1824f076a083c3bf424f89aa083c4d641c380fa022c00f824f0776070c23584691451070e26a84e90bda13f40e1424f80fa022c26a801f09d217b427e83251a02070e5568d030a8d01f6045818b077a03640a98c3b0f86022c0c580d903860c8403e8c37027a0cec26a801f09d217dc2c4824f19ee08fc12682bf07220e9c4348c130fd90e464298c130fa50afe6e484fd189e22020e1c08b031603641de815318761f0c0e141ff810a2e14254823e8387022c0c580d9077a054c093833b09aa007c27485ed0b5e083c4b989f5132226b2045c13d06760e440458d9707c2007c0d284d509d217b4264885b0ea61c9c4d1408b803e04f419d808b07220f840d284d509fa18145568e3708de216c0ff81c30e121af443b41ff89aa13a42fa85bf0dfa335c42e41c389aa13f4556846f080a0bf427485f30ba215cc2f6859716160a6c6d8870d0d7a1e4c43983f9035a2d0c21281c303fe0afc66346bd89aa29a427446418c821ba21f0c4d5003e0f841078644881309243a943e189aa007c1078a0909aa13a42fa85bf19ae1dfa1c8c08b0676007c00480d909aa13a42fa85bf0bda16bc2cb820f034a102461b817d07c2266c4e489eb0662038c585408b827a0cec0458391034a35b426a801f09d217b42d784fd0eca32745564391872200222bec93f01950e460d2808b867604f427e84d5003e0e4442280091ada1b240458aac87230e4419d813d003e15f46b684fd0d7a1ccc06546bd84921dfa2bec33b072235b426a813d003e13f42358aad049215f21c8c0d90676135400f84e90bda16bc1078391024e0904700824503c230f21c8c39107ff266c4b1899113d50e461ff89d6867704f41c880e11cee007c26a80e107720e341aa829b18aa33f419d833909fa1af43bcc0e102b21cec64981430d93007c4228695155905661dc838d01c232140c5815902a6050c016c02d0d910e4607083910ef223ac15b4779827a135400f84e90bda16bc1c886d30ed606942fa85bf09fa3694556846f08da1dbe4218cd70df11dae0d287658492091c37e8701170e049c5e786fe87231c9401e813d003e0e4426a801f09fa1ebc6d38aad0e6711b44b9439184920e443bf472581c239da01ecc851b76363c152803d067600840cf80088def007c27e869301951b8626a84e90bd217b427e84c908da38ec02c80cb075e1d92329c0db19261f6406845b192c60dcc4a7413d89aa1eac09e87b90ca6110427e801f09d217b40d287790e6624142d8880a8cdb1b843bc84fd0cda202c2ed892d1c3620ca35ecc9304d519b648188ff1c361ec2329c32502790c1e1778306856f0adc154876b19d10e462838b6c827b1ee43d584fd09aa007c26484e90bda0e4435e866d027a0694392413d9c72135427485f50b7e17cc2e885ed09fa06943b78597034a176c33586750a921e3470d87051a8e194c68489f9027a1bda336ce3909aa007c27e81a50cda1f8e3028aac8cdb0c743b843918f7203841c882b1034a0d4456c833b04d6023c33647a3803e34aa397c4e90bda16bc2e280e11cee333c3d1472789fa1c9a395c549027a27e2370c6e10e5e386c39547d9838e09144dc8e4e8f8703641de818b02b20e543e141438802067c0a147ab8f561ee43e7c3bd03160e5406c815902a630ec3e1c11d034a) (ReplayFast.packedGroup 6 0x1f5a0dec0e1071a31141aa41b38e0e0eac4354189908a0eec6e44167821e01fc0a1c5290069043e26a803d003e13a42fb858900fe00b406d810f0ef621ec502817f0a86200205ac4d50169043e2c284d5003e13a42f681431b8a043a0a1c4791119043e00f8c6481b701fc00440b5803e12cc556407f816a0c6c01e802d00fe036c3c38a1309aa05fc00f84e90bea16fc07189ba81b7068c649802d003e00f405a807f077e038430085ad0552067c103834f06da043c15c81271b8a036c35e8a1281b71dcc3ae84bf0ed102d60d280b5005a25f205ace51005a25f405a801f005a01fc26a84e90bda036c0a182491162032c25c85c5144a392c4dd41438b8a1cf43bd874d022711dc31840db89aa007c27485e90992069406d8249022604f433886a70d720162089c1a5022639444be41138492135400f84e90bda044c4b2896d07623192089c24909aa007c27485ed0bd213241db805918ca27c206dc4d5003e13a42f685c50e7a06943bd84770c2e036a05ac1a5005a23c44938477022602d44db8901053a135400f8c56816b044c01688f1124e197c26a801f121a02d409ec0e10285044e01688f1124e11dc26a801f124223e44808113121a0dfc0708c190536315a089c02d003e135449088f9120211dc32f837309ce17b42e280db8346067c207820701170a6c6ee407f805a135400f803d09d2036406d8c3702fa01fc2838265049a30dc0c483c316c219e203fc1a50e4a30dc0c585f50b7e17b42e2801f0116059c0d28c37031605f41e1807f02ae2d8400f81a3025e067c010863501c6281461a8a0a81c70dd4629408b986e05f42fa85bf027a069403f85ed0b5e171400f8251011601ec19980e30225022e4f6808b138504f64c4899f132a0dcc61040db805a25f406d802d027a11cc1928a38827b06940d9801f005a135427485ed0b8a04f40b3cba102cd06ce26a801f09d2036c0168159137617b42e2801f027b18c451240db834a00b44be80db174200b426a801f09d217b42e2813d140a267c23b829d022504f6016813d08ee289209ec0db005a135400f813d1742135400f84e90bda17140b3c9a717421a240d1819f186a03343c089ae81b70694016897d09aa007c27485ed0b2e036c0168167139a0d14502416789aa007c09ec8f91449036e0d2802d01b6267c4c4801f0c2a2652089c40f1409036e64283c101b600b44be8e510c420a6c26a801f09d217b42e2840f144902d648083710225022e19886ca807b24d4016c4d5003e13f4016803d016a13a42f685f30a5a06f409e81b30d36059c04581d508d218e45a5870c83ab00b405a81bd027a06cc01e869b02ce022c26a801f09d217b427e8789174618e2045c4d5003e13a42fb85890bda15d427e86fb19fe022c06541b383660c6c01e41b3805a00f405a81bd027a059c3008dc9003e13f40d981d50196190432241d5816a04f45368167807a14a409ec1a503aa00f40de80b5003e059c18d834109aa13a42fa85bf09fa04f40ec8d7115590766282846b08d2346c1ba886e82cf00f401684d5003e13a42f685c50c02059a0eac03d037a121c272807d0c5506f618e803c8367135427485ed0b8a13f437d80cb199e191209ec7b70a8d02d60d9803d016a04f40168601003e06f464984d509d217b42f985d10cda070e26f83fb1962131c19e826a837b06cc09e802d007a007c26a8601077638e427e8605155a11bc41d41b3827a14a401e4141876a357209ec1a5016b00f418d801f005a00f449584d509ca1804491820e80f70ccc36f4071889e06ca01ec02d007a01c401a813d0282211c27e84d5003e1f8a01ac18b01b22fc401a81fe80e3069426a8071003e13a42f685c5005a00f427e89b7027a340403d81410196092405a85471c661d020a0c9b70d2501ee09e803d005a26dc26a8071003e13a42f685af0b8a062c63780d91c622fc4093807b02ce06f426a84e90bda1714097819f199e033431a8140837b38cc4c889f482cf333c4d640b584921edc3a44071834a01c400f80b511d2359c1a940b5834a01c401e802d09aa007c09e84e911ea17b42e280b50a9a16bc2848383120a38cc32e891503460ccc1778991073a317409383c7124a090412282cb06c6071c6118364827b0c9401e40b5920624a471988f280e300f44db802c807b00b427e801f00e200f405a813d02ce1aec6b680ca82cf007c07082f30746032c60d8844827b135409e8249048e13a438085ed06ea171437d80e11836333c34a413d8cea0dd4335833701c2377460d829b18aa105a05ac009007b01c401684fd003e00f405a813d1ada032c235846d02ce06944b1416786ea06944a0413d803e0db407081a505e630641d186e105362dfc4b940b5807a01c401684d5003e02d412484e90bda171409e81670e8e1ce471981a50379059e12483750f6e06943a4413d803e0db407081a518320a6c62a8546816b135405a87b7034a23f205ac36d01c2306414d81a518aa24aa01ec02d00e2007c5d080b5034a135427485ed0b8a059c0e1803d027a258a0e1cccf1335059e1ba81c2816b069428384d5003e13a42f6854d0b5e1714038802d09ca02d40b381d5199e258a0eacba11c661abc0d189eb07fe067c1778127019a091400e8635038a34444d2416797421e8c4cd40b580e20dd426a802d17421e8c4d64071805a))))) (q (q (q (ReplayFast.packedGroup 6 0x10f623b8944884b068420d441f8cb61fec3f4836f0fb5106e25385d688131ddc3a8836f0ec10ffe0fd8c48865f0cbc175437f86fe212c239888e87c328dc2358d20877f12c42a4430f852e0c3a1d6ce290a450e7617784ae8723276c4d9836f141d0dfe23d847512fd0c864f183711375093e2728321049e0dc4337435592260dc44824343896a0afa03dc07b076a0d52182c305068620e21b4c4cb18e10d0e182834286cb07244dc4363970a19f21aac3a70ed909e613c888f08e221fa1a9c3a7076a1d521a7cab30bf10cbe055832c85e70bcc1978a26868b26f469389ba85230a44508424f849e091c1a1c2490e150cee18c82c0865f11c423b897e8197032c46d43218df619aa182c24b048e1cc2179c47308e225c2164c20709e10afe2658d5a84eb1a3413a42b9891a287a15bc74b04962152154c12d05330954120429193ee0f244ee427988ea11e45134269985a13a2132c29306d109466498728841f137c2a7843283ff092c0398b9c83b32e1c2f5861083ab32c431a8020823f2a0c08f41898a322fe20b7c16f083a107c598416f95e6106c57e416783c209120accb1f1576086457c41439b96300a085c235021504c609282788217219428f40fb83be2e12066c4c50986299a05ac94b07561cda03dc7530756266201ec03d076e0ea437f403d8df20eac420403589a619cc354402d8a9e30fa015c02b005a238a015c02d00f600ac098807e805700ac18d802d01f600f409880b5006a13f400f84c90216033455684f3185a228441387230916178a098c02b006a06940a1410f85361a82085c1a5006902d605a807b005a01fc05a803509fa00b400f81a5019a03ec412813081f70c9401540b5806a1f3c015407b806a00ac27e802d003e1f040b78167034a26dc39f84eb026100f62348742806b00b4015803500f601fc0a1807d007901fe45d83b50e3d01ee1d185050a12007c264838d01c20d5414d807b059232dc2e08e770e2d01ee4db831b02b100f624f88a2806b00f4015802d003e01fc01a807b117500d646d80351142092438f403583160ef406c803502a612dc45d8127115a38cc2e18b9516c60b3203fc31b005500d61fb803516dd01ee3cc88db053a22b201ec02b01c200b400f8e77071a0ee40708355053626dc27e803501f626dc0ac80cd192604f2015c07b007a00ac016816705220cba03dc01f005a00ac01e807b0e4a29ca03dc7250a0a2db414c403d805600b427e801f007a059c0d2818900f6351c2f884d1155a11bc03f407b805a007c015803d034a062427e8bb9063a209201ec0b500f600b427e801f0216043c235803c821701ec01684fd003e2ee423588da80f700ac016801f031202d403d810f0b7a07541ba889b0c9a092438c80d9186e34ac0d18215021613440cf85fb0be1075644b864704921c4c06c8c371a56068c10a810b060a37ca03dc4ed0bda171403d8ccf119901ee27685ed0b8a075403d88a10492340c38d407b8dbe01ec25b8d2b1191075666788b483a3134c69541898012033205ac725005700b405a81d1005600b4539402b803e00b4015818909fa2ee40d2873e83a30624015802d09fa007c07081a50e7e306c0984189805600b4148816f834a0332015c02d005602d66f088a680ff297c411402b89fa00b401a801f00562ee4539801f005a00ac27e803517720db4070813118320a6c3cc402b805600b400f80b500fe033637a868a816b02d412487190e221c6c08a8712816b226c44a889d022a225a03fc02b005a00d400f80e100fe0dfc19b8c19053622841248c930e36067c62a855f099e035429780f70a4901fe016801f00fe092438a871918fe1c6a03fc01f1bca1cba015c009005a00d403f8c930346067c05a80cd003a18d4015810f0ada17c2015c02d003e13b42f685c50b2e16bc66785df005502d600f81350169043e6c488b4805704d4016801f0f3e00ac45440b58b7a13b42f685c50b2e16bc0158d03115100ae66788b50056232203fc0d9190a0f04310829b174200b400f89e718aa236a01eca73177100d6235846d115100b601a80b5007a059c0168986807b00d401e80b5005a135400f84c909d217a40df87c10a0a1424244874e806b00d418d803c806b01fc64e807f005a00d42c284d5003e13a406dc5e9099221d42914035807a01fc01a403d816a00b406d803d02de059c21e83ad076a1dca01ec07f005a036c2c280b5021e00f4509816709aa007c27485f70b1217b42b08189170e049c0ea81d90f0e05fc5fd81d104d1076626a801f09d217dc2c480cb09fe1e1c0bf85430fdd075626a801f09d217d42df8707036705fc07141898e9a215c4fd87d682cf23ac07082b6821f1354016801f021e13a42fb85890bea16fc2f6856101b601fc0c48843036620f435d8b87024e059c38381bd82fe314a0d9c07f108e02d4070885082cf11ec0b3873c83131354016801f021e13a42fb85890bda15d403f80db0b0a22340c487730fee18fc4b2418989aa007c27485f70b1217b42b08b870f0e049c0b3c17f17f6150c34e410f81b600b403f883519b6161426a801f122e2ab205ac07f005a043c0b38585016a1dec0c483ab13e106260c4801f0ca2032a05ac07f005a059c087803d0b0a135400f84e90bee16242f685750b8a062405a83a3036606f40ea8c1303f237e20eac6ef076a) (q (ReplayFast.packedGroup 6 0xdbc1ba87e11be22012000c00100ae029e0848af680af04ec5788001020e29bc01280ab01de2a140538a9100ae053c56840a781de2a140118001020e29bc09d8af115ea0a0c29885370b1615ac053817902d605c457c8ad1158209bc17a813505fa020a053c0ef150a02ac649802301c20004083813b06da0bac05380ab0002041c09d836d05d603bc5428a6f15e204d40a78ad10626060457c40a7820e02e404080a704da24cc1638293083e137408140ef8156324c000810702760db41758a6f15e22bd41418699012e0bfc29f8cc70396101401c810519ee2b445738139039a2b04574817117c102ae57a82d915e60c4409d8af10002041c5378025020a2b4454885310b1e368c2ff83cf15f1000657a813b15e22aac00082e705b20ba457b8af314de0d7401280951b422a142ca85990aae14e47088a9115822b440b48c4280032aac57a80ab00022bda055c13b15e2045c16b8a6f15e60c4407780951b42347454285951266155c05580a681df0b5c579811714de04ec578835706be2be4077813501e20f4456840f19926008c04e8bd70a621564049817502522b02077c2d715e604ec578811714de009457d80570a62163c1428419092e05ba000caab06da00041ab835b06ba2be457982db07a2048a000caab15ea04ec57882e105b62bcc6d085910b2a14f42ab8e111582000409a814b029a2b4454280290132337a000c2db15e636842ca85571c222b0409d8af102222b440af80f101de085c00082a105fa0bfc5f78a84854336842ca85ab0b22163409d8af105060a8403f8e4f06f205d430442e186da2aac57a813b15e229bc01282e100ae14c42a88e1115823934091405794de015c7068933014e2a12170c13b15e2009409a8699150a053c0a68ad11582114c548413b85be0b8c1688af714de2bcc09d8aab06ba2ddc57a80951b422a142ca855d0aae02ae0a680aa82772ddc0828ad105a22bcc1718a6f05be2bdc57a82e102e20d3c09a814d02762a1457c800701290d3e0b8855d150a02541ab835907aa2be2170caf501c20b840828ad105a22bcc1718a6f05be2bdc56083610aba2a1404a813906ae0d642048af904660d3a1b0c0231926041456882d115e62bd41718a6f05be2bdc09a813b15f205e4049413b86b204ec137425f822229ba0c0c36107a9058e02781228277159c6d04137820e29ba058c10515a102ae7088ac0812b2f94706407582222b42029c1051555008e04a80a901562a14537802300a602a40578ad100ea058c0b0815d02be2be45778ac11556320405f40758a6e15ac299853d0a6215640558a6f015e2b440548a8501622ba404a8075153e04ec0c0850104be2b9c577823d026e2b0203ac5330a7a02ac53780a9150a008c0578ad101622ba404a808d00ea04d409c8e4f158118261ed8af880eb140403a8ae703962e122fcc515193d17c611b8ca88897124c215427587322ed20b3c47518962f445b540d3825e059c069425384a630e424d822918c603ec13a42a985520c9c22543cf86ae0f3a072c0e5040d08861298229044117ae53588808bc7145c5ac45ad847216b21ffc44907fd0f8e1d483e28813182420440a5814a35aa2efcc891839176e494877d02fe281a2d9cd150a0d00b6649802c8b3b29ec1cd8a62875b11c41d643e388d22d8c2d9859d17e90ab61c582ac83d338940f483e28baf136c27c41e783ce08222e7c4cb099a1f4a001ca7b15c22be459f8b2d013a000a18bcaf3062e2be2080c2150072068408083dc87fb13dc10a4101898a0ff42718101004116f622d82328b63382c0d88cea844b08943ff42218442138433344f789ba14546bd84f702121a8a2bec399046113d628a845d09e915ce14b82f688631ffc218455f98020d22292c983053a26fa0d8c0fd0a4a17ec0d88e66844b03f416585251a9a341c1124509838e08fa283c02b068f37b403f41d988f20afa03fc02b080a01fc284864880ff076428384b709aa279c300807f11760c6c53984ed0bda165c29383468a0f34ac5cd84e90bda165c2838a13137627f473a8527818e2a82284c31d03b1141e18d81d9880a14242b984050a120764283855e83b310140ec8527080a1424235897c8ae7111c3e64509803e1424015452b925e09243c145279b4a0d0a284c1d9173614241fb85268a1311dc676852b09aa29ca0ecc1d90a12110c22383250f95142628481d90abf22b426a8b6f07ee25f2284c3250a1107660ec802a881f1d4c124890483b30764192864883b3157c26a847719da13a41fb85ed0b8a103c14e81d9033e068c4dd86cf059115b6347874c8abf11dc2b681d9033e068c471865711be0fdc67689e7046a0f9400e855e86930a741a445618492303a2afc0190c6906be22781ae828b0eac0a242e585ca1b120c7cc93031d10c665b8431145d151e0fd86608a4f284c08a89ba8a1311dc2388980868712cc1a1419d83f61282080c1010339026e28483710135147e27e89e28a131424234847312a1088661c8d7318c60882284c09b06e21a1a110cd43044113c61d78c2888f711ec413434386862ab2243c4870f3513ae2228cce899f09246b44487977e24dc5df84868973033c06e8020896307ec0eb43ff88ea0ffa256c623199d039e64280e70c420acc1528618893f35944bd448986da294a243c1fb107111ee62385cf1c35) (ReplayFast.packedGroup 6 0x1ec05a803506da03c4269810100a20a6c070821e820306fc07082ac81e7007c0e840f1816a00d4282801f01e20fdc3b183ab059a2dba05ac36d01e6040408187550eb20ea40f680b4820704041db83ab129607b44e0410186a60e02079c03506da0dc408083b7075603cc18d893c81e703cc22088b2820304043b384410e8904061d4810106361cd2080c0f308821cea079c1ed097903c63ae83ab138500d613d8b4901e22d246c986d31b76213c01a829b00a236da078c3af074a0dcc6c9894a81df37f450540eb848e11e42ba8c3118c903a601384e8813f080404f40e78b020402071cd150f9d03661d482aa802b003400a40d787660d22054c3c101cd02761d4809c8133091c04c40878152021a066c4030cb102fe1d38d3a816308bc60840ab803e050a053c3711ca5028619e8264813f11cc250409d88da2fd204cc4751809025e0d38424812b03cc49f4089992619e2042c47309e1020e64986851b71020611683fc80ef2a744d1407588da31d2038c235000101b60db804e80d3035c074842480af1e5453a405582de36b2029c93b142e05fc3c54051803e3152027c1ad0001010e47288df091a238a01fca7f03722c3a01dca7714fd00de0db80008067007c086402f805e1c846498100805f324c5de83fb032a0f740384029841637da00ac0150036027a012c235003a005400d83e4804700fc04e8bc30049001e22885f8800308540008029155600cc578810714de009401d8ad08003008c00380010636020c54285370ad600a455583d9020a2b447208d43158100a60758037005e29bc01482db15e500be0178162806f000401b83e715f100de01b8ac1005e2bdc02185570a6e097c01dc0070002008c7068a8507de02045b38082806f00dc011860e806f00bc075802915e60b6c0914025804a2a42014c02906360002014c023000e020c54282bd005e2bdc00083d900522aac1ae8037062e0f9c568803b1c5a2b0201dc5551c8100a60178af700662bc4003810714de3834298858f1b462be405f8028806f008c0038083150a00bc57b803315e200041ec835d0bfe16542cc85ab0a720de47068a6f05d2007c57d4033805e2bdc003800107b2008c1688af30aba2a140198af505c629bc70680950a6e0d641ae856b15f22aac1f3817915a239045608069012500ce01782e314de0a24184806d000e157454282d115e600ec57b8e0d0a6214dc2a8856b0b5600cc1a082bb04d602e405d8aab15820d747084033805e2bdc003800107b20b0c1bb8aab06b202e40828af91a2e2b047208ad0805f0e540004007805e2bc40038a85029e2b440a68ac102ba000409a83d9006629bc012809d0a8a060a019c2db00022bcc18d802f15e2045c57b8007150a053c568814d1582057401981350002008c04281e507b22ba405081830ad2164c6d181e915f100be0038a85029e2b440a68ac102ba04d400082d1005e0b8c537402f87b202740c1856b006e0c3453281e103d22ba457383170111001e0288ac1009e2b440178a6f000e2bc4000805305be2bda029c069012e04d41ec80231c1a14cc29b853d0ad6060c137816115f22bbc2dd827115ce14045744051809e01bc00083bd1aa5013e0038af1026a00040a58ac100a605941f383ed15f22bdc02185530ab604ac1cd8b7715e900be00382e315e1001e0038097013201d453740078002001c57b802f1556045c09a83d914de0fb45688e550ad214d4706402f800e029a014cac100020f6470685370ad639040584007805e2aac09a800705fa0bfc17c8af4800f00a40038136805f0db4017835d06b62bcc57c800101d60b6c1f38122805f00a409a804f0b2a1504017807715e60bf417f8b8315e9013e09a800107b2155c2b58e111caa2b040a58ad0805f0a0416282c108320c6424b8afc800f383404b860a800303640008023000e0c2c0414007800e29bc01180e102222b4416d8af3022e2bdc0838aab06ba0ba457d802f000201b409d804f065a014402a867f00ae2794222843f13aa351c1c840579bae2df427c84c11c7e015c05589cb02fe1d6a055c43b087e176a02bc90b0876242202ac6e7083e1f7c5be817f0f6501466f88ccd1c7e08943ff80cd0a75013e000831d05f1001e542805f02762bc4011803f1c1a025c29885350b1e013c21a82e705b22bdc5798da305022be40288057065a12ac2518ae915fa07c418c80550bfe056c003405780723834299853d012e04ec578802901c22d245238a4905fa14fc03b8cc70396092c202847919ee2b9c0e681c10ae2148a028c04f150a04ec57882d915e60a0470685310b1e0b9c57b8da301c2008c028832d08ba128c20f8afd06ae0cea028c03915f2025c09d8af105fa14fc66381cb080a34cc0d48d171711013e0678afb150a3834298858f009e0004036802300a224cc02b832d15120bf429f81cb0c66082202bc00102762bc418e84a515fa29545c18af280a32bec0278a85000204ec57880e1018e008c5238a4900720144202840700ae14fc0e5800f19ee2b9c0e68ae917ce007c104823b1031015e03682fd053a0cb43e886e500e61e3c1368203051e1ec424482ea80a32bec70685330b1a025c578802900da2d240118a4900ae0bf4180832d0932177c02886eb0fe61f4c1ba8c0d01c604fc6054057998e0a8c13f828104d62bcc3f982d715ee))) (q (ReplayFast.packedGroup 6 0x271c03589ef06e634244ff8329039218ca035c4d5042e0d1c4fa87f1035a27dc6a381ab0e42271c0d081a70d5a0b2419289990f7627fc19883710892149c6354065846e17c401b406380d609cc2a5406183c633da02fcc93056223da02ec58319c1004612580d6800f1b340088007003e021a008c6cd000e004412e802b00c201742ec85dd0bd216d407486bf096e13443638d470cf62d8c355405d800e004412e802b00ca017c031810108d21afc23284b501d217b42ba809900b9040608086c7021a1b5435f80070022097401584e1003e019402f8063089a15cc5808a9b03c22e12086c1010d8e351c35f410180ca018c1fc84650d7e11bc02ec1a50c8500463318101000e0174008834704520c942d8811680231afc008810182021b52008c637064a00440868117800e018435586b7097e1a7a086c007064a39cc36383fb089a0e1c4ab808f178104060038011020213a400f80068203001c24c801109a6134436381010cc60174705822903621a7a080c0070caa18dc62386d48023198c00881010daa17b42d7851d021a30e46b98e0b093633dc07d8bad03c639340f5410d800e018403283470d4a15fc08641018daa001c0d381a1034a017c031851d08fa0ca422c8cbd003e072454540118cc6004400383470d7e069432185ed0aea11d40808636802317b42ba8663022e072c1148010822f198c2f685c5022e11c42a68bff0c76001c013805d00c2019402f8e0b0452126c0cf8c3508161b1c1f984e1098e046c5648a93029a2b2a08dc4e1017a0a5401041178bda15d435f8229034a190c008c05f00c611d408081d703b607dc125860d00220022086cb9b0d05040602f80630961021e6678c2b17fd001e0808663022e190c31b811b03f2092402f806303a615ec2b18bfd023a1b6c0438239021a1b54003806d0d8d043632583250c9d021e0fc86db0472045c080849904120434032805f151a021c583411d8236092408b86db021a0404030805f00c6137408e849903fa026410485790b0e098c126822d1a8a2b0a08ec11b04921b6c086805f00c6047440b81f903a615ec2b18b5b0c35047636d84dd0236092402f8063045a115c6bd8c2f0d8e10d408e847907ea3884205411d80be018c31681f903a615dc2bc85710b0e07046da82628237043430f41178db60434080806100ca017c355861f0cc60eac12481170d2215fc2db8565028e031c5d241178db6046c35b8517021a187c080866304921aac1d5806100ca017c052869f066a0e840a285b702fa15940a380c7022d046e086861f0202046c124866282371b6c080806100ca017c355866302fe051419985ad0d21045e1dc838d080233f42ae8b7707e2344c378410d97561b6a025c04b02ad04261c9803482031b6c05cc3990069026e08482148007040451a822d1c0e13dc0808a351756040451a810d04ea143c26e819f1926381c01c822d036a089c05c802105260a5c297822316b6123c082810719d6045c0ef81e1047a2fb4630829116662a5453d8b2700061a6404d41179b0e381a086c10d020228d4703803909ba06a467b8199171235845d58b56821b04042de8a3482033454013810109d233ac4af4101821a04042f68575022e203c3c1888703f207fa08bc5f70b120434080880f0f06221c4bb854302fe0c6c508410d9a2a06940138253143e14ac3c18625136a0504517410184a624ba07bc0f70b66189403f40f781ee0d1c0e5840501ff382c67b8c3881ef141c07b81cb01f3002430240f7804e2d2423c834281d703ac2a140d18ba6118c51d40ad8ffe0da2052c3371bba029415283371cca2e841be8243048208fc6a181970ca602b42f780ff07a62de2062ce27004102b6649804f0041029605280e106fa1f145d0862506f60f4c6858d4317363802052c37d05aa02940b6817715a6048a052c2d5054a324c0cf83371cca2e841be86010bde0814068802101ee38f408e80c5014a02b411e8c8681e71424004408f89c60b2c0d7844f0e420054066802f04fa08740478da881af0fd421d81d881372a1c52b81b9151d013e0cb8d5f171100d611b851909f6117401a851909f6116c06b809b0b4631a402788071866172c2d48b9b01f1013e0c48231036e026c079804f11a503ce28c84fb08b6062411881b7013603cc28c81890462035c04d85a318d230cc2e5806d0b5223142a48b9b117503e63f587fd0a921f72079c8db009e201a06bc0d70136168c28c84fb086a2e6c07c845b07ea03cc73589bd077e102a07cc51909f6116c51440f3806a285206bc09b0a3206246348231118606dc027881681930e8c1a68b488137085404d818901c226d204dc519031231a44ee8519031213ec21a85a308b603241988a1f1422026c2e585a901ae0c6c4bb40c98a92169c2e48a1f0137333c51740358322146427d8c6904620ba4098403382060c8401980f313c600cc04d802b1a2a00d400f83550ec609246ae40338066077204dc03303ba032418d80350a0e126c06389e3131e25542af8333138d00ce019810d022e0324192809b006a007c26481a50a3e042c12781010ec6255407c86608067032419281170136043401a8371053e00cc1b887530496069408d411786360322086c0e301930324081c0e1173632d40154101955a134c43340f19a2a00aa01ac035016b34546f6802a806b) (q (ReplayFast.packedGroup 6 0x1a61108416809300cc00b8651003e10e45dc4037802e17aa013c00d016a007c01980170d86139c2f4865109921dfc5128881135a092c23783b50a45003605a801f002e1dfc0348077135a0ed4013803313ae134c27385ed0b2e2a740638395196a00ac11a800d0092064408f402780d200dc00b86c1004d00de034802b002e1b0428d8235001a068c3948bc1092600dc163820f143d01de03480170d8204f2034c103003e005c50489ad06ea13b42f68597008e39d40638cb5154200aa013c3cd19d50066013801907b2002400f84c91132204c3ce86f308de1c9c12586270bda135400a87ac804f06940134019803200ac01381a5034e068464987fd005f003420d810a804f005c4034019802e201c00c849b018e2e6c00a85ed0b2e08ac01381a5034200bc5f980590fbe2d2403b4059864a042a00cc7bf002e201c00c87fc80472d2403482b1001500661928817034a006403d880e803300542f9852d004e1e740488812802f00645cd8016803300ac31280178a0e006400b80150bda17140138ccf002a17b42e28027022625f200bc0191292345401380170032033400a85ed0b8a333c2f484c9008e088402c874d0492240200bc0150bd2009c264801709663454011807f08ee0c945a4840f0a4501fe01180191291008e68a8027002a17b42e280170032044c00a88f50e82008c1928968804717d42df81b2802f008c00b4019802e141c11582510a0e009c00a85ed0b8a005c6678cb5018e067c0d18725003203ac01985ed0b2e01fc02340eb97e603f42fd407f98ee26ea00bc07f002e223203fc07f068e00542f685c5004e333a00bc0f700fe0d1c2028e0b009206a412b801704c1037626a882680ff16cc03f80150bee16242f685c5004e03743128905199e1d3442b80eb0fad03762d9840500fe08ac10a80dd19ee08fc1268115021a0d0403f8027002a17b42e28ccf080a21144588c64822b01fc01380150bda171466784050966043418e8dc90816202c25a87070f0a117c396410d8a0e009c00a85ed0b8a3454667858482030c94514406d842e01b451a40fb848e381413c83bb1cf1023e0478a4481eb0f8418e849e81db119c30382f281d310d4225405d846a0172073c0e70dba0d2a073c29904aa05a401287bc81bf2c9c592839b158d036e2f4801481af22e43898727103d0336238843c806f106446d8807035a00da061ca25091a28a2060ca190572286a05ec125048102ce27f839e81331084000407980f20c3a047ca410232290a043c01504d101ee115803080d7036c00ac02709da00cc3128ceb004e13b41b682cb002a0cf45d840159926009c27682cb00d60db400a861c80d7009c276836d01d21344272806b0cca33aa035c6b514ba023c07b8919141203dc43c40238452080a003c0070045019e00381ee80630fec227803109c212146de8b871bb209646498215159609840044031889e019c01882b509c20fec0668415010e1b62033c4e105ca0a9c6498dd907f60b4c03d826a8063113c1fd80b31a722cbc6a38419006229f40358cbf166a0a142cc85390132019c7068a968133113c0598b2f0832351c0358cbf166a0a142ca855707f6033413e8099187d01ae1fd8cc900d502ce227802f0166351c5c18b35084e113c6a383fb080a0b5c16d82d116f629f42428cc91652389454b8a1d05fe24cc33b80f509ad02ce017844f1a8e0fec270842b19f62e0c16b82d116f6121466488651c4a33cc6528d05111501ee0608120805f00bc391807a805f0fec227802f16720b7c66484928133085c05980c101862af40768acc810f02f410a402f805e00ca03dc44f19f60b5c0198b3880e331cc2f38e5d107501ae270842880cb0cf41638d3680bb09dc012c0fb047d0036006802480a314546c24047808e2804028857d1236011c500805109ba08b427a825d00ba21c40d2807113e901463f888cb008e280411c8dd700d5011e02386ad00ca135426880df119627dc028887101ee16044fa405180ca1354465802701be12dc02389ef034a02944fa8999169201441ba891b09da126c4c685ec80cb1fc403289f5088e13a42f685c5199e27f2032c04713de132435681a5034e0684438806513fe025c00e887513fa007c23784e90bda38d4041876c80cb069443887f1089211d40a440478fe20b3419289ff008e246c1008c7d0bda17dc2ba858900ca06944388b1317a2171a032c0470fe20c944ff84491236080416689f508e2200a023c04700ca232a023c07b13ea069c35681a1059226643f8832513fe112424d8229018e011c07387bb014e271a03dc7f1064a27fc22482cd08e22dbc1fb89fc80e301442d6899880a301c4500807b12c20a744fe801f00a20454354407180e211746c1407b80e2141c01385b30eda01ec1dd89ee80f70dd427685f50b7e06f2038c34100e2280404385b300f5021e4ff80711402110c23880870eda09241a1408780e216cc500407190ea27fc3f8847113fa2eac3b682491016178424e848d0472375c4fb405d92361fc40fc81cb041227fc03889ef04722934525805d0ade1db202ec47502fe38d402e40718fe208e45ad85e311961364035c06d13ed01963f8821700d628042f88065035a27da01bc235006d01ae0358217178201c2035c217068e27d40d2887103421ab43f881ab035a27dc6a3872112c2) (ReplayFast.packedGroup 6 0x2d42e0870e809700f40bd80a507ad00f604f804b1cc2027c03e809f0316027c1de815502a6031c026806f013e0694066804701ae091400c81c507ee01d42ec85dd0b4a167c05f803d07520c1a03ac075005501360d280b501ad012e04f8cf119260ef40d284c3098a09140e281c700960234249818504b2184c07d8b3716be0394062807b05263672025c245038a13142618047013e33c46f68c93034a035c7008323184a012c1458293067201ec05b848b0056007c219829d009902de06b8019016a071406f8d57043603a203dc07101ae01ec06185c3016a10c2025c09f192609140e381e1077a012a04fc1a501ae01ac05b80890056027c03680f300320fdc0238241025e068c11f854f038a075403a80f10c5200a204fc047020202240178019013e37b4018409f8056069406b83f7006e0914222809f038a17842a680748203011c0938089005600bc0d280d7003203b45d080f10052084418140ed8056007c05a80ec816f02dc02340fd80da090205bc019016e022401540b7834a035c17780fd00da02dc1e080d3015102de060801f06660bf405a846b048200dc0938e19016d03f606b80c107ea00bc03d87ff08c1024e09982448113324c18f8089012603ee09689b904e618ba07cc01708ea00ba07bc0f50f4e237422288d481eb03d421f843b11b103d640b84370f4903c601383c9005103b619983e281d7324c15440e789960eb206ec3a90739017628e832906d60172058c01d0756011a036c0b10c4a01b43e4867c816301b43e4867d1a2a0c9412681a501b9013602680de80db006411e81c5064a01b405881a50c5e035c02383f7004e00ac17780750bba167c2da8b470052029405a809c81630c943e4801909fa093407381a501ae02c426580ae81cf069439280dd8f92006427e80d70dda11ac057c0270062133c00e406d80da1f240b6822b04b501b6192816d0f9202bc2b781928017002c03640db801603ea06bc00b1455034600580f4819b002c07640cb8016039a061c00b01a1014e00580528183002c51a40b580161492058c00b093d02ae0058304814f002c1bf4097801609e2048c00b090d021e0058e6c80ff002c73c407b8016396a03bc00b1bc501c600583e080d7002c36e406980161b5a024c00b126d00f60058946806f002c40c40338016223a018c00b127500be0058a3c8057002c4c14029801627a2013c00b142d008e00588e6803f002c4df401d80161e2a00cc00b1475005e0058892801f030c060400d803a025c007400b80162e6c00681a5001a009c011800b002e00643cb8029001215b46a380050342113c5a4801f046a2a8454b81c9018e2bfc05381cf10c100a60068023004e005c00c8dcb0f2e00cc6a3801f09d217b45a4800b0056211c055803d137500660158017001213f400c80291122092c3c4401980562e8c00b800909fa003401380231692007c00c8d470f2e00cc2768bb90bda17d42cb85bf005e213443c885b0e1a1cac433402f849634243a040298046005c5a4801f005e13cc014402f801a009c1fd8023002e0abc64e87971692007c0198bb880532e8c5564027801a0694013800b0046005c5a4801f0032002401580870bda17a401b8503005200bc0a840298012140c00f80870bda1324018801f010e17a40048028806f2d242648037007b165c5a48aa109761d5c65040318f1228543938890805f22342648e5f0f0d00a661684c90052221c72f8782805300a423d402b802e0024005802f0019009e0058023002e2d24006801f003213244d180870bda17cc2e880270012035c015802f88fa0c741e2842c80570a7c1a28cff0b360adc211856c8047002c0068229002b00c4129400b805600542f68017001a007c26481a5034e068401184670a22120c23e84150826079c01e8071161a293c109859b0cd2002c5a44023805600340d2801700460e8c0178c9d01f201aa01ec00d034a005c07c402f8746069401580150bda13241e1831d10ea2e8c302859a8047139400b8023063a00ba01bcba30b35008e078800d0342069c0d28017006e008c30281a1034a00ac035863d132e025a011c669004500de272802f8a42144a00bc31b001a0694023800d064a005c00a80370bda223442688910a9a0bbc62e807b110d005e017802b077a06344418325002e21b201bc02f064a00dc123803d1bda24e201ec019002a17cc2968c9d003e067201bc00d005e327403586d30f7500be64e8047005e1dd403580470eea00bc64e8875064a007c00c803709922ab426a84f30e3e151c456403781ba00f4556402f801a18140d381a1192600ba014c48d07fd009e0d2800c802f063461383271a9e084c014400d802e02d43bf800d002e22045128027006e0cdc05a86510992011c024800512e6003c03982ef05ee2a4c1be8213021e0d42024c725004d00de0198037004e003405a800f002e194400f8725108a1e44002804705ee28944408a0912e60e2c54c4037804e003405a80171736105a013c00d016a005c01380490efd009e01b800d016a005c328801f099201dc3bf8881004e397c06d80ca804f02d401b800d004e01a400b810080ef02d400b843880d3005c3bf8b49002e19442648069002a17b42cd80b1082d01a65a480170ca2007c06580498496220201bc00d006d009e00680b5002e009c03485eb0091)))) (q (q (ReplayFast.packedGroup 6 0x2ef4111400b800a0e6400282150072093411f8197048202ec649800b04fa116c253838f09f5002e0028d8b192608541268241017608fc0cb80390042066c0e28015004a005c287801f086a1154277848f0a5e016c00c8023000206b410c8a11004e0d1400580a117b60dbc4ee400b800a362c00f8455049a08fc10a819b004a123c00c8015038a065c21a82410176324c00b84ef0a5e00e40308bad0042143c03c80950046000410c8027001e06b44e28d01003a002c5d58e0907e614ac15f4027800200fc0838abe8047006c40384ad10250066002801f08aa10d4126823f1b16071400c801b0f5212b43d24019800a093411f819b0002007c6c58455091e009400c82e9003f00141268017003a085411f80251b16066c12085d716f630ec247801f1c5e01043d68933161a2d0459a8111062a019c571401f800a093412085d718762dec11f80251b16066c00a80f717b6007c40b8807086e00144ee8a1106de16b43ea401f800206ec557401d800a143c10a823f032e2e5c00a8d8b1926090405d80390042031c0cd81c5024e0bb468c8d59052e0f7c249828f00ca0cac26c84ef019230ec1978089008e007c00e815902de004200ec697003a03d406a84ae803f090461d8215047e0054063819b038a049c7178697003a12bc02a80d4802f0014126824118d213ec61d8016803b22e446885a111810066021803e802f0ba42178122802b001428b8015049a0e4c5c0845b048208fc10a80bb0072018428980a305d200b200ac00517020ba40028019002e2e0422d80510bc62eac26c85ad0a2e007400a8027008e008c00f4027800a2eac36886b10a25008e1d383ab0dc9007e27f8817100e039c4074015800a0e5c00a8c9b07d6002c091401d800a006400a85e309b206dc000802500ad006e551880e8033001400a8017174a033c2548bab17020e5c04982e900c5005e0848004802b2d6c002400d8fd60f243fe400b842a041c0828c3b017900262d680058012017c0024009807a002c004800c8017002c00e80170056002401880d7099621d433081f9006d002e392800480132e6c002c0090032016401b801b001610fc0608009088a035c6a3802b0032005c0fd8499009a001400e8073046a317c546400b806e007c266801b0032005c0fd8009005e002c6a3844f005608d46f6805914a20074013824b0109002e00a8023006e002c004402f8032035c00b802f009a0074125809e802b00241148015003203fc004402f805e02c200cc037003e069406b801b088a00cc01581130b96167c05a8019013a011a019c0cb001100be6f68008803700bc00d80330012324c0c34033831e0022014c39b008d006e11a80098062007c2668033003213f402680b10012006c0558075002d00260068325002e01dc0188009005211fc5a48033003e00dc266859b0b06150c03d8052805302ac1e18044801301240558037006600ac0188017003e00740398009000a00a4192802700a60dbc2a18583011e202a024c083008b01f401e850d192100ce068801908de0232016c17102d2048a008c6b313b900360238049024e006400d806d034a035c11f81c5001a0044015846b01b90036016800d00360eec0d280d709960124093802d01620064235806d047e07141fb8c1500660bc403b85e505fa072c01380b10166142c2b283cb003a00c40348053015e2fec2b08dd503ea0112019c335066600cc014404981fa006e016800d034a01c401680b100ee035c265802f006e021c2228c28802300b4006c01d049200c2004c00d001203ac006800900f6144400c803d08fa120c286804b0066133403784fd00d60e0c0c5802f003e00ac1f883b30bfa0f1c0238b9501b10036008800d04a600dc011800b846a002a006c00d005e00340088033099a01dc07c801a806701ac00f401b8122030401b80b1015610fc6144011803600446d7401b801a02c403580d70dda025c00c8077006602ac301801b0b9213ac01b403384ce137c6498011098e100c25c8aa080230cfc008401b902e00cc7028048801b324c00681c30ba900465c3801b06ca04ca006c04f19260304008800d034216e41b1401180ee004406b404f9926017200dc01b009d01ae02f8a3f00d60c941be8ba90b5a035c06083f50e4a029403f83371736022c20685cd0b1200dc00b803100a6150a035c0e100d5027e6ae8018802302c401b801700220072049c9b9012501ae1be804709fe16b419b82fb0162306414d8c1b014a1c940538b9b015602a4035809e8153035c05680c0813f0df460c82b3066e28c4641408d834a005a041c51100f5013601e81a7005a01ec0268009082a10440d0808305f23824071407b9bda012c0378031009601f401781fd008e01ec00f83a7099a13fc0b3407d805a217a03dc05f007901d6702803680df091c018403d807a37b4026802b008e0ea427f80370096035c265802d01b600c2026c02d0a51012e0168016807b0024016c019034a035c016812f008e049c04f8cf100fa02a4076802e805b090404f803d005a2d9c1f4862e805b027c01e804b034a035c00c83f7078e011c649802d048a07140e38075040e177400f85b501b200aa016c09f007a012c1de80d30059012e1de83e7166d00b604f8cf1034a37b401e817b008e035c0258e0100320fdc01682450182071403a85d9005e) (q (ReplayFast.packedGroup 4 0x136c032800d19de324c12d821506ce05cc5c48039090100360028419000e00346f881b70002002c009c2d9163100360028b930921001e0028419003e362c24a801f002610640db80010016005400e82cf001a2f541ea83d116462c6c143815b15b607cc20e8315162e001c59082dd14e9003600284190026007c00e82cf006a002c0068c3b19de2b1458d8029163d0036009801f003a10640db80010016008420e800d163a2ad41ad8b1e801b00140db800103e60b3c01a801504b60a1c0ad817302da011c06f800d167a2ccc57082dd062a001c2ce400d801a005a010cabf167e0d6c59d401d800a00d420c81b70002002c00a8b1919de2f5400e4013800a10640098399000a362c2484013802610640db8001001600545ea8b231632107416c8b20802710640db8001002a004c00f89d10042008c20e802505b22cf2012c3db05b22ce2011cb3b07b62cfa010c005006a002c0118b2300422b92011c005006a10640db8001083a0b640058b2115c600860b6825a803f0e640024013800a10640db80010016005456789d116320e640028001006a004c1ed825b02da2b742108ae4803b00040098acf06b62ada008cdd70009003600681ad0021006605c80048017001405c800a802f3704469400f8afa0012005c0051bae0014005824d09ba) (ReplayFast.packedGroup 3 0x2b7c56b801303fa396200cc017002a2d241d883af1bb61c943714017802a1ff2009c90512260dbc3da400d8f7e05fc3794007800a0144002800d000e16b400c83991bae33bc64984a904b62e9c106849502e608545c484b900ca2774010801b002a03bc1a2836f161224bc1008a32801b001402880050022001c00989dd001a002c00b80190b5a0e6458e8d3506de2c0c48282011361005e0028011000e003405c8015141a002c48f82011a6a2c0a009c00d002206dc0008005172637c41c4800b1a6a0ba402b400d8022203c003c005083206dc000800b000e0e246f88b93001a2e9c24a8012801b001400383850712))) (q (ReplayFast.packedGroup 2 0x6e469a800c802710645de400d88322c3c5828bbd0131002e00280071be211546754009800a2eac0028013000e00240d285cf0032005c0408817001e002c006880708e222643df87030519004e00280070b7a00140088007001e02041048017102e002426e80151c0e2e5c119839919d606540068227020a) (q (ReplayFast.packedGroup 1 0x400180111779000e002800709ba089c001809b1c3d000e00180068003001420c80070102123c0058009001e13747038e170026089c00081070076) (ReplayFast.packedGroup 0 0x50472))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20488 : (runProg 6 (evenMask 217) (s20488,get4 s20488 0) p20488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h87 h90 h93 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5179 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1200,Z1200⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z294,(R (R Z5302 u63 63) u127 127),Z294,Z294⟩,⟨(R u1 Z1663 1),Z6926,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2813 126),Z4566⟩,⟨⟨Z535,(R Z5613 u117 117),Z535,Z535⟩,⟨Z1943,Z7676,Z1943,Z1943⟩,(R u62 Z3181 62),Z4930⟩,⟨⟨(R Z779 u12 12),(R (R Z5751 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2274,Z3613,Z5048⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5213,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1388 u89 89),(R Z5857 u117 117),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2632,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R Z5442 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1735 u36 36),Z7105,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2904 u40 40) u64 64),(R Z4624 u109 109)⟩,⟨⟨(R u76 Z596 76),(R Z5634 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u104 Z2070 104),(R Z7739 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R Z3315 u127 127),Z4980⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5771,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2320,Z3707,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5260 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6043,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2675,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z5477 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1787 u36 36),(R Z7322 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2955 121),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z667,Z5711,Z667,Z667⟩,⟨Z2136,(R Z7768 u28 28),Z2136,Z2136⟩,Z3376,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z5790 u109 109),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u126 Z2393 126),Z3763,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5281 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1620,Z6753,Z1620,Z1620⟩,Z2740,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5503 u117 117),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7450 u28 28),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u121 Z3059 121),(R Z4908 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2233,Z3452,Z5027⟩,⟨⟨(R u82 Z1108 82),(R Z5812 u117 117),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R (R Z2480 u40 40) u64 64),Z3827,(R Z5159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5183 u84 84) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5842 u63 63) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,Z2581,Z3879⟩,⟨⟨(R u7 Z317 7),(R Z5307 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1692 65),Z6969,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2821 u117 117),(R Z4576 u117 117)⟩,⟨⟨(R u76 Z576 76),Z5619,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u104 Z1951 104),(R Z7693 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u62 Z3193 62),Z4934⟩,⟨⟨(R u76 Z795 76),(R Z5757 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u76 Z2278 76),Z3619,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1421 90),(R (R Z5861 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2660,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5458,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1743,Z7216,Z1743,Z1743⟩,(R u104 Z2921 104),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z620 u29 29),Z5640,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z7746 u28 28),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3326,Z4985⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5776,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R u62 Z2356 62),Z3713,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5265,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u62 Z1516 62),(R Z6411 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2684,Z4334⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5482 u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u100 Z1794 100),(R Z7356 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4714 u117 117)⟩,⟨⟨Z678,(R (R Z5716 u63 63) u127 127),Z678,Z678⟩,Z2161,Z3388,Z5015⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5796,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,Z2402,Z3780,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5286 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6783 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2774 62),(R Z4524 u109 109)⟩,⟨⟨(R u90 Z486 90),Z5598,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z7578 u28 28),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R (R Z3093 u28 28) u64 64),(R Z4914 u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R Z5737 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2239,Z3471,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u82 Z1121 82),(R (R Z5816 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z2490,Z3854,(R Z5163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5187 u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1251 57),(R (R Z5846 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u82 Z2593 82),Z4086⟩,⟨⟨(R u71 Z327 71),(R (R Z5311 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1700 65),Z6990,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u76 Z583 76),Z5623,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u7 Z1990 7),Z7701,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3207 126),Z4955⟩,⟨⟨(R u76 Z803 76),(R Z5761 u109 109),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u100 (R u76 Z2283 76) 100),Z3644,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5241,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1427,Z5866,Z1427,Z1427⟩,Z2664,(R Z4178 u84 84)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5465 u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u100 Z1752 100),Z7244,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2936 57),Z4663⟩,⟨⟨(R u93 Z637 93),(R Z5647 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u57 Z2086 57),(R Z7753 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,Z4989⟩,⟨⟨Z958,Z5780,Z958,Z958⟩,(R u62 Z2364 62),Z3737,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5270,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1574 u29 29),(R Z6563 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2697,Z4362⟩,⟨⟨(R u76 Z470 76),(R Z5490 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7413 u28 28),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u57 Z3020 57),Z4722⟩,⟨⟨(R Z699 u94 94),(R Z5721 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z2186 u122 122),Z3422,Z5019⟩,⟨⟨Z1092,(R (R Z5801 u63 63) u127 127),Z1092,Z1092⟩,(R (R Z2449 u103 103) u109 109),Z3789,(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z263,(R (R (R Z5291 u63 63) u109 109) u127 127),Z263,Z263⟩,⟨Z1651,(R Z6829 u28 28),Z1651,Z1651⟩,(R u62 Z2783 62),(R Z4540 u117 117)⟩,⟨⟨(R Z518 u12 12),(R Z5604 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1885,(R Z7589 u28 28),Z1885,Z1885⟩,Z3114,(R Z4918 u84 84)⟩,⟨⟨(R u71 Z742 71),Z5741,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2245,Z3510,Z5037⟩,⟨⟨(R u7 Z1139 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2503,Z3861,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,(R Z5853 u117 117),Z1358,Z1358⟩,Z2613,Z4110⟩,⟨⟨(R u7 Z336 7),Z5434,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1706,Z7023,Z1706,Z1706⟩,Z2878,Z4610⟩,⟨⟨(R u76 Z591 76),(R Z5630 u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u7 Z1996 7),(R Z7734 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126),Z4959⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u100 (R u76 Z2288 76) 100),Z3651,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5245,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2668,Z4214⟩,⟨⟨(R u65 Z415 65),(R Z5469 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1756,(R Z7253 u28 28),Z1756,Z1756⟩,(R u57 Z2942 57),(R Z4680 u117 117)⟩,⟨⟨Z654,(R (R Z5651 u63 63) u127 127),Z654,Z654⟩,⟨(R u121 Z2117 121),(R Z7764 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359,Z5005⟩,⟨⟨Z976,(R Z5784 u117 117),Z976,Z976⟩,(R u126 Z2386 126),Z3756,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5274,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u93 Z1591 93),Z6729,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u100 Z2704 100),Z4430⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5496,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z7442,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u121 Z3046 121),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R Z5726 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,Z2194,Z3441,Z5023⟩,⟨⟨Z1100,Z5808,Z1100,Z1100⟩,Z2454,Z3805,(R Z5154 u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5297 u63 63) u127 127),Z270,Z270⟩,⟨(R Z1655 u94 94),(R Z6844 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u62 Z2790 62),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u76 Z525 76),(R Z5609 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z7594 u28 28),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R Z3121 u122 122),Z4926⟩,⟨⟨(R u71 Z749 71),(R Z5747 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2267 u12 12) u36 36),Z3531,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1193,(R (R Z5832 u109 109) u117 117),Z1193,Z1193⟩,(R u57 Z2518 57),Z3866,(R Z5175 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5180 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1223,Z5838,Z1223,Z1223⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨Z295,(R Z5303 u117 117),Z295,Z295⟩,⟨(R u1 Z1666 1),Z6960,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2815 126),Z4567⟩,⟨⟨Z545,Z5614,Z545,Z545⟩,⟨(R Z1945 u40 40),(R Z7688 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 Z3183 62),Z4931⟩,⟨⟨(R Z780 u12 12),(R (R Z5752 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u76 Z2275 76),Z3615,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1389 u89 89),(R Z5858 u117 117),(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2635,(R Z4146 u84 84)⟩,⟨⟨(R u71 Z361 71),Z5454,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1738 u36 36),Z7126,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u104 Z2910 104),(R Z4626 u109 109)⟩,⟨⟨(R u76 Z597 76),(R (R Z5637 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u104 Z2071 104),(R Z7740 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3317,Z4981⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5773 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2348,Z3708,(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5261,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6063 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2677,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),Z5478,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1788 u36 36),(R Z7343 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2956 121),Z4702⟩,⟨⟨Z675,(R Z5713 u117 117),Z675,Z675⟩,Z2147,Z3382,Z5012⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R (R Z5792 u109 109) u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,(R u126 Z2394 126),Z3775,(R Z5139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5282,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6769 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2741,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7451 u28 28),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u121 Z3060 121),(R Z4910 u84 84)⟩,⟨⟨(R u7 Z714 7),Z5732,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2236,Z3456,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u82 Z1109 82),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u104 Z2482 104),Z3829,(R Z5160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5184 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5843 u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R Z2582 u18 18),Z3881⟩,⟨⟨(R u71 Z319 71),(R Z5308 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1694 65),Z6980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,Z4578⟩,⟨⟨(R u76 Z578 76),Z5620,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u104 Z1954 104),(R Z7694 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R u62 Z3194 62) u64 64),Z4935⟩,⟨⟨(R u76 Z797 76),Z5758,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u100 Z2279 100),Z3620,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5237,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5862 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,Z2661,(R Z4166 u84 84)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5461,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1746,(R Z7217 u28 28),Z1746,Z1746⟩,(R u104 Z2923 104),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨Z621,(R (R Z5642 u63 63) u127 127),Z621,Z621⟩,⟨(R u104 Z2076 104),(R Z7750 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3333,Z4986⟩,⟨⟨Z917,Z5777,Z917,Z917⟩,(R u62 Z2358 62),Z3729,(R Z5099 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5266,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u62 Z1520 62),(R Z6493 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2692 u36 36),Z4343⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u100 Z1799 100),(R Z7359 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z679,(R Z5717 u109 109),Z679,Z679⟩,Z2162,Z3412,Z5016⟩,⟨⟨Z1076,Z5797,Z1076,Z1076⟩,Z2405,Z3782,(R Z5145 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5288 u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1640,Z6791,Z1640,Z1640⟩,(R u62 Z2777 62),Z4528⟩,⟨⟨Z493,(R Z5600 u109 109),Z493,Z493⟩,⟨(R u100 Z1868 100),Z7581,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z3094 u28 28) u64 64),(R Z4915 u84 84)⟩,⟨⟨(R u71 Z736 71),Z5738,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2240,Z3472,(R Z5033 u109 109)⟩,⟨⟨(R Z1126 u94 94),(R Z5817 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u104 Z2495 104),Z3858,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u82 Z2599 82),Z4098⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5312 u63 63) u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u65 Z1701 65),(R Z6995 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4594⟩,⟨⟨(R u76 Z584 76),(R (R Z5624 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u7 Z1992 7),Z7716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4956⟩,⟨⟨Z808,(R Z5762 u109 109),Z808,Z808⟩,(R u100 Z2285 100),Z3645,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5242,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1430 76),(R (R Z5867 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2665,(R Z4182 u84 84)⟩,⟨⟨Z387,Z5466,Z387,Z387⟩,⟨(R u100 Z1753 100),Z7246,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2938 57),Z4666⟩,⟨⟨(R Z647 u109 109),(R Z5648 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u57 Z2089 57),(R Z7756 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5781,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u62 Z2365 62),Z3738,(R Z5118 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5271,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1580 93),Z6718,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u100 Z2698 100),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u90 Z472 90),(R (R Z5493 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u100 Z1846 100),Z7419,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3021 57),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),Z5722,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z2187 u122 122),Z3424,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z1097 u18 18),Z5804,(R Z1097 u18 18),(R Z1097 u18 18)⟩,(R (R (R Z2451 u103 103) u109 109) u127 127),Z3800,(R Z5151 u84 84)⟩⟩,⟨⟨⟨Z267,Z5293,Z267,Z267⟩,⟨Z1652,Z6832,Z1652,Z1652⟩,(R u62 Z2786 62),Z4542⟩,⟨⟨(R u76 Z520 76),Z5605,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1888,(R Z7590 u28 28),Z1888,Z1888⟩,(R Z3118 u122 122),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5742 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2248,Z3512,(R Z5038 u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z5825 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2507,Z3862,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5209,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1372,Z5854,Z1372,Z1372⟩,Z2619,Z4111⟩,⟨⟨(R u7 Z337 7),Z5436,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1712,Z7025,Z1712,Z1712⟩,(R (R Z2899 u40 40) u64 64),Z4614⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z7735 u28 28),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3304 126),Z4960⟩,⟨⟨(R u65 Z849 65),Z5768,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2310,Z3661,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5246 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2670,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z5472 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1763,(R Z7254 u28 28),Z1763,Z1763⟩,(R u57 Z2943 57),Z4682⟩,⟨⟨Z663,(R (R Z5652 u63 63) u127 127),Z663,Z663⟩,⟨(R u121 Z2119 121),(R Z7765 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372,Z5006⟩,⟨⟨Z977,(R (R (R Z5785 u63 63) u117 117) u127 127),Z977,Z977⟩,(R u126 Z2388 126),Z3759,(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5276 u63 63) u127 127),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6735,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u100 Z2706 100),Z4434⟩,⟨⟨(R u76 Z479 76),(R (R Z5498 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7444 u28 28),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u121 Z3047 121),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z705,(R (R Z5728 u109 109) u117 117),Z705,Z705⟩,Z2196,Z3443,Z5024⟩,⟨⟨(R Z1101 u18 18),Z5809,(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2461,Z3806,(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5299 u117 117),Z290,Z290⟩,⟨(R Z1656 u94 94),(R Z6845 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u62 Z2792 62),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u76 Z526 76),Z5610,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z7595 u28 28),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R Z3123 u122 122),Z4927⟩,⟨⟨(R u71 Z751 71),(R Z5748 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2269,Z3533,(R Z5043 u117 117)⟩,⟨⟨Z1195,(R (R Z5833 u109 109) u117 117),Z1195,Z1195⟩,(R u121 Z2535 121),Z3868,(R Z5176 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5181 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1228,(R Z5839 u117 117),Z1228,Z1228⟩,Z2560,Z3877⟩,⟨⟨Z296,Z5304,Z296,Z296⟩,⟨(R u1 Z1672 1),(R Z6961 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),Z4570⟩,⟨⟨(R u76 Z573 76),(R (R Z5616 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1948 u40 40),(R Z7690 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u62 Z3191 62),Z4932⟩,⟨⟨Z788,(R Z5753 u109 109),Z788,Z788⟩,(R u100 Z2276 100),Z3616,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5219,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1390 u89 89),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1390 u89 89),(R Z1390 u89 89)⟩,Z2637,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z362 71),(R Z5456 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u100 Z1740 100),Z7191,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u104 Z2914 104),(R Z4627 u109 109)⟩,⟨⟨(R u76 Z598 76),Z5638,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7742 u28 28),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3318,Z4982⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5774,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u62 Z2351 62),Z3710,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5262,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6087,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2679,Z4330⟩,⟨⟨(R Z436 u89 89),(R (R Z5480 u63 63) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1789 u36 36),(R Z7353 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2961 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z676,Z5714,Z676,Z676⟩,Z2157,Z3385,(R Z5013 u109 109)⟩,⟨⟨Z1023,(R Z5794 u109 109),Z1023,Z1023⟩,(R Z2396 u109 109),Z3776,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5283,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6780,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2744,Z4514⟩,⟨⟨Z484,(R (R Z5507 u63 63) u127 127),Z484,Z484⟩,⟨(R u100 Z1860 100),(R Z7452 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3071,(R Z4911 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5734 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2237,Z3458,(R Z5029 u109 109)⟩,⟨⟨(R u82 Z1114 82),Z5814,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u104 Z2488 104),Z3830,(R (R Z5161 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5185 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5844,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R Z2585 u18 18),(R Z4051 u84 84)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1695 65),(R Z6982 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2826,Z4582⟩,⟨⟨(R u76 Z580 76),(R Z5621 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u104 Z1963 104),(R Z7695 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3201 126),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z800,Z5759,Z800,Z800⟩,(R u76 Z2281 76),Z3633,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1424 90),(R Z5863 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2662,(R Z4167 u84 84)⟩,⟨⟨(R u71 Z368 71),(R (R Z5463 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u100 Z1749 100),Z7225,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u104 Z2924 104),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u93 Z628 93),Z5644,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z7751 u28 28),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,Z3335,(R Z4987 u117 117)⟩,⟨⟨Z926,(R (R Z5778 u63 63) u127 127),Z926,Z926⟩,(R u62 Z2360 62),Z3733,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5267 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1553,(R Z6495 u28 28),Z1553,Z1553⟩,Z2693,Z4344⟩,⟨⟨(R u76 Z467 76),Z5488,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1805,(R Z7360 u28 28),Z1805,Z1805⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z683,Z5718,Z683,Z683⟩,(R Z2183 u122 122),Z3415,(R Z5017 u117 117)⟩,⟨⟨Z1079,(R Z5798 u117 117),Z1079,Z1079⟩,Z2434,Z3783,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5289 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1641,Z6807,Z1641,Z1641⟩,(R u62 Z2780 62),Z4530⟩,⟨⟨(R Z514 u12 12),Z5601,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1871,Z7584,Z1871,Z1871⟩,(R (R Z3097 u28 28) u64 64),(R Z4916 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5739 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2242,Z3498,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2498 104),Z3859,(R (R Z5166 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5190 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5851 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u82 Z2605 82),Z4102⟩,⟨⟨Z334,Z5432,Z334,Z334⟩,⟨(R u65 Z1703 65),(R Z6998 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4598⟩,⟨⟨(R u76 Z585 76),(R Z5626 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u7 Z1993 7),Z7728,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3301 126),Z4957⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5764 u109 109) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u100 (R u76 Z2286 76) 100),Z3647,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5243 u117 117),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5868 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,Z2666,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z392 1),Z5467,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1754 100),(R Z7248 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2939 57),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z652,(R (R (R Z5649 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨(R u57 Z2095 57),(R Z7757 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,Z5002⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5782 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u62 Z2367 62),Z3739,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5272,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1582 93),Z6720,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u100 Z2700 100),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z473,Z5494,Z473,Z473⟩,⟨(R u100 Z1848 100),Z7421,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3022 57),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R Z702 u94 94),(R (R Z5724 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z2188 u122 122),Z3425,(R Z5021 u109 109)⟩,⟨⟨(R Z1098 u18 18),Z5805,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R (R Z2452 u103 103) u127 127),Z3801,(R Z5152 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5294 u117 117),Z268,Z268⟩,⟨(R Z1653 u94 94),(R Z6839 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u62 Z2787 62),Z4546⟩,⟨⟨(R u76 Z522 76),(R (R Z5607 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1893,(R Z7591 u28 28),Z1893,Z1893⟩,(R Z3119 u122 122),Z4922⟩,⟨⟨(R u71 Z746 71),Z5744,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2254,Z3528,Z5039⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2509 57),Z3863,(R Z5173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,Z5855,Z1375,Z1375⟩,Z2620,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u7 Z339 7),Z5437,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1729,Z7096,Z1729,Z1729⟩,(R Z2900 u64 64),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u76 Z594 76),Z5632,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z7737 u28 28),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u126 Z3305 126),Z4961⟩,⟨⟨(R u65 Z853 65),Z5769,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2316,Z3675,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5258,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u93 Z1487 93),(R (R Z5872 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2671,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z422 65),Z5474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1765,(R Z7255 u28 28),Z1765,Z1765⟩,(R u57 Z2945 57),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z664,(R Z5709 u109 109),Z664,Z664⟩,⟨(R u121 Z2123 121),(R Z7766 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373,(R Z5008 u117 117)⟩,⟨⟨Z980,(R (R Z5787 u63 63) u127 127),Z980,Z980⟩,(R u126 Z2390 126),Z3760,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z194,Z5278,Z194,Z194⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,(R u100 Z2709 100),Z4448⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5500,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u100 Z1854 100),(R Z7446 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z3048 121),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z5729 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2198,Z3445,(R Z5025 u117 117)⟩,⟨⟨(R Z1102 u18 18),(R (R Z5810 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R (R Z2475 u40 40) u64 64),Z3808,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z291,Z5300,Z291,Z291⟩,⟨(R Z1658 u94 94),(R Z6846 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z2809 126),Z4554⟩,⟨⟨(R u76 Z529 76),Z5611,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1924,(R Z7596 u28 28),Z1924,Z1924⟩,(R u62 (R u57 Z3129 57) 62),Z4928⟩,⟨⟨Z758,(R (R (R Z5749 u63 63) u117 117) u127 127),Z758,Z758⟩,(R u100 Z2270 100),Z3534,Z5044⟩,⟨⟨Z1197,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1197,Z1197⟩,(R u121 Z2541 121),Z3873,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5840,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2572,Z3878⟩,⟨⟨Z297,(R (R Z5306 u63 63) u127 127),Z297,Z297⟩,⟨(R u65 Z1689 65),Z6968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2818 126),(R Z4574 u117 117)⟩,⟨⟨(R u76 Z574 76),Z5618,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1949,(R Z7691 u28 28),Z1949,Z1949⟩,(R u62 Z3192 62),(R Z4933 u117 117)⟩,⟨⟨(R u76 Z790 76),Z5755,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u100 (R u76 Z2277 76) 100),Z3617,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5221 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1391 u89 89),Z5860,(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2658,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z363 71),Z5457,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u100 Z1741 100),(R Z7192 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u104 Z2916 104),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z599,(R Z5639 u117 117),Z599,Z599⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z7745 u28 28),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3322,Z4984⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5775 u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u62 Z2354 62),Z3712,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5264 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u62 Z1515 62),(R Z6409 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2681,Z4332⟩,⟨⟨Z440,(R Z5481 u109 109),Z440,Z440⟩,⟨(R u100 Z1793 100),(R Z7354 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z677,Z5715,Z677,Z677⟩,Z2159,Z3386,Z5014⟩,⟨⟨(R u93 Z1054 93),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2401,Z3778,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5284 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1630 u64 64),Z6782,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2772,(R Z4522 u109 109)⟩,⟨⟨(R u90 Z485 90),(R (R Z5508 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z7568 u28 28),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R Z3092 u64 64),(R Z4912 u84 84)⟩,⟨⟨(R u7 Z720 7),Z5735,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2238,Z3469,(R Z5030 u109 109)⟩,⟨⟨(R u82 Z1115 82),(R (R Z5815 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u104 Z2489 104),Z3835,(R Z5162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1250 57),Z5845,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2586 u18 18),Z4082⟩,⟨⟨(R u71 Z324 71),Z5310,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1698 65),Z6989,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u76 Z582 76),Z5622,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1975,(R Z7696 u28 28),Z1975,Z1975⟩,(R u126 Z3202 126),Z4953⟩,⟨⟨(R u76 Z801 76),(R (R Z5760 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u100 Z2282 100),Z3642,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5240,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2663,(R Z4170 u84 84)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5464,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u100 Z1750 100),(R Z7238 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2935 57),Z4652⟩,⟨⟨(R u93 Z631 93),(R (R Z5646 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z2083,(R Z7752 u28 28),Z2083,Z2083⟩,Z3337,Z4988⟩,⟨⟨Z940,(R Z5779 u117 117),Z940,Z940⟩,(R u62 Z2362 62),Z3735,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z141,Z5268,Z141,Z141⟩,⟨Z1558,Z6527,Z1558,Z1558⟩,(R u100 Z2695 100),Z4359⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5489,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1817 u103 103),Z7412,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3018,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z689,Z5719,Z689,Z689⟩,(R Z2185 u122 122),Z3417,Z5018⟩,⟨⟨Z1084,Z5799,Z1084,Z1084⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3784,(R Z5148 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5290 u109 109),Z247,Z247⟩,⟨Z1649,(R Z6808 u28 28),Z1649,Z1649⟩,(R u62 Z2781 62),Z4534⟩,⟨⟨(R Z515 u12 12),Z5602,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1879,(R Z7588 u28 28),Z1879,Z1879⟩,Z3102,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u71 Z740 71),Z5740,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2243,Z3505,Z5036⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2500 104),Z3860,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R (R Z5852 u63 63) u127 127),Z1341,Z1341⟩,(R Z2607 u122 122),(R Z4108 u117 117)⟩,⟨⟨(R u7 Z335 7),Z5433,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1704 65),(R Z6999 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z4602⟩,⟨⟨(R u76 Z587 76),(R (R Z5628 u109 109) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u7 Z1995 7),(R Z7733 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R Z4958 u109 109)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5766 u109 109),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u76 Z2287 76),Z3649,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1433 90),(R Z5869 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2667,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z398 1),Z5468,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1755,(R Z7250 u28 28),Z1755,Z1755⟩,(R u57 Z2940 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z653,Z5650,Z653,Z653⟩,⟨(R u121 Z2112 121),(R Z7763 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355,Z5003⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5783 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u62 Z2368 62),Z3741,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5273 u117 117),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1585,Z6728,Z1585,Z1585⟩,Z2703,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u90 Z476 90),(R Z5495 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7434 u28 28),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u57 Z3033 57),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z5725 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2189,Z3427,Z5022⟩,⟨⟨(R Z1099 u18 18),(R (R Z5806 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,(R (R (R Z2453 u103 103) u109 109) u127 127),Z3803,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨Z269,Z5295,Z269,Z269⟩,⟨(R Z1654 u94 94),(R Z6841 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u62 Z2789 62),Z4548⟩,⟨⟨(R u76 Z523 76),Z5608,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z7593 u28 28),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R Z3120 u122 122),Z4924⟩,⟨⟨(R u71 Z748 71),(R (R Z5746 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2264 u12 12) u36 36),Z3530,Z5040⟩,⟨⟨Z1182,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1182,Z1182⟩,(R u57 Z2512 57),Z3864,(R (R Z5174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1385,(R (R Z5856 u63 63) u127 127),Z1385,Z1385⟩,Z2623,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z340 7),Z5438,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1732,(R Z7097 u28 28),Z1732,Z1732⟩,(R (R Z2902 u40 40) u64 64),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u76 Z595 76),Z5633,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z7738 u28 28),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 Z3306 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5770 u117 117),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2318,Z3677,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5259,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5987,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2673,Z4242⟩,⟨⟨(R u65 Z424 65),Z5475,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1779,(R Z7256 u28 28),Z1779,Z1779⟩,(R u57 Z2948 57),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z666,Z5710,Z666,Z666⟩,⟨(R u121 Z2125 121),(R Z7767 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375,Z5009⟩,⟨⟨Z989,(R (R Z5788 u63 63) u127 127),Z989,Z989⟩,(R u126 Z2391 126),Z3762,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5279,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1614,Z6746,Z1614,Z1614⟩,Z2735,(R Z4456 u117 117)⟩,⟨⟨(R u76 Z481 76),(R (R Z5502 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7449 u28 28),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z3058 121),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5730 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2207,Z3451,Z5026⟩,⟨⟨(R u82 Z1103 82),(R Z5811 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2477 u64 64),Z3823,(R Z5158 u84 84)⟩⟩,⟨⟨⟨Z293,Z5301,Z293,Z293⟩,⟨Z1659,(R Z6847 u28 28),Z1659,Z1659⟩,(R u126 Z2812 126),Z4562⟩,⟨⟨Z532,Z5612,Z532,Z532⟩,⟨Z1931,(R Z7650 u28 28),Z1931,Z1931⟩,(R u62 (R u57 Z3130 57) 62),(R Z4929 u109 109)⟩,⟨⟨Z774,Z5750,Z774,Z774⟩,(R u76 Z2272 76),Z3611,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1199,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1199,Z1199⟩,(R u121 Z2542 121),Z3874,(R Z5178 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20488 ok20488)
