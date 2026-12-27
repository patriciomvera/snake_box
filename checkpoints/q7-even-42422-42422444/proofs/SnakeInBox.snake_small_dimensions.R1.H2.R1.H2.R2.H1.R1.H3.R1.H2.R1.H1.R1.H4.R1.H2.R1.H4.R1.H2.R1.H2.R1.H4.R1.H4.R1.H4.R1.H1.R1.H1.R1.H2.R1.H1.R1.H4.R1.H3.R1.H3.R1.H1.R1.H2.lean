import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s10066 : Store4 := (node (node (node (node (node (lf 286725) (lf 15638257893) (lf 286725) (lf 286725)) (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (node (lf 57727649128487) (lf 93468823470106) (lf 57727649128487) (lf 57727649128487)) (lf 1646665)) (node (node (lf 73735) (lf 206716307161176) (lf 73735) (lf 73735)) (node (lf 50031738740763) (lf 3408255) (lf 50031738740763) (lf 50031738740763)) (node (lf 97318390243469) (lf 108863060230186) (lf 97318390243469) (lf 97318390243469)) (lf 647243)) (node (node (lf 1400971) (lf 3211535) (lf 1400971) (lf 1400971)) (node (lf 2214846491) (lf 7114014774) (lf 2214846491) (lf 2214846491)) (node (lf 1450033) (lf 127556637229126) (lf 1450033) (lf 1450033)) (lf 184723188547600)) (node (node (lf 1695879) (lf 3178801) (lf 1695879) (lf 1695879)) (node (lf 2885984291) (lf 117654858448982) (lf 2885984291) (lf 2885984291)) (lf 35738221944865) (lf 6376087631))) (node (node (node (lf 1204357) (lf 7449960551) (lf 1204357) (lf 1204357)) (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 58827831877675) (lf 111061009776666) (lf 58827831877675) (lf 58827831877675)) (lf 4899512329)) (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 86871888846986) (lf 7113981963) (lf 86871888846986) (lf 86871888846986)) (node (lf 3288719403) (lf 1441840) (lf 3288719403) (lf 3288719403)) (lf 5302214727)) (node (node (lf 9887580933094851559428) (lf 3162391) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6375596055) (lf 8053932086) (lf 6375596055) (lf 6375596055)) (node (lf 11215841098488869093392) (lf 130856782774366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 65427317907479)) (node (node (lf 7600842271574581133446) (lf 3440955) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11476967587) (lf 82472767504396) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 1892455))) (node (node (node (lf 1597587) (lf 15973810352) (lf 1597587) (lf 1597587)) (node (lf 963857191810515078) (lf 3375481) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95669055742090) (lf 108862389141536) (lf 95669055742090) (lf 95669055742090)) (lf 12175256455500754599946)) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 18143888236565) (lf 85769020981276) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449468971) (lf 1622086) (lf 7449468971) (lf 7449468971)) (lf 7449731143)) (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 10671579287) (lf 7114276922) (lf 10671579287) (lf 10671579287)) (lf 3959840787) (lf 122060287959190)) (node (node (lf 139273) (lf 3440961) (lf 139273) (lf 139273)) (node (lf 56628540153895) (lf 1146892) (lf 56628540153895) (lf 56628540153895)) (lf 13624729795) (lf 131407277777063))) (node (node (node (lf 2483101701) (lf 991351) (lf 2483101701) (lf 2483101701)) (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 26941055131685) (lf 1359910) (lf 26941055131685) (lf 26941055131685)) (lf 13624713357)) (node (node (lf 352267) (lf 3227913) (lf 352267) (lf 352267)) (node (lf 86322065875085) (lf 7114063912) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040468655) (lf 1900648) (lf 16040468655) (lf 16040468655)) (lf 16040714443)) (node (node (lf 1302667) (lf 3309863) (lf 1302667) (lf 1302667)) (node (lf 1318945) (lf 117654858416192) (lf 1318945) (lf 1318945)) (lf 1414163272303001626) (lf 52232909840411)) (node (node (lf 11879587985) (lf 3211591) (lf 11879587985) (lf 11879587985)) (node (lf 126455515504774) (lf 108861583835156) (lf 126455515504774) (lf 126455515504774)) (lf 98531217821735768226848774) (lf 127558852591782)))) (node (node (node (node (lf 548869) (lf 15638257865) (lf 548869) (lf 548869)) (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 57727112241161) (lf 1261594) (lf 57727112241161) (lf 57727112241161)) (lf 40136939708425)) (node (node (lf 188423) (lf 25636552814) (lf 188423) (lf 188423)) (node (lf 85231410240267290920763402) (lf 3539327) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96768634470540) (lf 111062083518506) (lf 96768634470540) (lf 96768634470540)) (lf 647239)) (node (node (lf 1663115) (lf 3244303) (lf 1663115) (lf 1663115)) (node (lf 2214846487) (lf 7114063926) (lf 2214846487) (lf 2214846487)) (node (lf 35737416622125) (lf 130855172161606) (lf 35737416622125) (lf 35737416622125)) (lf 184723188547600)) (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (node (lf 2886000675) (lf 117655798104150) (lf 2886000675) (lf 2886000675)) (lf 175926223011888) (lf 122609909481630))) (node (node (node (lf 1204359) (lf 16040911055) (lf 1204359) (lf 1204359)) (node (lf 10256632915856606773254) (lf 3539291) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 90067113590792198824411146) (lf 130852219371546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5973286921)) (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 85772310036618) (lf 9328869434) (lf 85772310036618) (lf 85772310036618)) (node (lf 3288719399) (lf 108863462883376) (lf 3288719399) (lf 3288719399)) (lf 6375989323)) (node (node (lf 9887652990688889487364) (lf 3227927) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10805829787) (lf 7114063930) (lf 10805829787) (lf 10805829787)) (lf 11879686289) (lf 122610110881991)) (node (node (lf 1140957193) (lf 3522875) (lf 1140957193) (lf 1140957193)) (node (lf 11476983971) (lf 90169349013516) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 57731273252903))) (node (node (node (lf 1597603) (lf 1949872) (lf 1597603) (lf 1597603)) (node (lf 1319049) (lf 3424633) (lf 1319049) (lf 1319049)) (node (lf 94569476931722) (lf 1343524) (lf 94569476931722) (lf 94569476931722)) (lf 12175328519692063694858)) (node (node (lf 9740205152083120300038) (lf 3383707) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 18143888236557) (lf 94565113888808) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449468967) (lf 1654858) (lf 7449468967) (lf 7449468967)) (lf 7449862223)) (node (node (lf 81605370723245044590002182) (lf 3211553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14966579355) (lf 125351439925306) (lf 14966579355) (lf 14966579355)) (lf 1351829) (lf 122060220711062)) (node (node (lf 3288604689) (lf 3522881) (lf 3288604689) (lf 3288604689)) (node (lf 88859811084653856798556166) (lf 108861046964236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 131407143297191))) (node (node (node (lf 4630585349) (lf 8121147447) (lf 4630585349) (lf 4630585349)) (node (lf 32437539397651) (lf 3416479) (lf 32437539397651) (lf 32437539397651)) (node (lf 26941055131661) (lf 108862791794726) (lf 26941055131661) (lf 26941055131661)) (lf 1654924)) (node (node (lf 614411) (lf 3178765) (lf 614411) (lf 614411)) (node (lf 87971467575436) (lf 7114276904) (lf 87971467575436) (lf 87971467575436)) (node (lf 11745452199) (lf 1949806) (lf 11745452199) (lf 11745452199)) (lf 14966972615)) (node (node (lf 1433739) (lf 3162411) (lf 1433739) (lf 1433739)) (node (lf 1297054836638056464) (lf 7114276928) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1414163272302936090) (lf 12765570287405265141786)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 1035923583015338118) (lf 90170020102166) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217821735768159698950) (lf 130857387475110)))) (node (node (node (node (lf 548883) (lf 61030076604459) (lf 548883) (lf 548883)) (node (lf 1220755) (lf 3211601) (lf 1220755) (lf 1220755)) (node (lf 57727112224777) (lf 107762474844186) (lf 57727112224777) (lf 57727112224777)) (lf 4899528713)) (node (node (lf 319495) (lf 25636552798) (lf 319495) (lf 319495)) (node (lf 85232590831888008332066826) (lf 7113867271) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96768634421388) (lf 122057199960106) (lf 96768634421388) (lf 96768634421388)) (lf 778319)) (node (node (lf 1155085) (lf 3293455) (lf 1155085) (lf 1155085)) (node (lf 2080595991) (lf 117654858416182) (lf 2080595991) (lf 2080595991)) (node (lf 35737416622121) (lf 122059347443786) (lf 35737416622121) (lf 35737416622121)) (lf 1761367)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 3422904355) (lf 8053932122) (lf 3422904355) (lf 3422904355)) (lf 175926223011872) (lf 1818784))) (node (node (node (lf 1597575) (lf 131407076245678) (lf 1597575) (lf 1597575)) (node (lf 10256777031044682629126) (lf 3285391) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 90068884478223274941366282) (lf 96767761055776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7047028745)) (node (node (lf 9740061023700435124228) (lf 3195139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 86871821664394) (lf 9329000506) (lf 86871821664394) (lf 86871821664394)) (node (lf 7449485359) (lf 127555160834096) (lf 7449485359) (lf 7449485359)) (lf 7449731147)) (node (node (lf 6346382602072256233604) (lf 3277079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10805829783) (lf 109958276907066) (lf 10805829783) (lf 10805829783)) (lf 97318457409680) (lf 119311441649815)) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (node (lf 15369347237) (lf 91268860657676) (lf 15369347237) (lf 15369347237)) (lf 13356277955) (lf 61029808136231))) (node (node (node (lf 872488965) (lf 1900720) (lf 872488965) (lf 872488965)) (node (lf 1777801) (lf 3449251) (lf 1777801) (lf 1777801)) (node (lf 95668988559498) (lf 108862657576996) (lf 95668988559498) (lf 95668988559498)) (lf 99740291233317385788735498)) (node (node (lf 106507) (lf 3178761) (lf 106507) (lf 106507)) (node (lf 18143888187405) (lf 7113981992) (lf 18143888187405) (lf 18143888187405)) (node (lf 11879702699) (lf 1769560) (lf 11879702699) (lf 11879702699)) (lf 13893198023)) (node (node (lf 1302673) (lf 3244321) (lf 1302673) (lf 1302673)) (node (lf 14966579351) (lf 126450951569466) (lf 14966579351) (lf 14966579351)) (lf 1343636) (lf 1777753)) (node (node (lf 10805715085) (lf 3547567) (lf 10805715085) (lf 10805715085)) (node (lf 95668720124038) (lf 82473304375316) (lf 95668720124038) (lf 95668720124038)) (lf 98530627489893313900199942) (lf 130857454854342))) (node (node (node (lf 10000375941) (lf 974903) (lf 10000375941) (lf 10000375941)) (node (lf 50029725442067) (lf 3359103) (lf 50029725442067) (lf 50029725442067)) (node (lf 97318390292645) (lf 111061815083046) (lf 97318390292645) (lf 97318390292645)) (lf 1605772)) (node (node (lf 1155211) (lf 3195149) (lf 1155211) (lf 1155211)) (node (lf 87971467526284) (lf 94565114003500) (lf 87971467526284) (lf 87971467526284)) (node (lf 16040452267) (lf 111063962566726) (lf 16040452267) (lf 16040452267)) (lf 16040714439)) (node (node (lf 1695883) (lf 3195179) (lf 1695883) (lf 1695883)) (node (lf 1319069) (lf 125351439925312) (lf 1319069) (lf 1319069)) (lf 4362575931) (lf 1826911)) (node (node (lf 1543675923) (lf 3260743) (lf 1543675923) (lf 1543675923)) (node (lf 22542605918217) (lf 93468555034646) (lf 22542605918217) (lf 22542605918217)) (lf 7896134315035445444742) (lf 1908841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1957999) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286293) (lf 3244369) (lf 1286293) (lf 1286293)) (node (lf 1400875) (lf 108861986488346) (lf 1400875) (lf 1400875)) (lf 57729259986953)) (node (node (lf 581639) (lf 25636487262) (lf 581639) (lf 581639)) (node (lf 85232590957989897477251082) (lf 7113867275) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1433647) (lf 130853293113386) (lf 1433647) (lf 1433647)) (lf 909391)) (node (node (lf 80999653353768227677749252) (lf 3326223) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6375596059) (lf 7114276918) (lf 6375596059) (lf 6375596059)) (node (lf 35737416605737) (lf 130855440597066) (lf 35737416605737) (lf 35737416605737)) (lf 52232641372183)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 11208532131) (lf 1114120) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 1769632))) (node (node (node (lf 1335443) (lf 16040927409) (lf 1335443) (lf 1335443)) (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 90068884532267569981440010) (lf 1310752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 119310502125765)) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1286173) (lf 9329000512) (lf 1286173) (lf 1286173)) (node (lf 3154468903) (lf 1605700) (lf 3154468903) (lf 3154468903)) (lf 6375989319)) (node (node (lf 385035) (lf 3195163) (lf 385035) (lf 385035)) (node (lf 14966595743) (lf 117654858416186) (lf 14966595743) (lf 14966595743)) (lf 3959873587) (lf 122609976533143)) (node (node (lf 3288473609) (lf 3375425) (lf 3288473609) (lf 3288473609)) (node (lf 1026915284114751620) (lf 96766418878476) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624713411) (lf 131407277777095))) (node (node (node (lf 1409359877) (lf 974931) (lf 1409359877) (lf 1409359877)) (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 1417261) (lf 93469628776486) (lf 1417261) (lf 1417261)) (lf 113263322349706)) (node (node (lf 221195) (lf 3211529) (lf 221195) (lf 221195)) (node (lf 88521223397517) (lf 7114014760) (lf 88521223397517) (lf 88521223397517)) (node (lf 11879702695) (lf 1818718) (lf 11879702695) (lf 11879702695)) (lf 14966972619)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 999887088878043286) (lf 8053932090) (lf 999887088878043286) (lf 999887088878043286)) (lf 1396180759362289702) (lf 1777879)) (node (node (lf 11879456909) (lf 3162439) (lf 11879456909) (lf 11879456909)) (node (lf 1035923583015338118) (lf 1212436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217785703672605851654) (lf 130857454854310))) (node (node (node (lf 11074117765) (lf 206716307161192) (lf 11074117765) (lf 11074117765)) (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 97318390292621) (lf 1392682) (lf 97318390292621) (lf 97318390292621)) (lf 1695823)) (node (node (lf 1269899) (lf 3162383) (lf 1269899) (lf 1269899)) (node (lf 1302559) (lf 94565114052652) (lf 1302559) (lf 1302559)) (node (lf 16040452263) (lf 122059079008326) (lf 16040452263) (lf 16040452263)) (lf 16040845519)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 1335331) (lf 8053932096) (lf 1335331) (lf 1335331)) (lf 4094124077) (lf 6376087639)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 26940786663433) (lf 1228822) (lf 26940786663433) (lf 26940786663433)) (lf 8486430125394151096454) (lf 66527500738601)))))
set_option maxRecDepth 524288 in
private def p10066 : Prog := (q (q (ReplayFast.packedGroup 6 0xc6419b80d101fe03f408180bf00aa018c01080d306520c4c19c814d0152022c107804f022e0c7c178833b025e01ac0d9825881a3018c19b831900ca016406880d3006e02fc032806300be008403881a500a608fc1208243052e0a64147823504fe095c07981e9041a0cec0f6833102e20ccc0ec819102ce000c0bf818100610346095812f06520c7c08a80b50026065c0cd40a3822e042a04bc07f006e0344051401b80da00b405f802106320c0c01b80970176034c06e80150032006c1788313065e021c0cc8329066603fc09581a101cf0d8c01940dd805a0c0c03f803701b201b405f806500be0164010802f046a0a5c1148249000e02340b381c5032e0ccc0f3816902d60cbc198818f02f9034e031805901be038c1bc40bb81b2022401680d7030a062c05d833103960cd204bc02d060601fc03680bf004202bc06d8255051e08e41258097011a071405dc18100ca017c0c2818906620cbc0b6817c812f036401680bb00da008401780330032025a068c24f0532094c06d40cb83d2083204bc0ff0652018c0458312811f04a4194402d81a600b419b404780ca018c0d481ad067e0d2401ac1f3041900b60238319034a021404780cb0042025c13b827b04fa0a5c147828d046a090c12680d100320c3c18f803500da04c4016833b020a01f419c40d181ba0c4a04bc09701a10396032806300be01641998171032e0cc40098167038e0d8407d40d180ca018c02f805901ea004c1bd4097810a025c00480d1040a0c7a06ec06300be039a068c08f00ca018c19d820d004207a40bd81f3066102e60f9807d062a04141a0408383d203da03ec06500c607c4106404781060bfc03e804701fe0ca203ec07d008d02ae0d981ae80fb025c00480fd02060c4c19c804f81520c7c032806300b2022c107833b040a0ccc1ba8196808f032c03180590042005c187806d005a08d411b8297053208fc124823d006a013c095812f06520c7c06880b5022a045c178800f008e02bc055403581960c3c03680d3066e02fc010803505ee01f404681c7066205c4199803b0356014a01ac0cb061e01b40698337017e008405c82f1006a069402940a981d202a205ac03d023e0442042c041010902a6020811d0225022e03b81210299021e01e807702420d9a042c0eb02760452039c13701e9008e0298357005d002601182c1055a01cc0438303010a0bdc0aa8009056202a40318055019605341878121016a0bc2004c2ad011602b4007800901ba02f403b8121029a03bc09b8139063203c416a820103ed022e03180550196022c0a64085855a0212043c08702a6008c0398303065202e41658125028e0af2043c02305a201cc0aa81070652022416582d7028e0af407682d303fe0394148829f053a0d3c0ee81df059e075c1a540238046021c16140e58432087a043c023010e041c044821d00e60b7c07281dd069e0a74150829f05360a44133821f06ee07fc0af82dd01da0afa072c2db066e077c1aa82d88117048405e4087804605541578303010b021404380aa804701cc0ae81070112008c0a7815904ca09a4135829f052a09d4137829104c60a8c04581b505ca07740ef835505c5022e10d821f02ae04040b14023858e0aa40398107011205741648219024605640ad80e502a2008c1388273052a09d414982a304420d3c0ea81dd03be074416240238046058c0b28147028a030c086808b06d6097a091c21904ca09ac14f827504de0a441518163043e088c0a081fd040e0842039c2b700e6036415c815d056a0ddc132829f06a1041e181808f81060bfa039c07302820ae415b815d03920adc0ae823280e70c3c181808305fe030c15d82a706520ae40398161020e045c0a180d1063e046c17880b905ee01f40ed826b04ea0a8c04782070425041e194816100e60c0c04182ff01860aec15382b3020e0c7c091812901720bdc03e81db04d604b413a82a3011d076e15b81c986ee0ad2047c223044e08740e481e1011d041e15b810702b609ac13a82a3025a088c10e82b4825b09ac13a82a305160aec09681b3035a089410b81da825b04b415382a502910dee0cb833286f3045418f423382c608cc1324353866606b419d40d1807e044c088800f00c60d4a041c0d1010502e601f80b8802f00fc00a801705e20bdc05cc081017202aa1bbc14f02b10c2618082050611007602a805900390966086805304b20972191c32302e20c8218ec28f0471009601280ff0639023e011805306d2023a1bac16f03390c7600b802c84c30c740f6833c829309840a4425b847e096c02980a1021d0d9e00f804c845f06ec1b8422b80a608fc121822b045e08d413d8367006105ee0b581c702f50dce0078114861b02dc1864371839e078a1b7c20502d607640ca4083807e020a1b6c171067d0dae147824a86d3092c147824286cf000c0bb4365806e00e4180436380a60d5e1ab823486c307a40bd40b7816e09121afc29704ed009e0d1802706bb031c1adc053047e0d6611582830381096614c8240848b00fc054423184b2014c11882448107020c056426180a609841abc297047d007600e804c835f06bc0d58343868605c41a3435583ae0742073c0e701e90d4e01f80ac86a309bc0b2434f84320892119c23304dd06d610e822482e3010c0da8171032d0d360e08277052e0a0a1a5c1d1059d) (ReplayFast.packedGroup 6 0x3bc095831a8137006c0228051012e0cc404d817103420cca04dc0970036000402281e3006e008418c8331065203fc11781cb05fe0cd4062818b01cd01460008059027200ac0b88051007a066a030c13f00c1025e00d8001008a020e0f181c5030a068c010834d02ea059c0b5806b066501f6060830e80c3068c10681e900c101ae021819680c30d340bc4045803606ec198801b036e0ccc03e806b003606fc19d8045026206140dd819f00ce018401b8021040a020c07b80df06b2096a041c185059a080c0fa407d833e00dc00d81bf067601140988021014201d6029823f052e0a0c069406b803601140db806b0666006c0df81bb03f60cec10282d503da0c62035c01b037e0cec0228131036e067c01b80210142014c121828f04f60c640f68065809e0cca022c01b037e084c00d81b7008a0bc4013831e808b01140cd4015802a012411e8299050a034a02fc13f00bd0036021819702de003409b806900ee067201ac13f0069018e01081e9015203fc08180ee80bf08340f8821480b304e4106820f03f101460dd81e300d2072c03c81e6805b04f410681ef0429009e09a80b480370cdc0388027015600dc063801b067604c40108053047e0a5c141805f02e2037200dc0fb004e0cec02f80430156031c01b801b00a2019c0938135032e020c18c832902de07b403780ff005a0cba028c01b004e0cec02f807101da010c08a80e90222045c0b880ab018e00dc0108053047e0a5c11d806300a202d4109401b804e0c9c18b813300360162031c0150095014617682f305d606140f680fd0215013e0d0802102d606140bb4027804e0cda023c06f00d60bba013c027024e006c0414007800e014a016c1830215009e000802700be010c0cb800d02de01a40ce807503c9009e0ec81b90665004e020813d022a004c0dc8196803700dc0388185004d001e121831d00610006038801b005a0194031800700020c1c0b8803502410006003802d003602141b280bf00ca018c0108001009e033c00e804700a6090414c827f066200d402a404f819a001c0278101019a018c032801b000e014400e80d5000200b40428365017e0084029823f04820a5c14c823504fe0cec198817105fe0c3c19980bb023e000c0174051803601440318065000e0072028c0510036001c0238001005a02141b280bf0042014c120829904fe0d9402ac31f06760cc40b880d10665014600d8007008e00b40428365017e01940318021012e0a24136801d048e014a000c0070002033c0414001800e006c0328063003a00040288171006a0d4a028c0070661007607d8131066200d419d4001805a006c0428365017e00840298001047e0a5c12880bf01b60c3a000c09f0002014400e8007009f069c0d08342803b02bc00380f3005a006c042836500ca018c010820d00fa00d41a0831106420634059801d05e6097c043828f01720272000c01b010a0334044809b019a027c00380f3005a006c0428365017e0084029823f04820a5c14c823504ba040400e817100aa027c05780d501e600b400d808506ca02c405980a30676013c016801b010a0d94010810f000202ec01740a385ea0ba404380e0803b02bc18880b101660be41798087003a028c18a40cd800e006c0328063006a0cc204ec2390065026e0038082808f0194031809b01560cfc0238104813700d40d2833e812f001c00d806500c601f401a80f10681020e198833702e2017e0ec833280b30c8c0ec8324800f00b400d808506ca02fc010810d023a001c1858301024604c40294007821a006c042809b0106001c168831f06760164027c2050665001e04d8083009e02fc003805f00aa025c17f405f8136017a003c09b013a001a04dc04f021a05cc00d808501b2033c089831f0676016417f81d3038e0ccc10281d905c1020e04d811d021a00b400d808506ca02fc010808300a6022618f81310675020e05f823f052e094402f80db00a9017e027802d01ad013e08e810d005a006c0428365017e0084044804f063e0cec098805304820a6413f805906de0cca02cc02d003602141b2811d017e0084086833b063e04c4029806500c6017c02c8197010605bc197409b821a05cc016801b010a0d94010809f0136001c06c80cd019e044c17f81d3063e0cec0e3813105c208140724007815e047408680f3005a006c0428365017e008418f833b061e04c405880b300a60bdc1788241010e007414c8313022e08b412e800682470474086801b005a0194031805f00b204840cb808302de0c12070c2fd05d20bec00e80a381c2028a090c01b010a00b400483090615047e10281948107090c147827b02ce004c0108183010605da08ec10d03620cea086c1a3003601f408683388227015419b410d830e0194031820d03d20084032805903860a1c147827b02ee059c0b5837a82170084115410582e20d12072c0bf034a014c121828f04f60392003c01b010a0c7c016836500ca0164010801901c2001c0868167040a0dea079c0f30425013e02783368203006c07dc085063d03ce00d807d042903c60c681c281df0cb40f7832a8117083c19c401b8036033404581e481db0cec099831881d70db41a240dd8662034e0c281c081a308140c940a9846203ca00dc01b05fd022e00d804f81aa0bfa00dc01b005a0154027830280ab033c187404f806e)) (q (ReplayFast.packedGroup 5 0x1c01b802100a60c7c009813d01960012006c0030651001e0018213037e00c40c28003006e008400680fb0006084c0df803100ce01740c28003006e008400a831f022a03a418c8329062604ac07f8019000d00560c28003006e0084006c08f06b5000e0008003002a067c0d181a703420d0c01a800d0679005600181370052006c01b8001004e0074062807d00f200c417f806903c6073c01e82ab06620bc404c8014803b00dc0108027000604dc015801d00a6090414c827f010a006c02a8027013a000a015c0270006021400d80370002008401580430112014c120829904fe0c7c19d8041001a0cca021c003066e0614000802103c60714030402b804e000c09b8029000200ac187807900d200f4021819a80570774015404182d6047a013c041004e00c40dd8330804f01040018085004e022400d80370042014c120829904fe0152020c003003600dc0008021030a0114062803105fe06dc199816b03220a04147827b008101160018085004e022400d80370042014c0228241053209fc19b81b7066605ac0c84045830a009c001801b006e0004010805304860a3c13d833b008207740b981d305fe071c170820902f1010609b802900e603e400781e9012207140bc4031818e0cda015c0d903c9009e00181370052082c07c400584860a3c13d80648007000c002819f0346069c0d080510685001618c8003006e0004010802703c601440e280ed00fe06141a68004804f006c01b81bb037e06dc198833b066607b40b58045009d0016010818500d5000e00d803700420164001804b066e0c6419880c7005605c4199802701da014c11f824104860a5c14c828f046a093c13f824b0322059c00280310302062c0be8335038a073404682fe804f000409c820f004e0ce418f818d025e0102025c1a5034203aa020c02106b5009e0208111029601a2001c059003600dc010805d00ce067c19b8331018e05c40de833301da0cec029823f04820a5c14c823b04fe0644001802701a20c7a013c0270222012c178403182e2006c01b80210006001401880a501fa02bc18980870335012e08b804a80b300dc010817303460614045805901da0d7419b406b82e605d40bc816702d601ac1308346811706140d1803700420cdc18c80c7011603b41ad408b8346006c01b81b9066605ac022804f03d6022a022c279053209fc0c8401b80e2025c022809b013a084c04d8137008a025c04d809d0676069c00e801a813b00d4198409b81360cec0d380ed0037025c00d8001008a078c0e28037004201fe198822f05fe01fc062805306d2023204dc097008a006c028809b024e083410a81fd03de) (q (ReplayFast.packedGroup 4 0x1d2004c003060600fc00080ad0016003c00480130632021418f8205067604fc07a40138076000c0838303007e0004056808105ee09140578007001a005c1948025046e0a6411e801301860c3c05b804905e1004e00383290006041c181803f000202b404082f7001a009411a8297049208fc095803b00f60084029808d033e06ac0e281e3066d0036000806d00de0c340234007800600240008021000e0c0c083833b007e02b400b8011001a00e40988205066605c40cb8331033e06dc0388337030a0324011400d800a04d418f40078006000409c8071060600fc12280ad001602040068003020e0c0c00b8021033e06e40df81bd06660cdc198816b000d0036034807700f202f2003c185038e00bc0ba835f04690016001800106060c7c01f83730159000e0388003034200140b88332800b068c19840038006084c0028003001a001c02f400d800a0004003800d018a00c4198837105fd0036002800d000e000c00d803700420cc418c8171005a03fc0958333063e014c071824100c60a64106824f04fe016c02b8149022e046c08c82f10626007c02680af032604240534007837a0cc2002c0030426000c003805f000200140418030800b06140018037004200140478053047e0a5c11a800d063203fc0194005801a00140958318800b) (ReplayFast.packedGroup 1 0x417380950126079a000c003000200840038303020e00fc056800d001e0044004833302e2065c1988067033e06e40db8005022a022419b80390192))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10066 : (runProg 5 (evenMask 217) (s10066,get4 s10066 0) p10066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  intro h28 h31 h48 h63 h64 h76 h84 h90 h94 h95 h102 h104 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u122 122) 126) u128 128)
  have u58 := (R u125 (R (R Z5918 u31 31) u95 95) 125)
  have u92 := (R u125 (R (R (R Z6536 u28 28) u31 31) u95 95) 125)
  have u40 := (R u125 (R (R (R Z6584 u31 31) u95 95) u104 104) 125)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u123 := (R u125 (R u121 Z2954 121) 125)
  have u113 := (R u125 (R u121 Z2958 121) 125)
  have u105 := (R u125 (R u121 Z2959 121) 125)
  have u89 := (R u125 (R u121 Z2960 121) 125)
  have u117 := (R u126 (R u125 (R u121 Z3155 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3156 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3157 121) 125) 126)
  have good : Claims4 f s10066 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2693 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z418 65),Z3665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z977,(R u125 Z6248 125),Z977,Z977⟩,Z1818⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z615,Z3882,Z615,Z615⟩,⟨Z1114,(R u125 Z6468 125),Z1114,Z1114⟩,(R u40 (R u7 Z1981 7) 40)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3384,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z707 7),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1182,(R u125 Z6648 125),Z1182,Z1182⟩,(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨⟨(R u71 Z329 71),Z3545,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z817 1),(R (R Z5792 u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1620,(R u63 Z2415 63)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u63 Z2836 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z493,Z3696,Z493,Z493⟩,⟨Z1032,(R u125 Z6272 125),Z1032,Z1032⟩,(R u40 Z1831 40)⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z649 u93 93) u109 109),(R (R Z4355 u91 91) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u7 Z1132 7),(R u125 (R (R Z6500 u31 31) u95 95) 125),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u7 Z1990 7)⟩,⟨⟨(R Z269 u38 38),Z3422,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z723 7),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1205 u56 56),(R u125 Z6708 125),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2208⟩,⟨⟨(R u71 Z333 71),Z3593,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z843 65),(R u125 Z6036 125),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u1 Z1666 1),Z2613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z545 u91 91),Z3858,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u125 Z6324 125),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R Z1893 u38 38)⟩,⟨⟨Z164,Z3326,Z164,Z164⟩,⟨Z653,(R (R Z4975 u93 93) u117 117),Z653,Z653⟩,⟨(R u7 Z1145 7),(R u125 (R (R Z6576 u31 31) u95 95) 125),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1996 7)⟩,⟨⟨(R u7 Z316 7),Z3469,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z742 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z1254 57),(R (R Z2238 u105 105) u123 123)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3616,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z926,(R u125 (R (R Z6068 u31 31) u95 95) 125),Z926,Z926⟩,(R u65 Z1698 65),Z2646⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 (R u57 Z3019 57) 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z602,Z3868,Z602,Z602⟩,⟨Z1077,(R u125 (R (R Z6416 u31 31) u95 95) 125),Z1077,Z1077⟩,(R u102 Z1957 102)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3353,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z683,(R (R (R Z5123 u84 84) u96 96) u117 117),Z683,Z683⟩,⟨(R u71 Z1165 71),(R u125 (R (R Z6596 u31 31) u95 95) 125),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2019 71)⟩,⟨⟨(R u71 Z324 71),Z3505,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z758,(R (R Z5621 u96 96) u117 117),Z758,Z758⟩,(R (R Z1470 u31 31) u61 61),Z2310⟩,⟨⟨(R u71 Z368 71),Z3644,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R u125 Z6144 125),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z1790,(R (R Z2663 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2698 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z424 65),Z3689,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z980,(R u125 (R (R Z6260 u31 31) u95 95) 125),Z980,Z980⟩,Z1822⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z620,Z3886,Z620,Z620⟩,⟨(R (R Z1126 u94 94) u118 118),(R u125 Z6472 125),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u40 (R u7 Z1984 7) 40)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3385,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z710 7),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1184,(R u125 Z6652 125),Z1184,Z1184⟩,(R (R (R u40 Z2055 40) u48 48) u56 56)⟩,⟨⟨(R u71 Z330 71),Z3575,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z823 1),(R (R Z5812 u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z2857 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z514 u12 12),Z3741,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1044,(R u125 Z6292 125),Z1044,Z1044⟩,(R u40 Z1836 40)⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z650 u93 93) u109 109),(R (R Z4392 u93 93) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u7 Z1135 7),(R u125 Z6508 125),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u7 Z1992 7)⟩,⟨⟨(R Z270 u38 38),Z3425,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z733 71),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u120 Z1224 120),Z2220⟩,⟨⟨(R u7 Z335 7),Z3596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z849 65),(R u125 Z6048 125),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u1 Z1672 1),Z2623⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u76 Z589 76) 92),Z3860,(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u125 (R (R Z6368 u31 31) u95 95) 125),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R Z1895 u38 38)⟩,⟨⟨(R Z166 u12 12),Z3341,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z654,(R (R Z5069 u84 84) u117 117),Z654,Z654⟩,⟨(R u7 Z1148 7),(R u125 (R (R Z6580 u31 31) u95 95) 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1997 7)⟩,⟨⟨(R u7 Z317 7),Z3470,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z746 71),(R (R Z5573 u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 (R u90 Z1328 90) 92),(R (R Z2241 u105 105) u123 123)⟩,⟨⟨(R u7 Z342 7),Z3619,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z940,(R u125 Z6076 125),Z940,Z940⟩,Z1765,Z2658⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z3022 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z605,Z3875,Z605,Z605⟩,⟨Z1079,(R u125 Z6424 125),Z1079,Z1079⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3372,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u71 Z1167 71),(R u125 (R (R Z6600 u31 31) u95 95) 125),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2021 71)⟩,⟨⟨(R u71 Z325 71),Z3517,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R (R Z5628 u96 96) u109 109) u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R (R Z1471 u31 31) u61 61),(R Z2321 u61 61)⟩,⟨⟨Z387,Z3645,Z387,Z387⟩,⟨(R Z969 u91 91),(R u125 Z6180 125),(R Z969 u91 91),(R Z969 u91 91)⟩,Z1791,(R (R Z2665 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u76 Z469 76) 90),Z3690,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z986,(R u125 Z6264 125),Z986,Z986⟩,(R u40 Z1825 40)⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z621,(R (R Z4173 u84 84) u117 117),Z621,Z621⟩,⟨(R (R Z1128 u94 94) u118 118),(R u125 Z6484 125),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u40 (R u7 Z1986 7) 40)⟩,⟨⟨Z247,Z3388,Z247,Z247⟩,⟨(R u7 Z716 7),(R (R Z5477 u91 91) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1187,(R u125 Z6664 125),Z1187,Z1187⟩,Z2189⟩,⟨⟨(R u71 Z331 71),Z3589,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z828 1),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2877 u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z515 u12 12),Z3823,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1046,(R u125 Z6308 125),Z1046,Z1046⟩,(R u40 Z1837 40)⟩,⟨⟨(R Z162 u12 12),Z3319,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z651 u93 93) u109 109),(R (R Z4408 u93 93) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u7 Z1139 7),(R u125 Z6528 125),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1993 7)⟩,⟨⟨Z294,Z3427,Z294,Z294⟩,⟨(R u71 Z736 71),(R (R Z5528 u93 93) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1229 u84 84) u96 96),Z2224⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z908 90),(R u125 Z6052 125),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u65 Z1689 65),Z2632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u76 Z592 76) 92),Z3861,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u125 Z6376 125),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z1897⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3351,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z663,(R (R (R Z5098 u84 84) u91 91) u117 117),Z663,Z663⟩,⟨(R u71 Z1158 71),(R u125 (R (R Z6588 u31 31) u95 95) 125),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u71 Z2016 71)⟩,⟨⟨(R u71 Z320 71),Z3471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z749 71),(R (R Z5577 u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2242⟩,⟨⟨(R u71 Z362 71),Z3620,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R u125 Z6104 125),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z1787,(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 (R u57 Z3031 57) 63),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z606,Z3880,Z606,Z606⟩,⟨Z1103,(R u125 Z6428 125),Z1103,Z1103⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3373,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z5231 u93 93) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u71 Z1171 71),(R u125 Z6632 125),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2022 71)⟩,⟨⟨(R u71 Z326 71),Z3519,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u112 (R u76 Z797 76) 112),(R (R Z5639 u96 96) u117 117),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,(R u62 Z1504 62),Z2401⟩,⟨⟨(R u1 Z389 1),Z3647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z973,(R u125 Z6188 125),Z973,Z973⟩,Z1813,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u76 Z478 76) 90),Z3691,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1023,(R u125 Z6268 125),Z1023,Z1023⟩,Z1828⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z623,(R (R Z4175 u84 84) u117 117),Z623,Z623⟩,⟨Z1129,(R u125 Z6492 125),Z1129,Z1129⟩,(R u40 (R u7 Z1987 7) 40)⟩,⟨⟨Z268,Z3390,Z268,Z268⟩,⟨(R u7 Z720 7),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1193,(R u125 Z6672 125),Z1193,Z1193⟩,Z2207⟩,⟨⟨(R u71 Z332 71),Z3591,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z840 65),(R u125 (R (R Z5996 u31 31) u95 95) 125),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1659,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2911 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z519,Z3854,Z519,Z519⟩,⟨Z1049,(R u125 (R (R Z6316 u31 31) u95 95) 125),Z1049,Z1049⟩,Z1846⟩,⟨⟨(R Z163 u12 12),Z3322,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z652,(R (R Z4456 u96 96) u117 117),Z652,Z652⟩,⟨(R u7 Z1141 7),(R u125 (R (R Z6572 u31 31) u95 95) 125),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1995 7)⟩,⟨⟨(R u7 Z309 7),Z3443,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z740 71),(R (R Z5555 u93 93) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u57 Z1248 57),Z2233⟩,⟨⟨(R u7 Z340 7),Z3614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z913 u84 84),(R u125 Z6060 125),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u65 Z1692 65),Z2645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2940 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z599,Z3866,Z599,Z599⟩,⟨Z1076,(R u125 Z6404 125),Z1076,Z1076⟩,(R (R Z1923 u109 109) u117 117)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3352,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z680,(R (R (R Z5111 u84 84) u93 93) u117 117),Z680,Z680⟩,⟨(R u71 Z1161 71),(R u125 (R (R Z6592 u31 31) u95 95) 125),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u71 Z2018 71)⟩,⟨⟨(R u71 Z321 71),Z3501,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z754 u95 95),(R (R (R Z5582 u93 93) u117 117) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,(R (R Z1363 u28 28) u31 31),(R u112 (R u76 Z2275 76) 112)⟩,⟨⟨(R u71 Z363 71),Z3642,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z966 u84 84),(R u125 (R (R Z6136 u31 31) u95 95) 125),(R Z966 u84 84),(R Z966 u84 84)⟩,Z1788,(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z609,Z3881,Z609,Z609⟩,⟨Z1105,(R u125 (R (R Z6460 u31 31) u95 95) 125),Z1105,Z1105⟩,Z1977⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3382,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z705,(R (R Z5243 u96 96) u117 117),Z705,Z705⟩,⟨(R u71 Z1174 71),(R u125 Z6644 125),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2023 71)⟩,⟨⟨(R u71 Z327 71),Z3521,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z811,(R (R (R Z5648 u96 96) u117 117) u124 124),Z811,Z811⟩,(R u62 Z1509 62),(R u63 Z2413 63)⟩,⟨⟨(R u1 Z398 1),Z3663,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z976,(R u125 (R (R Z6200 u31 31) u95 95) 125),Z976,Z976⟩,Z1814,Z2681⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10066 ok10066)
