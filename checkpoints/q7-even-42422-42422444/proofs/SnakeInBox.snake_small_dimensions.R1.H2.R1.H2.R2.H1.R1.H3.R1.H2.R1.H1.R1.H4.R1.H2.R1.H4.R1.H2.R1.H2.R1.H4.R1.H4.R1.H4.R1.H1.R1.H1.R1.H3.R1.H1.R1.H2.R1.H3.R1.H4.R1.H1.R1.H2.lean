import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733698323546123) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1144024266716020760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 864791190456238134) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203907735787) (lf 114360215797796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 128654941151284) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 8855256896282189807644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 1117012567241195584) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315055288) (lf 7674728314962298044424) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 7527136367765052981292) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 128656551444556) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943))) (node (node (lf 156132798865434) (lf 1117024657037197323) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691372703) (lf 864790090273521716) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 1117019159478976608) (lf 195719848296484) (lf 195719848296484)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 139648445939723) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 128657491427352) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 119858982027318) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762365821102) (lf 114361960628286) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7527046280383705464964) (lf 100064618528822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1144024266984456220) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1144046259633258560) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708313116862) (lf 6272586616372495335436) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1482885) (lf 17046355979) (lf 1482885) (lf 1482885)) (node (lf 105015777091735) (lf 1144024268058198060) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 126458467762262) (lf 66526963769369) (lf 66526963769369)) (node (lf 3506485) (lf 8191237156723686408214) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 8486204919017992585240) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 1144024268595068980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781927) (lf 1080992568865325158) (lf 16577781927) (lf 16577781927)) (node (lf 3539313) (lf 882809992917844030) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1155205) (lf 128654403534859) (lf 1155205) (lf 1155205)) (node (lf 15503646887) (lf 1144040759390683160) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013001) (lf 9150666024534118629430) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057660081) (lf 6493929528659879837704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 105562176667712) (lf 1433759) (lf 1433759)) (node (lf 62125695688749) (lf 1035913683048071196) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 139652608098376) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 125351037239307) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 128657491591212) (lf 12416639129) (lf 12416639129)) (node (lf 53332690001951) (lf 1080990361923141718) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178821) (lf 7674611231267590848538) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777241) (lf 7379508360984463310872) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 139650057027636) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 82472767504396) (lf 2040049) (lf 2040049)) (node (lf 105562176487435) (lf 999917876880851032) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 9739988966106397196292) (lf 918833285130780683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7084360458003596869660) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 8855355995265201438784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783927) (lf 828753600028393480) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940557) (lf 109960223178824) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 7379508371979579588652) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 119860458340428) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3277079) (lf 7305631311597431685142) (lf 3277079) (lf 3277079))) (node (node (lf 12416458905) (lf 1117018061242564708) (lf 12416458905) (lf 12416458905)) (node (lf 12819194011) (lf 9150666019036560490540) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738332016672) (lf 1080989269525135460) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490125) (lf 7674728328156437577760) (lf 3490125) (lf 3490125))) (node (node (lf 725166411895472272) (lf 7527136356769936703512) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13758931139) (lf 8855464075059188760628) (lf 13758931139) (lf 13758931139)) (node (lf 16175177963) (lf 118757322850326) (lf 16175177963) (lf 16175177963)) (lf 83571944112152)))) (node (node (node (node (lf 286739) (lf 900805696441352220) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8855355973274968883224) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 8855301946572114755638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203907735759) (lf 118758396592166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000834017446539126980612) (lf 1080962875676033076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 864776896805077020) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1080969471202164800) (lf 114912724033677) (lf 114912724033677)) (node (lf 141304358953183) (lf 8191246156226359771144) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1253523) (lf 1117004865827602443) (lf 1253523) (lf 1253523)) (node (lf 20669964324) (lf 1053947877464211500) (lf 20669964324) (lf 20669964324)) (node (lf 1540282755513507862) (lf 8855464088253328293964) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3391789) (lf 882806692101259286) (lf 3391789) (lf 3391789))) (node (node (lf 10805813403) (lf 139654620831864) (lf 10805813403) (lf 10805813403)) (node (lf 12819292335) (lf 8486367063997741006900) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 17047568480) (lf 15369543845) (lf 15369543845)) (node (lf 3457381) (lf 7969885243834116915238) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 900814488306286599) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1026904284635856920) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 1117012566570106934) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 114362497499206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 119857237114908) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 9150503904843137646664) (lf 14027448519) (lf 14027448519)) (node (lf 17249067201) (lf 7453178237092054122508) (lf 17249067201) (lf 17249067201))) (node (node (lf 30238650343447) (lf 15705260043) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 8855355984270085161004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 17047437398) (lf 16711884953) (lf 16711884953)) (node (lf 3522871) (lf 8191246163922941165590) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 1144000077459849240) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 8412634130898297126964) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711999717) (lf 1144050660229972070) (lf 16711999717) (lf 16711999717)) (node (lf 3424633) (lf 891820490707484740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1613957) (lf 1116987274916986924) (lf 1613957) (lf 1613957)) (node (lf 1368229) (lf 1144046256948903960) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 981894682815037504) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 7969669054559328321544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187857) (lf 105562176749632) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 139648446496796) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 1117002666804510792) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 7674728317161321299980) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 136348502524000) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 1026915279752134700) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202699612319) (lf 17047568470) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 810731502253277208) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 128657491656756) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245347) (lf 93467883945996) (lf 131407546245347) (lf 131407546245347)) (node (lf 131950455947275) (lf 7674737355146901635140) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 13490069641) (lf 119858847449095) (lf 13490069641) (lf 13490069641)) (node (lf 129204361732267) (lf 981883685282676764) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 105559559422016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 25233924184) (lf 7969741112153366380552) (lf 25233924184) (lf 25233924184))) (node (node (lf 14027071633) (lf 119860190339144) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 810742497369554988) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823225868432) (lf 1080976068271849548) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3522841) (lf 7969732112650693017622) (lf 3522841) (lf 3522841))) (node (node (lf 119309428072601) (lf 1080990363466727526) (lf 119309428072601) (lf 119309428072601)) (node (lf 12752076954) (lf 7379517383576880857140) (lf 12752076954) (lf 12752076954)) (node (lf 15369789635) (lf 1117019166055792742) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 7969930276531855818784) (lf 3359063) (lf 3359063))) (node (node (lf 864779649611399312) (lf 8412580072309605793816) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907840344261) (lf 8855473082258443518004) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 114359544709146) (lf 16175177957) (lf 16175177957)) (lf 83569326358539)))) (node (node (node (node (lf 1138821) (lf 85768349646859) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1026904284635775000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 1053952276181876790) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411994799) (lf 114361021104176) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8855301932278463594524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 8855464081656258527296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141304358756543) (lf 5682272791614206427148) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10537345157) (lf 9060483158) (lf 10537345157) (lf 10537345157)) (node (lf 12416622757) (lf 7527172396562072010796) (lf 12416622757) (lf 12416622757)) (node (lf 53332287348809) (lf 1144040762880344140) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522861) (lf 999900282413105174) (lf 3522861) (lf 3522861))) (node (node (lf 87971467575436) (lf 6641530511643681980440) (lf 87971467575436) (lf 87971467575436)) (node (lf 17114325151) (lf 1144019870548492340) (lf 17114325151) (lf 17114325151)) (node (lf 196819964190790) (lf 9150621013826612281444) (lf 196819964190790) (lf 196819964190790)) (node (lf 3285391) (lf 882806693846089776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1116976278525444120) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039095364) (lf 128655075049526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723467824) (lf 122059750096976) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433745) (lf 128655074705419) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1116978477548617756) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 128656282927176) (lf 14966972619) (lf 14966972619)) (node (lf 1157564758855909568) (lf 828750301761896460) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 84023517438318590189256710) (lf 136354072682616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 94564443144236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 136347495694422) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 7969930271034297679894) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 774702704563159064) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 1144026467618357300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1974503) (lf 1144050660901060720) (lf 1974503) (lf 1974503)) (node (lf 3539321) (lf 999906881764573252) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 139649520590892) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 7527046286976412385308) (lf 12416589989) (lf 12416589989)) (node (lf 129206509478091) (lf 8855337980866691924032) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 7231844327605877866504) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 128655746457664) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 9150620974244193681436) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 9150620998433449492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535))) (node (node (lf 1261056276323049480) (lf 17046437899) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 136901614280857) (lf 139649520238636) (lf 136901614280857) (lf 136901614280857)) (node (lf 1144036915530023070) (lf 125358956118112) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408201) (lf 855785095008075808) (lf 3408201) (lf 3408201))) (node (node (lf 88521357631641) (lf 8855247886883911794712) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 1026919677798645812) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 111060070252556) (lf 131407411962027) (lf 131407411962027)) (node (lf 774702707851493400) (lf 7969930297422576746566) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 106507) (lf 98965106982964) (lf 106507) (lf 106507)) (node (lf 15772016811) (lf 8855247889082935050268) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1080969471202082880) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018103) (lf 882806691161735176) (lf 17249018103) (lf 17249018103))) (node (node (lf 150634838016019) (lf 128656283328584) (lf 150634838016019) (lf 150634838016019)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1026940575498928204) (lf 14698569923) (lf 14698569923)) (node (lf 3490077) (lf 7010510428015306260502) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 131957099913328) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 8412535051706494795828) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 17047568602) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 855785095276511268) (lf 3162463) (lf 3162463))) (node (node (lf 11476967587) (lf 1144019868669444120) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1117021362528911412) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 104464342564896) (lf 15906676909) (lf 15906676909)) (lf 128653062103064)))) (node (node (node (node (lf 1138823) (lf 1080949679992307723) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 139648177979416) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 1053954475205165110) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 13960151120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 139650057461812) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 900805693824106524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 1144040762075037760) (lf 5436465223) (lf 5436465223)) (node (lf 140203773386943) (lf 7231799293808627335180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1482905) (lf 131950455947350) (lf 1482905) (lf 1482905)) (node (lf 1396149973036613654) (lf 8486403088396713525292) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 48934106505241) (lf 1144046260438564940) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375413) (lf 8781505945485701529622) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 702645110525100056) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 900818887963639860) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 139653682069604) (lf 15504007335) (lf 15504007335)) (node (lf 3441009) (lf 7674728336952530599984) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630814725) (lf 119858311290924) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 8855464059666025971736) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 1144039661892304950) (lf 14027399365) (lf 14027399365)) (node (lf 16175194289) (lf 5682272789415183171592) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695883) (lf 139650190983175) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1080983767806246940) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1026940575230492744) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 711652314142883974) (lf 17047437323) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136901614297269) (lf 139649520156716) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410617757850) (lf 1080989262411497558) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473729) (lf 8781623039076013375510) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 1053936881005592600) (lf 1318945) (lf 1318945)) (node (lf 1153027619828400288) (lf 1035926877187522612) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1974501) (lf 104462731952136) (lf 1974501) (lf 1974501)) (node (lf 3383707) (lf 936859785516154954) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 864790088797028363) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 1053936881274028060) (lf 1515697) (lf 1515697)) (node (lf 120410416439491) (lf 981896881838325824) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114800375) (lf 8191075019440519381000) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1116998268757737483) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 9150666010240467468316) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579145) (lf 139653681840200) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326223) (lf 6125039690877872898070) (lf 3326223) (lf 3326223))) (node (node (lf 14563877015) (lf 1080989263955099748) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 9150620983040286703660) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 136354072559712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293515) (lf 972878685319921696) (lf 3293515) (lf 3293515))) (node (node (lf 106113677893785) (lf 819738701508034584) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530505150531) (lf 1116991671688233012) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071986469458690218) (lf 12349259798) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 819738704125280280) (lf 8191327260602071187536) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1155211) (lf 1026919677798285323) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 981884784794320924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 1026940574693621824) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17249018073) (lf 999900281473581064) (lf 17249018073) (lf 17249018073))) (node (node (lf 1728659) (lf 139651399090183) (lf 1728659) (lf 1728659)) (node (lf 1499315) (lf 8412535047308448284716) (lf 1499315) (lf 1499315)) (node (lf 1728709) (lf 1117012568046501964) (lf 1728709) (lf 1728709)) (node (lf 3195173) (lf 8781397859094644441110) (lf 3195173) (lf 3195173))) (node (node (lf 14698143899) (lf 136355146457208) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 9150404814656219037748) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 128658162090080) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 7969930278730879074340) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 8412616101106624823320) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1144050656874528820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856897103) (lf 130852622024736) (lf 62129856897103) (lf 62129856897103)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 981896879153971224) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 8412580088802280210486) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090831) (lf 118758262374436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217805837) (lf 128654940471307) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 7379562406379015110684) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 139652608032832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 7969876220142187741192) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 128656551280651) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 864785692227010604) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1117004865827766348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 7969786155846221561878) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305635340) (lf 1117024658312331376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117047) (lf 981890283963154484) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789637) (lf 139653412601952) (lf 15369789637) (lf 15369789637)) (node (lf 3539297) (lf 7674728331454972461094) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 810742494416699403) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 1080983767537811480) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 1026940574022533174) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762097385646) (lf 118760007204926) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7527046286980976582794) (lf 119858982346806) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1144050657679835200) (lf 7449731143) (lf 7449731143)) (node (lf 1148553160883421374) (lf 828747003226963980) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 810733705035399300) (lf 14630518791) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105015642841255) (lf 981896880496148524) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 15705260118) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522869) (lf 8781532967083465801750) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 1053928084912439320) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 918833285802065972) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526567) (lf 1117021365884354662) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 891817192172601406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 1080958476085461003) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1080992563630833688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 1144046258962169910) (lf 14027399305) (lf 14027399305)) (node (lf 17248952529) (lf 828744803935240200) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695903) (lf 119859653435456) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 128653330219036) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 1026930672914923592) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 126452897726560) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 1080983768879988780) (lf 16711622839) (lf 16711622839)) (node (lf 1576312652513787934) (lf 139653412601942) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195205) (lf 936849887898239002) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 7527082313574408159256) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 119858847809588) (lf 13356277955) (lf 13356277955)) (node (lf 1974473) (lf 84671790792716) (lf 1974473) (lf 1974473)) (node (lf 109960223064075) (lf 1071975470918910040) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 9740205138888510980100) (lf 918833289358835764) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 7379508363183486566428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634004080183119200394) (lf 9150503900445091135552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 7231871349203642138632) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 119860189790215) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 7527082324569524437036) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855378520966094717072) (lf 112156629188684) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293463) (lf 7969714098252183502870) (lf 3293463) (lf 3293463))) (node (node (lf 14563942553) (lf 139653278367751) (lf 14563942553) (lf 14563942553)) (node (lf 12013887643) (lf 1144046258291081260) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401054597152) (lf 1117018066544164964) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539277) (lf 7674737335355692335136) (lf 3539277) (lf 3539277))) (node (node (lf 864779649745649816) (lf 864774697110732824) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125907840311491) (lf 9150611980239078457396) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726117) (lf 93468823470106) (lf 15906726117) (lf 15906726117)) (lf 119856969080856)))) (node (node (node (node (lf 548899) (lf 85770967367708) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 9150503878454858579992) (lf 55528357404677) (lf 55528357404677)) (node (lf 113812943986883) (lf 9150449851752004452406) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203907735727) (lf 111062083518506) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95117487743109) (lf 1080962874132037643) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 8412580074508629049372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697860) (lf 1116998268757999680) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141304358953151) (lf 7969930263337716285448) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12147990675) (lf 1117004867103031372) (lf 12147990675) (lf 12147990675)) (node (lf 20669964324) (lf 8855301941074556616748) (lf 20669964324) (lf 20669964324)) (node (lf 1540279456911376406) (lf 9150611993433217990732) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3440941) (lf 891813891356016662) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397517) (lf 139654620708875) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 1053947878001082420) (lf 12819292319) (lf 12819292319)) (node (lf 1062975421309026468) (lf 1117024657037197408) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506533) (lf 7969930279830390702118) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 900814492534374444) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035911484024815640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 139652607950902) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 118760544075846) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 85768350122012) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1144026468960534600) (lf 14966989007) (lf 14966989007)) (node (lf 17249018097) (lf 7674539165976971395084) (lf 17249018097) (lf 17249018097))) (node (node (lf 47832447000599) (lf 131956026171504) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006106264) (lf 125351037239382) (lf 136354006106264) (lf 136354006106264)) (node (lf 3162431) (lf 8781541974282720559126) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 6641602569237720039448) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 1053954475070947380) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023753) (lf 1117024664687673456) (lf 15504023753) (lf 15504023753)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 139649519812615) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 1144050654995480600) (lf 1450151) (lf 1450151)) (node (lf 12175202411205714526218) (lf 900825485033406528) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 8191029983444245594120) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1026926277217255488) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1053967667600064540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 139651399286856) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293449) (lf 7969885229540465754124) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685128) (lf 136347495694347) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136902151184565) (lf 128654403960876) (lf 136902151184565) (lf 136902151184565)) (node (lf 139652943790286) (lf 1117024657037197398) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260743) (lf 7969741125347505913888) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293649) (lf 8412526029114077249560) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 1080983769416859700) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245323) (lf 96766418878476) (lf 131407546245323) (lf 131407546245323)) (node (lf 136348502523915) (lf 7969885260326791331908) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 13490135177) (lf 119858848129076) (lf 13490135177) (lf 13490135177)) (node (lf 11611234467) (lf 810733701276532764) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1026926274868330560) (lf 1679437) (lf 1679437)) (node (lf 3080313) (lf 828759097586614280) (lf 3080313) (lf 3080313))) (node (node (lf 14027202705) (lf 109960223260744) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8412526040109193527340) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 1117004865827684428) (lf 1794259) (lf 1794259)) (node (lf 3391773) (lf 8191093041535610290198) (lf 3391773) (lf 3391773))) (node (node (lf 7969822190145161576584) (lf 1117019160485757030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11946770586) (lf 7527091336166825705524) (lf 11946770586) (lf 11946770586)) (node (lf 15369789603) (lf 139653413552230) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 828753601907441700) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 1053947876122034200) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 9150620987438333214772) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177933) (lf 91270202834976) (lf 16175177933) (lf 16175177933)) (lf 83572212629528)))) (node (node (node (node (lf 1204357) (lf 1035913685262712860) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 128653061701656) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 12752191550) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 9150449837458353291292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027648652) (lf 9150611986836148224064) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140204310388959) (lf 5903633720499123699724) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12147990681) (lf 125353386082390) (lf 12147990681) (lf 12147990681)) (node (lf 101167217918116) (lf 900814489246040108) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526963769431) (lf 1117021364139524172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178801) (lf 1071957876451164182) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 7084252369413516525592) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 7527172400960118521908) (lf 140200551833775) (lf 140200551833775)) (node (lf 196819964190758) (lf 1144040764490956900) (lf 196819964190758) (lf 196819964190758)) (node (lf 3309935) (lf 891813893100847152) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 918828891312324652) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 139648178061336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512069) (lf 139650191327286) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 122060286967896) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695889) (lf 1080963975187660854) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 139648446414876) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1117002666804428872) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 7674566187574735667212) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 136354072559627) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1035922479141011500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 17046437974) (lf 122060489244874) (lf 122060489244874)) (node (lf 3350935) (lf 8191291199919214952470) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 981879286967664664) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 119858847727668) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16711999689) (lf 82472499068936) (lf 16711999689) (lf 16711999689)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 819754097288069172) (lf 319495) (lf 319495)) (node (lf 1450149) (lf 981879287236100124) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 9150485886046581620800) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7305631303900850290696) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 128655745875979) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 1144040759659118620) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 1144040762611908680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244303) (lf 7305604289999667413014) (lf 3244303) (lf 3244303))) (node (node (lf 10805780631) (lf 17046790240) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 1053967668673806380) (lf 12953526425) (lf 12953526425)) (node (lf 139652943691934) (lf 126458467762272) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457353) (lf 882806692772347936) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910173) (lf 9150395792063801491480) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1035926877187604532) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 114358605185036) (lf 131407411765419) (lf 131407411765419)) (node (lf 810731499300257799) (lf 8191291226307494019142) (lf 810731499300257799) (lf 810731499300257799)))) (node (node (node (lf 221195) (lf 98962489376779) (lf 221195) (lf 221195)) (node (lf 15771984035) (lf 9150395794262824747036) (lf 15771984035) (lf 15771984035)) (node (lf 44535388872717) (lf 1116998268757917760) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956299993) (lf 891813890416492552) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1237139) (lf 1080973870792310856) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 1144013272941756460) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1035947774753685580) (lf 14698569875) (lf 14698569875)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 131957099724811) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 8486322028001467220020) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 1117024663613931632) (lf 15772442819) (lf 15772442819)) (node (lf 3293535) (lf 7674728330355460833316) (lf 3293535) (lf 3293535))) (node (node (lf 12013838499) (lf 7527172385566955733016) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 139653681676340) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 108862389141536) (lf 15906480301) (lf 15906480301)) (lf 128653062135832)))) (node (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 119856968761368) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 9150503894947532996662) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 14497022040) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552966797) (lf 864791193073483830) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1053952274437046300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 1117021363334217792) (lf 6376005711) (lf 6376005711)) (node (lf 1153061708850118878) (lf 7453160222693544607756) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12147990661) (lf 136348502523990) (lf 12147990661) (lf 12147990661)) (node (lf 170428463505446) (lf 1053952275510788140) (lf 170428463505446) (lf 170428463505446)) (node (lf 66526426882073) (lf 1144050658485141580) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391797) (lf 7453367393773962166294) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 981870490874511384) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1053952276047659060) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 9150666049822886068324) (lf 16577847527) (lf 16577847527)) (node (lf 3457393) (lf 7969885249331675054128) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 94564442800139) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 9150611964845915668504) (lf 12282290339) (lf 12282290339)) (node (lf 14564270277) (lf 1144040761403949110) (lf 14564270277) (lf 14564270277)) (node (lf 141303419363537) (lf 5903633718300100444168) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302663) (lf 139650191646774) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1117012564825276444) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 128657491820616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 17047437451) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526455) (lf 119858310938668) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 1117018059967332438) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506497) (lf 7010483408616565243930) (lf 3506497) (lf 3506497))) (node (node (lf 35736342749209) (lf 9150359763266782461976) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 128654940749876) (lf 1597507) (lf 1597507)) (node (lf 16711983305) (lf 108860778528776) (lf 16711983305) (lf 16711983305)) (node (lf 83571943604235) (lf 972888582535184458) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1368199) (lf 864790093830291508) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 9150359765465805717532) (lf 1450121) (lf 1450121)) (node (lf 129206509461699) (lf 918839883542921280) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712130791) (lf 7305649318299359805448) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 139650862735424) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1144046257217339420) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 9150666034429723279432) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522835) (lf 828750302432985110) (lf 3522835) (lf 3522835))) (node (node (lf 88520954929289) (lf 1080989262411497483) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405433594008) (lf 1144040760732860460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1585320401457315920) (lf 17047437408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391821) (lf 999900283084193824) (lf 3391821) (lf 3391821))) (node (node (lf 106113677893777) (lf 8412535036313332006936) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 139650057109556) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071986469458493610) (lf 104463671476246) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 864774700399067160) (lf 8781623070961850581072) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 819740900531290140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1035947773948379200) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17249018041) (lf 1071957875511640072) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403111059) (lf 139651399606344) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 9150404810258172526636) (lf 12282388643) (lf 12282388643)) (node (lf 1777861) (lf 139652608131148) (lf 1777861) (lf 1777861)) (node (lf 3309861) (lf 828755799991205910) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 17047568519) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 1144014372990271540) (lf 12953575599) (lf 12953575599)) (node (lf 23891583044) (lf 1117018059967332448) (lf 23891583044) (lf 23891583044)) (node (lf 3440993) (lf 891813892429758502) (lf 3440993) (lf 3440993))) (node (node (lf 15235080355) (lf 1053952274168610840) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 7379562420672666271798) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897071) (lf 12349374500) (lf 62129856897071) (lf 62129856897071)) (lf 139648178380824))))) (node (node (node (node (node (lf 548869) (lf 819740903148535836) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 918817893310365720) (lf 55528357404707) (lf 55528357404707)) (node (lf 98530627489893313900199942) (lf 8486367065097252634678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090799) (lf 12349390886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 80999653353768227677749252) (lf 128654941184052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 864776896133988380) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1026926274868412480) (lf 130305886871693) (lf 130305886871693)) (node (lf 2097388) (lf 7674737322161552801800) (lf 2097388) (lf 2097388))) (node (node (lf 10537345171) (lf 1080976069815566412) (lf 10537345171) (lf 10537345171)) (node (lf 20669964324) (lf 981890283426283564) (lf 20669964324) (lf 20669964324)) (node (lf 52232641372183) (lf 139651667722316) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 8781442895090918227990) (lf 3195179) (lf 3195179))) (node (node (lf 156132597514252) (lf 139654083772427) (lf 156132597514252) (lf 156132597514252)) (node (lf 140200686117039) (lf 864790090944610356) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676933) (lf 131957099724896) (lf 15906676933) (lf 15906676933)) (node (lf 3391845) (lf 7969876236634862157862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 864785695515344940) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1117012564556840984) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 1035947773277290550) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372022478413690945710) (lf 130854635290686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7527046286980775231620) (lf 100064618610742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 9150503880653881835548) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 981896882375196744) (lf 7449862223) (lf 7449862223)) (node (lf 17249067257) (lf 7231817308207136849932) (lf 17249067257) (lf 17249067257))) (node (node (lf 30238247673875) (lf 14630871136) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 918828888426643500) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 131956025983062) (lf 16711885001) (lf 16711885001)) (node (lf 3359031) (lf 7674737329858134196246) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 8855139800492854706200) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 981896881033019444) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 9150666050922397696102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375481) (lf 936853188446388286) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 1116987274648551468) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 1117021360649863192) (lf 11879637157) (lf 11879637157)) (node (lf 14564270217) (lf 7527172407557188288576) (lf 14564270217) (lf 14564270217)) (node (lf 16174948529) (lf 7231799291609604079624) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695919) (lf 119859652853771) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 1080949679992864796) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 128656283009096) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 936849886958714892) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233367) (lf 15704260619) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297241) (lf 1117012565899018284) (lf 136901614297241) (lf 136901614297241)) (node (lf 1576312102153994270) (lf 131957099724886) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227973) (lf 828752502127362080) (lf 3227973) (lf 3227973))) (node (node (lf 35736342700049) (lf 810731501582188568) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 1026940573888315444) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 87970325725196) (lf 2040009) (lf 2040009)) (node (lf 9060401163) (lf 7969885257028256448574) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 9740205143287027277830) (lf 98965106901044) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994466657705893576714) (lf 7527082315773431414812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 1144026468423663680) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144050661371723958) (lf 7305658325498614562824) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14026940553) (lf 119860190306376) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 810742496698466348) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118928) (lf 1026932871938097228) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3408153) (lf 8191075027137100775446) (lf 3408153) (lf 3408153))) (node (node (lf 14563877001) (lf 139653278367755) (lf 14563877001) (lf 14563877001)) (node (lf 12752142506) (lf 1144050656337657900) (lf 12752142506) (lf 12752142506)) (node (lf 15504023779) (lf 139653279334500) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 7969885240535582031904) (lf 3178833) (lf 3178833))) (node (node (lf 864779649745649808) (lf 981890282084106264) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543875) (lf 1144039661758087220) (lf 15369543875) (lf 15369543875)) (node (lf 15906726093) (lf 12349292570) (lf 15906726093) (lf 15906726093)) (lf 83569326358535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85768349646855) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 119856968679448) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 1144019870682710070) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203773485287) (lf 12349472816) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112709673787525) (lf 1080962875944468532) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 8486367050803601473564) (lf 130303739125925) (lf 130303739125925)) (node (lf 936861435992506508) (lf 139650862415936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141304358887647) (lf 8191327221019652587528) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1286291) (lf 139651667558411) (lf 1286291) (lf 1286291)) (node (lf 12416622771) (lf 9150449846254446313516) (lf 12416622771) (lf 12416622771)) (node (lf 12617996333166656798742) (lf 1144039663368699980) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3457325) (lf 936849887629803542) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 139654620864632) (lf 10537361549) (lf 10537361549)) (node (lf 17114325175) (lf 8855301945472603127860) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 139654083772512) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 8191327237512327004198) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 900814488306286603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 128653061783576) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1026920777310273590) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 130855172161606) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187975) (lf 128655074705415) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 128653330137116) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 119860189904968) (lf 16040730831) (lf 16040730831)) (node (lf 17249018049) (lf 8191048000041778364428) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832446984211) (lf 131956025982987) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 1144026467081486380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 15704260694) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 7674755344256643710998) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 7084324427007554584600) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 8855355988668131672116) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892581) (lf 139654084771952) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 936856486981271620) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 139649520558124) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 6641602571436743295004) (lf 1515687) (lf 1515687)) (node (lf 113813212455107) (lf 8412616123096857378880) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 8781325793804024987656) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1026926274868150283) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 9150611967044938924060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843385361) (lf 9150611991234194735176) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195149) (lf 7969930265536739541004) (lf 3195149) (lf 3195149))) (node (node (lf 1261056276323049494) (lf 136348770959456) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12416622745) (lf 1080958476085887020) (lf 12416622745) (lf 12416622745)) (node (lf 122610177917086) (lf 139654083772502) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293511) (lf 8191102054232423186464) (lf 3293511) (lf 3293511))) (node (node (lf 87045020344130017658339344) (lf 8486313005409049673752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 1117012566435889204) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245291) (lf 12349177868) (lf 131407546245291) (lf 131407546245291)) (node (lf 17046757387) (lf 7969930296323065118788) (lf 17046757387) (lf 17046757387)))) (node (node (node (lf 7379382255801213173892) (lf 119858847449099) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 8412526031313100505116) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 1035933474257289280) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924184) (lf 7969786148149640167432) (lf 25233924184) (lf 25233924184))) (node (node (lf 7674638256168252833928) (lf 1026930675263766600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 1053941280394346540) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 139651667640396) (lf 1728707) (lf 1728707)) (node (lf 3440925) (lf 8781388851895389683734) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 1117019160754192486) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 981884786404933684) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772475619) (lf 131957100593264) (lf 15772475619) (lf 15772475619)) (node (lf 3424599) (lf 7453250307880231714852) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 8855301930079440338968) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 1144040761269731380) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 96767761055776) (lf 16175177901) (lf 16175177901)) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 128653329661963) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 1080947480969527320) (lf 12148056227) (lf 12148056227)) (node (lf 1035937878814244998) (lf 981896881167237174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485231) (lf 13154844740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 139650057429044) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 1144019868937879580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 1144039662563393600) (lf 1695823) (lf 1695823)) (node (lf 140204310388927) (lf 6272568601973985820684) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286297) (lf 126452897726550) (lf 1286297) (lf 1286297)) (node (lf 1499191) (lf 981894681472860204) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 139653681872972) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211569) (lf 7305766419586253045782) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 7379400274593406222360) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 900818887292551220) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911075) (lf 1080992568731107428) (lf 16040911075) (lf 16040911075)) (node (lf 3342703) (lf 936849889374634032) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 94567060389932) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8486529178191163850776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013063) (lf 8855464076158700388406) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192107185) (lf 828739306377019400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 119857237196828) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 139651399204936) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 7969714092754625363980) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 136354072715384) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 1080958476085805100) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 1035953265466703958) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408193) (lf 8781587010278994346006) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 774702705234247704) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119008) (lf 98962489655348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2040039) (lf 87970057289736) (lf 2040039) (lf 2040039)) (node (lf 3219847) (lf 972886383511928902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 819754097556504628) (lf 581639) (lf 581639)) (node (lf 1515685) (lf 774704904257503260) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 1144024269400375360) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 7674566185375712411656) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1080969472745799744) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 1117021360918298652) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 1080992566852059208) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260687) (lf 7969687076654419230742) (lf 3260687) (lf 3260687))) (node (node (lf 10268893321) (lf 1035953267681312868) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 15705260128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490121) (lf 891813892027105312) (lf 3490121) (lf 3490121))) (node (node (lf 106113677910169) (lf 1144013271599579160) (lf 106113677910169) (lf 106113677910169)) (node (lf 8338874188302428700867) (lf 128654940831796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207851638955) (lf 118756651761676) (lf 129207851638955) (lf 129207851638955)) (node (lf 810731504870522904) (lf 8191327255104513048646) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 352267) (lf 98965375418420) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 1144013271868014620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104516) (lf 139650862334016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130777) (lf 936849886690279432) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269907) (lf 1117002667811340360) (lf 1269907) (lf 1269907)) (node (lf 12148170915) (lf 7379517379178834346028) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 128657491853388) (lf 14564352197) (lf 14564352197)) (node (lf 3178785) (lf 7674593214670058078230) (lf 3178785) (lf 3178785))) (node (node (lf 14698127515) (lf 136355146424440) (lf 14698127515) (lf 14698127515)) (node (lf 1432179870104141854) (lf 1053942380442861620) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15772442787) (lf 139654084640880) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 900803494129762328) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 9150666023434607001652) (lf 125907840311429) (lf 125907840311429)) (node (lf 8855504637150434525356) (lf 114359947362336) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080947482513244184)))) (node (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1026940572009267224) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 119858981945398) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 14899675230) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6346382602072256233604) (lf 900819990092513334) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8855337961075482624028) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 139653681774656) (lf 7449747535) (lf 7449747535)) (node (lf 1153061708850118846) (lf 7674521151578461880332) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1286277) (lf 136348770959446) (lf 1286277) (lf 1286277)) (node (lf 170428463505430) (lf 8855337969871575646252) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769417) (lf 14630518870) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424565) (lf 7674728322658879438870) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 702645111196188696) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8855337974269622157364) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 1144046262049177700) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 7969930285327948841008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 1026915279751708683) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 1144039659879039000) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 1080992565644099638) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363505) (lf 6051207670890045292552) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433735) (lf 900825487650652224) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 139652607737884) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1080983770759037000) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 8191120057635816423436) (lf 3449251) (lf 3449251))) (node (node (lf 819742003801809030) (lf 125351037239303) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106115288719513) (lf 1026940573351444524) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 139653278367830) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 6272631660065350516762) (lf 3522881) (lf 3522881))) (node (node (lf 53328528793625) (lf 1144008873553002520) (lf 53328528793625) (lf 53328528793625)) (node (lf 4765294659) (lf 1080962874132316212) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 114358336749576) (lf 2040037) (lf 2040037)) (node (lf 98965106622475) (lf 972891881070067792) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 1630343) (lf 900818890580885556) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 1144008873821437980) (lf 1515657) (lf 1515657)) (node (lf 129207314800843) (lf 8412634137495366893632) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 7674584199774221926408) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 139650862153739) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 1144050655263916060) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 1144046260170129480) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162391) (lf 7010483406417541988374) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507017) (lf 1117018060974129252) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819259563) (lf 1117021361992040492) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457315872) (lf 1035953273251348580) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440973) (lf 1071957877122252832) (lf 3440973) (lf 3440973))) (node (node (lf 106113677861009) (lf 1053942378563813400) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953832472922519257092) (lf 8486529193584326639668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062978719843958954) (lf 107762206408726) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 900803497418096664))) (node (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 8412535038512355262492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 128657491755072) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 141303956054201) (lf 7969849198544423469064) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 139651399639112) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1144014372453400620) (lf 12282388627) (lf 12282388627)) (node (lf 14497235140) (lf 1026932871938179148) (lf 14497235140) (lf 14497235140)) (node (lf 3162407) (lf 7969759134248457289750) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 17047568395) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 7379562419573154644020) (lf 12953575583) (lf 12953575583)) (node (lf 23891583012) (lf 139653278367840) (lf 23891583012) (lf 23891583012)) (node (lf 3473761) (lf 936849888703545382) (lf 3473761) (lf 3473761))) (node (node (lf 12013887651) (lf 8855337958876459368472) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7527136373262611120182) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503521126143398363182) (lf 108862657576996) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 774704900767711243))))) (node (node (node (node (node (lf 155659) (lf 864776899422322716) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 1053954473191899160) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1053947878135300150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735783) (lf 108862791794726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000833945388945089052676) (lf 1080962874132037639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 981890282352541724) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 128655746138176) (lf 130306155323589) (lf 130306155323589)) (node (lf 141304358953199) (lf 7969885227341442498568) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12147957907) (lf 1117004866834595916) (lf 12147957907) (lf 12147957907)) (node (lf 2523189) (lf 864785692898099244) (lf 2523189) (lf 2523189)) (node (lf 1540282755513507910) (lf 1053967670821290060) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3260715) (lf 855785094336987158) (lf 3260715) (lf 3260715))) (node (node (lf 156132798865420) (lf 139654083993712) (lf 156132798865420) (lf 156132798865420)) (node (lf 140200686117023) (lf 8412580087702768582708) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 136355146301536) (lf 15906676901) (lf 15906676901)) (node (lf 3424613) (lf 7674737338654227218470) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 139652607705112) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1080983769551077430) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 108864805060676) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 1026920779659116598) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1144026466007744540) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 918844281589432392) (lf 14027448523) (lf 14027448523)) (node (lf 17249067249) (lf 7305604284502109274124) (lf 17249067249) (lf 17249067249))) (node (node (lf 47830433718291) (lf 125358956118027) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 8412634126500250615852) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 136354072559702) (lf 14564270233) (lf 14564270233)) (node (lf 3424567) (lf 7969885235038023893014) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 9150287705672744402968) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 918833286473154612) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 1144046262183395430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408249) (lf 972881985465417790) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1351813) (lf 1116987273641295883) (lf 1351813) (lf 1351813)) (node (lf 12416508069) (lf 9150666008041444212760) (lf 12416508069) (lf 12416508069)) (node (lf 7969930299079227113608) (lf 900825484362317888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419117745) (lf 7305586267904576503816) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7600842271574581133446) (lf 119859653468224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 1116978477548699676) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 1080973869248675912) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 972878683977744396) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 131950455947360) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 139652607868972) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 136355146301526) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162439) (lf 7969732118148251156512) (lf 3162439) (lf 3162439))) (node (node (lf 53328528744465) (lf 981883685014241304) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161584323) (lf 1035947773143072820) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122824) (lf 90169349013516) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 9060483083) (lf 7969930293024530235454) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 10268844169) (lf 98961818288139) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 810733700605444124) (lf 11745468587) (lf 11745468587)) (node (lf 8634058123378647646346) (lf 119859653034048) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 119860189790219) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 981883686356418604) (lf 12953460881) (lf 12953460881)) (node (lf 1080978823360086160) (lf 128656551362636) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3490073) (lf 828752501456273430) (lf 3490073) (lf 3490073))) (node (node (lf 14564139161) (lf 139653278687332) (lf 14564139161) (lf 14564139161)) (node (lf 12752142490) (lf 7084369478396991160372) (lf 12752142490) (lf 12752142490)) (node (lf 15772459235) (lf 1080990369036763238) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 8191246169420499304480) (lf 3342673) (lf 3342673))) (node (node (lf 864779649745617040) (lf 864774697781821464) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13758963909) (lf 1053968768722321460) (lf 13758963909) (lf 13758963909)) (node (lf 15906726061) (lf 111061009776666) (lf 15906726061) (lf 15906726061)) (lf 83571944194072)))) (node (node (node (node (lf 1106053) (lf 85770967449628) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 83569326866456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 900819987475267638) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411994831) (lf 108863462883376) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95118293082253) (lf 1116991672695062580) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 1053947876390469660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697804) (lf 1053967670015983680) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141304358887615) (lf 8781623031379431981064) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1482899) (lf 14630838358) (lf 1482899) (lf 1482899)) (node (lf 12148170917) (lf 1144019870011621420) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 9150621000632472748108) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 972878684648833046) (lf 3506477) (lf 3506477))) (node (node (lf 10805813389) (lf 6346382606463792283672) (lf 10805813389) (lf 10805813389)) (node (lf 17114325167) (lf 9150449850652492824628) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 139654620708960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 7674755355251759988778) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 900814492802809900) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 1080947480969609240) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852041) (lf 1035927976699232310) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792661942320) (lf 118761215164496) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302673) (lf 128655075369014) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1080949679992782876) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 109957605933128) (lf 13893198023) (lf 13893198023)) (node (lf 17248952513) (lf 6272613637970259607564) (lf 17248952513) (lf 17248952513))) (node (node (lf 84022336846697872777953286) (lf 131956026204272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 119858310856748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 131948912312406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 8781559988681230073878) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 7379472332187444281368) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 9150503893848021368884) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712081639) (lf 139654621642872) (lf 16712081639) (lf 16712081639)) (node (lf 3506553) (lf 972885284000301124) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 139649519812619) (lf 73735) (lf 73735)) (node (lf 1368201) (lf 7084324429206577840156) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 1053952276852965440) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 828750301493461000) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1035933476472012864) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 1144039660147474460) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192721) (lf 1144039663100264520) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421454856) (lf 17046757472) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 1116987273641721900) (lf 16711622837) (lf 16711622837)) (node (lf 139652943790238) (lf 139654620708950) (lf 139652943790238) (lf 139652943790238)) (node (lf 3342663) (lf 7969786161343779700768) (lf 3342663) (lf 3342663))) (node (node (lf 87046200935750735069642768) (lf 1053941279052169240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 139652607934516) (lf 15235342531) (lf 15235342531)) (node (lf 130307900137643) (lf 108861046964236) (lf 130307900137643) (lf 130307900137643)) (node (lf 702645113813434392) (lf 8781623064364780814404) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1138699) (lf 98962489376775) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 1053941279320604700) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 128655746056256) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924184) (lf 855785093397463048) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 1035937874518523976) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 8855247897879028072492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 119860458422348) (lf 1728659) (lf 1728659)) (node (lf 3473693) (lf 828753600967917590) (lf 3473693) (lf 3473693))) (node (node (lf 10671595675) (lf 139653412872294) (lf 10671595675) (lf 10671595675)) (node (lf 1564735) (lf 819754094670823476) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 136355147104376) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 8191120070829955956772) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 9150449835259330035736) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1080992565509881908) (lf 13490495621) (lf 13490495621)) (node (lf 15906676941) (lf 12349341728) (lf 15906676941) (lf 15906676941)) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 1080949681536499740) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1116976278525362200) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 8412634131997808754742) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 13289062470) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112710479093893) (lf 139650056749067) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 981894680399118364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 140204310257855) (lf 828744804203675660) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1253509) (lf 126453166162006) (lf 1253509) (lf 1253509)) (node (lf 34638307581975) (lf 8412616112101741101100) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 7526974227183351070744) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 981894682009731124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007367) (lf 1117021365750136932) (lf 15504007367) (lf 15504007367)) (node (lf 3408241) (lf 972878686393663536) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 119858310512651) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1053967667331629080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270279) (lf 9150611981338590085174) (lf 14564270279) (lf 14564270279)) (node (lf 16175194321) (lf 7969624018563054534664) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433739) (lf 1116992771199516683) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1026940572277702684) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 119860189986888) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 17047437447) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 1116987273641639980) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 128658162090070) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440961) (lf 8191327228716233981974) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 8486276976612030644248) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 1026919677798563892) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892553) (lf 12349145096) (lf 1892553) (lf 1892553)) (node (lf 3416479) (lf 999907981276201030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 864790093561856052) (lf 1122439) (lf 1122439)) (node (lf 1351817) (lf 8412490002516081475612) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 918839882871832640) (lf 129207314784459) (lf 129207314784459)) (node (lf 135255098540210) (lf 7969714090555602108424) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 1116998269764829248) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 139653681479708) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 1117021363871088712) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293455) (lf 8781343815899115896854) (lf 3293455) (lf 3293455))) (node (node (lf 12416393367) (lf 128658162089995) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184537) (lf 1144039661221216300) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 131956025983072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244363) (lf 936849888300892192) (lf 3244363) (lf 3244363))) (node (node (lf 88521223381137) (lf 7084369463003828371480) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 1080962874132398132) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690250) (lf 87970996813846) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 810731505138958360) (lf 8781623065464292442182) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 614411) (lf 1026919680147488820) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 119859653115968) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130745) (lf 972878683709308936) (lf 16712130745) (lf 16712130745))) (node (node (lf 1466515) (lf 1117002666804314123) (lf 1466515) (lf 1466515)) (node (lf 12148170899) (lf 981884785868062764) (lf 12148170899) (lf 12148170899)) (node (lf 1777875) (lf 1080983771027472460) (lf 1777875) (lf 1777875)) (node (lf 3244321) (lf 7969741119849947774998) (lf 3244321) (lf 3244321))) (node (node (lf 10671579283) (lf 136355146301451) (lf 10671579283) (lf 10671579283)) (node (lf 1432179319744348190) (lf 8855256909476329340980) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 8634112179769926238370) (lf 139654621511800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342687) (lf 7969885242734605287460) (lf 3342687) (lf 3342687))) (node (node (lf 11476983971) (lf 900803494800850968) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 1144046258827952180) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 118757993938976) (lf 1957999) (lf 1957999)) (lf 1116976279532273688)))) (node (node (node (node (lf 1597575) (lf 139648446816284) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1035947771264024600) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 128655074967606) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 15973417070) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7526974222789667537028) (lf 918834388602028086) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9150485866255372320796) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 9150666030031676768320) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708849987774) (lf 7969669056758351577100) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1482909) (lf 17046757462) (lf 1482909) (lf 1482909)) (node (lf 170427993604118) (lf 9150485875051465343020) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287234073) (lf 125358956118102) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473717) (lf 7969876227838769135638) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 8412417942723020161048) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 9150485879449511854132) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 1144050660095754340) (lf 16577781959) (lf 16577781959)) (node (lf 3506545) (lf 8781623053369664536624) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221568645) (lf 128654403534855) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 8855473066865280729112) (lf 12282355879) (lf 12282355879)) (node (lf 14564335817) (lf 1117021362663129142) (lf 14564335817) (lf 14564335817)) (node (lf 16175177937) (lf 6124994647185017716744) (lf 16175177937) (lf 16175177937))) (node (node (lf 1695879) (lf 918839886160166976) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1026906483659112476) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1117012567778066504) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 882806691430170636) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 125353386082400) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1035947772606201900) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 128658296324182) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 7084360455804573614104) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1116991671688151092) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 118756383326216) (lf 1876169) (lf 1876169)) (node (lf 100064618266635) (lf 1071971072872398928) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1122313) (lf 900818886352863243) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 6715425576528734748700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 1053954475876253760) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 7969732104954111623176) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 918844284206678088) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 6715425585324827770924) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823360118984) (lf 1144050658216706120) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3227927) (lf 7231844335302459260950) (lf 3227927) (lf 3227927))) (node (node (lf 10805780617) (lf 1117018059967332363) (lf 10805780617) (lf 10805780617)) (node (lf 12819259547) (lf 139653681610796) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457250336) (lf 128658163056740) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457357) (lf 7305793446681575456800) (lf 3457357) (lf 3457357))) (node (node (lf 7084274890716363292816) (lf 7379562404179991855128) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490495683) (lf 1053967669210677300) (lf 13490495683) (lf 13490495683)) (node (lf 1071985919098699946) (lf 114359276273686) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 918817895927611416))) (node (node (node (lf 1663115) (lf 128654940471303) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 1053942378832248860) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 1080983770222166080) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711884985) (lf 7305793433487435923464) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161207443) (lf 1026932874287022156) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 7379562415175108132908) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 1035940071327137868) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 828759098526138390) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 1117024658043895920) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 7527136372163099492404) (lf 17114341567) (lf 17114341567)) (node (lf 195719848296484) (lf 1080990361923141728) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490145) (lf 972878685722574886) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 981890284097372214) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648378493358686254) (lf 111061680865316) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 810733703893778460))))))
set_option maxRecDepth 524288 in
private def p30941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c39a839c8c7f190c31f8684a14f0f0c20846f780560fe20e7c5570a02073c37b813089a71cfc26950a5857a188a851c027045542863488684a13f17742b38575045542760fa822a8d931b24031509b896e41de1e18412a0c7179c14a5049836604f2821c5e50d093fee34c82bd072d1ede2f382968f6b0f241e386568f670af434783968f571a947fd479d8e4a1c623cac29d010b033401a827b01091e4e07484e0866303cc09c43298652193c1984791a0c6101a042c07101091e3e03890768f13014c3c846b580aa1ad23c3c19520851b8e0ca86e280c7013c0314061809e0182119c053046502260388088880f0154203440580aa1012204c055081108de029823682630144098412f80a204ba225c0770895021e03880868edb1eac3b647278f561c9a3c0c7ab0f0d1d6e3db875a8e131edc38446eb8f6e1baa39fc7b3209100363d9800c81e31cfc078473d8e7e1cf2391c73f0e451c4639f87108de71cfc37946e98e7e1ba23bfc7810efd1dbe3c0876e8ec31e043b047558f021d52378c7810de11dde3ce878e8ebf1e743af47538f3a1d4a3bac79d0f111cce39987948ecf1ccc3bb47438e661d9a37dc7750f251be63ba86fa8db71ed43a146b38f6a1be2078c6db01e10036359800ca04f01f481342b380fa0aca230c07f08c1029603c80a4814301e4050446380fe118a233c07f08cd090e02d824284eb01f413a441380ba104a09bc059026d04fe02c813e80db015c036409f80f2027a04ec0790139028e03c80a28273016409c410380f6040a0bec07b02f9105602e8414882f017420b506f82ae41ba801c3cb20053f8e02d8fe2a1330af43cd50978bde1a1284ac157211d424e2b483d4a0a3069c02c815320a142462b9802ca11f03cc09dc0590275423638f870d8f3a1c32845c1a7027b016409e50898be60a52843c5f30915421639883768dab1b541bb441980ba1062841c27b041d420633f852aa0ff06ac2a9507da016154a83dc6010d4e1a82398c7750e6141e615b8624a0ef09ec0669046846b014c11a506181d6417625580c68f470b5406342d785ae031a3b2c7470d891d263d0873f0e7a0e8a369c3410655119603f846485cb0b9406346cf81ce0782054c0a920ba04c2002c0a90d9e1b4c3d987a30d8a1d24002840488d301fc2344005800a018a36ec3170db9134e3b284d28db31b64054505581521b3c3d986c500c5412636780a88f23412411a46d58daa02a2381c04f0e05019602780648e0700c403046e38286033c14e86dd809e1b8c3ba87030466002400186dc8dc7013c36586e320c11b5636a872f8f221cba35bc00d0152415435b507581e641c2839c0c509cd41c602c81b502711d163d18744a0df03cc19046d18da202a23a6d06d0745098e03a82628def1b7c37b429180f2037c148874ca0db1ea439b506b89d215723d4c7ab0f511b5e36b80a8a0d30914195505b84b20eda82cc3b901ba41623cdc4ad018d1aee06d86ba8e0b02bc05a879a864301640d98321026d099613280a920aa1c12380c7a30e011b263d186c8a08b03a40f3503b860a402681d866a8e9f00f480446cd8f6a1b32166d04505991d36021809c8dfb033413d82cc8d7701e401d809c8d731d3c05486bb0db11ad637e87030d6a1ae4362874d20b5419e36980a8a0b7416c03150658f461d22831c7030eea1d32830c061000204ba042c08505961c5636687b50e29417e03f84a7018d1b7e3d186dea0bb1b7c3d186d28e2f1ae438b505b800a101a82cc079031e1e6a821c0510062033c0a180610152410c362504fa09e1bf282bc7b30df91d1e3d98746a0ab1ed4368505381aa073405490430de9414607981368dbb04bc03086dd209f1ecc362504d81aa411a800c07f2001412e35c8702a0931c0c05486b90dad411e165904581521c4c821c7b30d9d1e6e020809c8d7f1afc3cd47298a3a132480e46c387ce13f20fdc6c30e5107e60fc81fb0cad4106264855aa07f07042ae503d8122124a81dc7a70e371edc38d46bd8f521af439b839ca0730afc1ce503787fe141a360c77f0d821cec1cf47b983920e7a392c7b90e491c7638e839f0d7a1cda81ac12b063940ce32c869c8dcf1b0437347698f721da2818c36706d20bfc13a502fa052195a816c6ed20571eac38e42ed8a1e142216cc2ed05b2031a319c6330d0940a601380290aed409e0ff82b704e9409628a812b0a11071616481c507450ace1598274a04717bc1f8848aa043179480fc45709154076334855b09d31ea43d5877a89bf137c05984e8a03707cc0f8836aa0330d9c1b5807d03e20ad413a501786fe0d9a80ac07f095e0f2c2345013868e0c4a808c0f30245403e05780b30a991cae3d9872aa01b1aa4342500b8166030c0f0441180ba1042804c05701c6057c03646e18f221b822cbc5970b3e195a803c2f30625401605c80bf005907d60f981f50cad400e02e84af0821400625884689fff12e40634ffd835615323b8c7b30ee107a605680bb03c9078e0f480af03c53fee32c86809ff312ac2734ff78cb2197c2e3454f8562188a2a5c54f0186152a7fac5210cd93fce3358ff18afa3fbe3d387858f6e1e127f6c5f30d093fae28d866c8207040c0be4fe989da3f9e277802c9fcb0b143184fe383ee0acc1214fe18a22130c7ee427d858a09f27efc4c50992340a7eec3ff0861) (ReplayFast.packedGroup 6 0x79c8f9889d1dc604ac47051939d120d649048fc09d131eec8c9805900ae0d64904816b1d121a04356811503d13a262e2865923d23a2421788faa3d3238421191faa32717149084fdb80ba016c02b8423085e39927ecd1930af51eee7ec83590f753a3e02e80571d1e163c7434fc78176017402c8f311fa20c5c2c78fc71ff63f6a3ddd1e9241e3f6405f80bb015a017402d805900ae079c2e2825904aa16d42e084e724223a2c7988f8b1fa23de47b48f9d028647cc14e87bb0fde0ff43c35213817e02ec2a94f479dd2397c0a18f469e97016c02c80571cd23bdc0a18f4aa423484490989110a3e2382909c5150a3223aa908c7e70fba14443f0520f86aa3f62744c05d00b2015c7468e4b0a063a22906c5c523c93f668f48057241239e48f4920924193f4e02c805d017e02b42738fd91e663f4c213850311c1483602c805d1f823edc78884270a06482e2e288e0a41302fc05d92090d4a154a904c0bf01764822902c0bf017602b402c8141240a48340a381491e22482c76d520da40a050405f80bb015a01647e08f0f02863d64905c1e70d5a482634086590aa548160a080bf017602b402b920503ce1ab434086590aa639e2902d20500b2015c903ce77028a390a902c0571c9d480e1a1889ca403050c7ad51ff815a02fc8fec63f09cd47ee02e8fb6a3d319fc8f451f9801e00742f785f3045547de45281c9113547d638d8306a3e723ac3ee81c9117940ae815877aa3e30dfc1db51ef80b601641c682f9066547a62e291e8a3db017402c80571e1639cc0a18f54a3d7016c02c82f1065d47a62e080bf015a139c70c51e780b2015c7868e7502863d5a8f2c0bf015a18da8f1c05b00b20e0c19451e1853a1e2235ac6b504691d5e328865504011d1617c8366892f07ac06dc2a9046900ee01d80db00d9112e24b846d08960f743a28756a19b1a9c86651df89061d661e284608df7198434e45fd889617f437d8758a3bb01440d086d6a3b70f4c32b415382a604e28ecc0ff027d475e1fb80470b1547560e4910aa3a744cc3d351d18c0e473e32f869aa39b19741a18680a397149436151858cc20e0c8c251c987b615ea8e3c1a922c947160c880410141470e22b8490a38315ec23a91bf8ec21e2a8dec5f301360a5a8ddc045014946e63c08798a36f15f489cd1390f1946d638d8308a36740ac18251b180f201f42f88227053146be10d8292a35b1ab42948680a35714f42af51a986de1a728d3c5c309c9469603f807b0a6d3a668d28e9d08da3a628d2c46f08e23c7231bc63709cd468e29e85f70d41191e2f08646a34317a4342519f8bba177c2f08622a33b1534350519b860e1c8c8ccc7b10cd1465e3ba857ca32b15f48c9c7750e3d46463d3866aa30701e403e82e32305463e1a98347024546361048ff2a31701fc03d9186a31301e403d8190a30f13ac29c51858d521a7a2cac5950cad460e2f682968c8f01fc03e8646a303086c14c517f863a19a40fd87b0a2fb139c247517b857e18ba7f8c6010c9107fe7f8866883fb07f40ff8656a2f30bfc8bbc65703fe0daa8bac0eb09c9003602981eb001910262c78408a2e70a9c0d19066841f07ac10751718082037c14380a0a2df039c0d580c6a2db12dc20b4fef8b023fbc335516ba2ca031c03d836aa2d318b48b3c6bf0f593c7e217842b1e3d459603e82b5018d098e2f285d88153014405441ef83de098a8b1c04b005945862b786630cad457e17085f301260a5a8aec1ad01f604fa89ec4af2279456e041847d21ce06128acd02b0e6d455e1bc82f906c945560dc855ca2a71e142be515185b60ee28a7c21b062545363568684a2971bac3bc514989d61b0a8a3c2b5072d451627584fca2871784342514181c2139289fc6ad06ae1a0289ec3cb082544ee3558684a2731c8c182513786b21a0289ac2f306d544ce3c2857aa26301c403a9104a25f1d6c3bc512d87e2162a895c26f06d544a629e8534a24f1ea433551258ace175a891c4570a6544861eb84fc89d313a4334511f8f5e19a288ec6af05d20ee288dc6af0d0944660e48562a22f0f5c2bd51158ad615a401651138a2619a2888c4eb0a650b96326853285a70b4c172510f82ea14d2886c60b018d442e3349109a0da0e7a883c5170cd94416162827ea20706e40c151018ec61c4414050ff84de176287ec26f06c943ee0f88274a1f301dc03890f2a1ef0d1c80350f585b60eca874d0e90dd943ce2638478a1e30afc0dc83b6a1df1a5c1b350ed80e601c4875c1c3030543a63d48668a1cf1d7c37750e580f2037406350e3808a027a3b2c0e903c9101e203876500c541760d580e920b943862b685d6a1bf17cc24850dd8a5a040a097c19f062e04ba857c5e3215d436e3628062a1b306cc09c50918aea424286bc4ab0aa543562bb8656a1a706a40ef43cf879e0f3432b43af875e1a12868c4a90825433e255844109cd4336304869a8e0707ac381904f0465432e1788312a19301640d980c682af055c09150c78bca1772862c5e10c8f18042ed46418c8e190434250c38d521a72860c5eb0d0942fe1cb90bd85f20daa85dc37d018d3ffe0db8ffea173188c310856d0bb942de1de8404a16b180c06350b381e604fa84cc1b300b24262855c4b921553ffe15e8ffea16312d420b50af8ace1772856c5e10bb942ae34c90a4a14f12a485350a9860a)) (q (ReplayFast.packedGroup 6 0xa7439f80a90d8a00040304f618aae395278ec41b017e02b412c86e10c8b191427346e180ba1b8478e84271ebf10947de4f1d9f6a38f62178fb28fbf016402b8e571d1639242ac850512211d164bf82c511ad1b8602e80571ce639dc2118e748dbb17b434246b9a0120c1a303c60d0d3917f60ba874489c319848f744bf9ebe10947b043c187821ae425f86dd128512fe25f84fb07821ae425f84e1083602fc05680570c0e39c420e85fd1ce9181e25f84070b07106c90c44e189f61084212841b017e02b402e80590b62139c3ef8f1d02ce1f9c0a184e104aa3dca25fc6b90782101c4a4841b017e02ec02e805b0dc2109421385830dba250c33487a70f5a1e1435f84bf1c7a154c32f85a70bee181c31589469c7b16c47e946e180ae1b846df46dd87fe24422c1c421084a106c05f80ad00b63f347c28e3d0b06139a35cc6dd0a1e0f0420389490d720464371d19b10e11b7636e80bf017601743708fd50f9213f236ec3c10f8e02ec02e805900ae3e6425e84fb0f761b847438fb51faa3c9c12a80d30e9609647cd829d0f2a3d9490781950dc61e1c3f386dd062a12741a98fc51ff63f5a3cac0bb015a01740b081e103ce05fc0c783990f2a3b2a7ccc3c1080e25241eb86e11f0710c43a98dbd8f5a19a2370c3c1080e1b844a447bb80ba016c7c48fdb1f0d1d2e7bb842f1ee91b8628b89108b07163c2d88942897f0f5c2c1857b127d04c63a590650dc2419c0038130878302fc056841b078247f425f47039036070c46b44bf897e015c6de43c188360f0490d870289c313ec3dd863f02ce02ec056805b09c11eee0b380bf017602b402d84e709c33d847c1825909c207840c78f99073205fc3ca8ec88e0712fc3dd8427203a1c0a722c2a70db91c0e3dd8427078212fc20d8407017e02b402d8e451fa6139c7c582551ef200c40f582591f3a034414e8fbb0fee0184381835306821b147e3905704693eee02d8f8b053a016479880bb015a05040a18f6903c2079c0bf818f073202147664e458f76101c2d8896b07fe246a71ecfcd23ca3f3a3ddc4070f7612fc20d80bf015a01748fe8fd08bfb16c427344e1817602b490e43c1897e38f425f841b017e02b402e805b1c8a3dfc7da8fbd0842139c27091e51f5e189c2358fc308fe128c154858f1f760f042fe4e45880e1eea71ec41b00ba13ec4b8d1ff0fbd241678481431ea51f7e7d9878988423eb225fc05d00ae12fc3c48e73085e47a427d8fb48a0f19bc3d287690a0d1e263c4842b085e12fc26184c90836101c05d80ad00ba1f7c0b081e70a560eb47e5868512e224123efc789085e12fc3ef805d02ce38aa482c01f001e24142dc83f88fbf1e2421784c90836101c05f80bb0a5647dc90785530fea1f7c6ddc6a70d0916162c286849233115c2eb47bb8a3a144448d4789897e015c02e8dba8d73106c72244cb8be6026c24944bf884a108c02b84bf123239da25fc4c309921eec482840712fe108c33787b10e7a107421284bf09961e240b386b88f9313ac2a646b98f92016c02c8057009a39247348e8307e225641a9834d04b209541a086b9111239b472f88b304120a7418b82cd032a0e7a3c4c40709921eec4bf84230cde1ebc37384c3120a1f2420e8425097e132c20d80bb015a016c02b92051c7a39147348e8307e2171c12c82550b1a39b472f829d03d61e240cf81951cfa395c90fc3a503cd3916203852a9c7b016c02c80571c7e39140a783f1037a171c12c82550b1a390471e91e183d647823ddc4250846106c20380bf0176015c3dd86a70aa63a3490c8e78a43b05a40f3506ba0d619ba3ddc41d084a108c20d80570f763a0c738921b880e48660b3852a8b5f02fc00f85ae8f77106c3dd5217908a223c104895c9d1346d43d34919883a109402b92168f771a1400f800f0bd616141fc45af8bd617842314407817602b402b87bb1d1216bc33f84070a52079c48c8425083a485e27d8e70923314a433f91ed12311f0e8f48e728d73232426488d4880f3a2420385c50a521f72203ce890cea19fc02d8059080e102617c832e880f171405d85af015a05040f38e890cfe1eec02e805b00b2015c02687c323e622747aa8f491c9e3b6c7ad8499062e034c094812b1ea23fec7ae82a90d721022005c00b0006101a4b8c5eb0bca25c22d7c5af1d121eec2948918a42b0b8c1dc49198b8a170490287dc8fbf1f9c90284c30bd61f7a2d7ce890cfe16bc8f187bb017e02ec292855311f647ec02b84251cf116be744867f0f7616bc48c84250856017427d8fa892333a24292867f0d5a1eec475889d11c204ac2de88ed0d0a246490a88df098e1704479521590ba01648fc85f31dce08244154919823e23ac0a080bb015a01640f088091157070476d45af9d1214942d7889d242e23822d7ce890cfe1eec02e8057242a132448c9217116616bc45583ff1ce5485e09592169233170448c52179d1219fc02c80571c854856452891100b2015c0958e42a41304a409286b6a3d310942158fa8a3271b143a384049e9717c43424e89a3263a243dd91e923ee48241aa83431e9547de02e80571d1a10947ea4f4b817602b40f3805900ae16d42e092051e96483c7248e5723ee04ac18b8e7d1ff63a3c48a520f80ba01642128f2702863d92902c7e709921fd28f4c5c523263a2405d80ad00b21f7490283550686) (ReplayFast.packedGroup 6 0x3f127ebc1c113d13f1e816830a901301844044f8f838606024c8c1c913213dbe0e18563229606027b6c6a10d3e197c35a4f3f8cb21a7a79ec1c3193d389e16e829a8c430adc31048f180c223c2225c52123a9073e0cc81ce877f0efc2254e0b87b647026ffc05322e537462f38e26811300d4044420f8062083a3e2c1b10f893726357921482a7069c0a94dc386ae46b23b2c1ab0ec925063548fc6925b0bcc1b248738bc64492421c6a723a120660d890dc8f43174481347638d4a40ca379c041013d02864818dc30141173e03b80710b9e37442e787630bc21bcc2f1895b0f4221cc03b80750bce210c104846b00e6206479f8f6d008602940ba892c9033173c3b185e10de6178c4ad87a100ee179c421820904e625046ff45cf8ec601c403a85cf1b921d8c2e785e10de6178c4ad87a100ea179c421820900e62064496852f1e7a406c4a0c0430455206603b807110e601d442182810e1e1d8423c86f108d6250440c892912592066039807100ea20640528183008615647b74de98b62170c2094dc3802a005c13a80c508c5002e2c7800a92af05d429b492982ea249e29a865506d5240e05880b304ea00ac23147638de61e84038807512e61d8c2f48fd712ad210625c8815856e031a3ddd02d060d1d8e4b985ed10811bce3d089030f7640243af87630de624a4493881512821df429e887308d601cc03884c70abe06e487881751b8647140708de8924f01cc0388184906f131c2ad47bb8f4220dc3d0890321ce179c7c7887308d61a0c03b807100ea14bc0ba8e0b1ba2028c06e80df0f7520de2f185e700e201d441b892704124404804d00910e53e3e4398f8f209642042f3894121f21d8c379871121da44c43fe5081a102412e82590f18bce01cc0388075125205d46f1828f1b85412e7c7887321e221048259130a1e33e3c878913121ce05d441b50f18bc61c2c3c090e702ea20dc49382090af9439e039807700ea379c2e78de29f1f21cc46985e70bc63e3c825c70f0ec2402687c894092071e84804904b12053e3e0388075104e25144664903a102178c2f3862710e611ac341807100ea250426390f90eba1d8c3d4871121e23e3c481869aa10321cc40a88d3128243e487390eca09721cc2358683209605d429a85370c9a1954278836b0b9e118c259869b12f9412e4a0862710e611ac34184c721f21d743b187a90e2224a42f3908120961a6c7c7c5cd00ee01c403a85cb0c263e3c8a08eb8a09701c403a89290bce178c481c90304fe0a041628209119940263d0894110e643e43b187110de640243b0879f098e412c84085e712f9420687885e312f9412e341837f21021a7c3278189202d402634190092096178c878837f0d421a7c2e6911f8c9e0d92878c07100ea213c4a28964a1030dfc34186a1076e17dc8bd504b8d0601cc0388075102a25f4420818306fe43c413f50098d0601cc03885e7102a25f40c1837f03720b6c1db494584120a0241ec945107a178c4204ffb841207fa4a2c5f10bce255a4a0c07100ea25142f385e310763f5c4a049038cb219ac423490182ea39f2439c8730bc617bc481487390e624042f2895690e73f6c43985e70be6240a7edc07500e23f5e10482811fa746cc385487390621794420486185f20caa3d0c8610f42217c7eb888b1fa621e41ed88729fa7178c441487380ee01c426284790eba1e042bd486789fa193434047a18f4221867fd88608f433f4c7eb888b0f4201dc03884790eba1d7c3d4877d1106179c41182c510b221cc7ed85c51122144c4334fdb8f420afc341856303720ee41aa8fda9fa73f5c4458ffb1fa621827fdc5e511053f6e33488908f431e844458fd78bc2220a3d0c88300e201d42f3882304fe179443087110f4218c47e9c4c710e53f3e1bf869c9f8f0e0c37d4fc58c62459c3374fbb8caa0cba7ccc2f306cd3d8607080a28d6b12cc15b85d30c3d002e00586b49e3b0b3c1154e7d89d614d2728c6570f6a39162b8802c85671abc32441f783ee0aca190c0fb064118762f2857308aa175a30dc61b018a1872713c26f05293776022809c81df01cc077819b0d6d00fe01f843d00d936f68e9866a81b7163c06d49718e961eba3efc6bd0cdd1f16297817c8f770d841db47958b961a123c3c0bd015a0d4c177476f90ca0ffc43e474b8efe158a39dc3a30ac61dfc39d46e18eea36f21d4c3a90d09160e16283a28783032c0cf8e4485471a9434241ef8ede447a0d0c2a303dd018605f80ad083647f403081a100ba015c2c18e731ce2107473a40a99ca2395420e8e5280c30184370842b078202a420d805d1f66059c8404583815219fc2c1408984f60222370c1a10782017471343c18782050421281a10152106c840841b00ba25c21e0c4210342385405481670782068421086e10a0a1f82370c0591bb9068627d80a98782016c02c80571e3a018437080a9034212843a58e6d1d16392473480d9053a14143e2825523ba397c82581eb04660c5c73e80bb015a1f7c0b0921e8e97068420d8057084613fc908891102c23d820d0c05d00ae01647428e871c8e1554280891081531b8402e8059015206842178f25028e14043f083591236147448841a180ba1eec02c8fd11f363c9c24d829d04aa1d2c3ca8f650ab21f1c3c340a9884e10947174061883647fa000c4a1009a068428287c501a2))) (q (q (ReplayFast.packedGroup 6 0x4984981531986fe0ed298bd19b1add1d163a28844a62b13247f253138b7a35bc08a922923364c462898521142548de91b8490a6171244983c0e109cd48a697d92291aaa13ac8c5890102ea151c29c810d022a0474873846300564afc327930925c24bf418387190e361c9439a8d870d4a30c4983836f26162d2c643930f858a0e72986c2ad04e94b960d892e4a61734bc81a8a2ea45348a46aa53098d520dfc983d03106d245e615b869ca1cf05d484b84530d121a448bc90e720614c16341869c8f430d943d08656a6071aa41bf869ea603195432692ff871a0cb297ec5e91b754bee6b892f989d64bde8c5890102ea14e425892e50aa54bd61f892f3878a118a978c2ff0ad6195a977c5130a3a32d2976c4c7098632f2975c4c709863352974c1db076d4a1e3319286a5cf1ec47f552e5818206dc81852bb84c24aea971c5bf0a551c7638e8304a5c30be41c68366a5bf0be41c68364a537131c94d4fc5858a3f1296ec73507454b6e1629158a5b317dc31652d7898e020c23c52d5858a18b2968c65f1ca14b360418dc6a537020c6e9522989d648a23b5c71b0ed54a1635292849edb3db4354929aa4cb080c81d522989fa486e287919aa41f08247f750cd831205f2705c0410139240e70589031791382e481921b08ca382c2f692290d4e4992705c9031c1617046b74e0ba436240c23385b90056119406282750052030c907817d1c164334327836a9c17119c2dc83c507a2005c014844909fa048c2938e0aa41f119c00b802b241e48fc2878b411ff6357a90dc903179216e448185c124521a9c36e92cd1ade35546af921b0cd21e9c38d927d168148a64818d70a437143c289851d0d8632c264ec1c30ab92b5e0e0818092071704275853502f248a464e911b12062fcc275853502f2446c481890115ae13ac29a81792236240c0b6911b0bd217b468a8b5f1b32020c1048fc703093276275853502da240464e8bf1171629bc5ea921b0cd532764809229193a1a9c2dc86dd09d614d40b692d11b2e344c56a8c9b1b0e2d741048fc725594b4696892d51596463452c52d589d614d40b692d4a5a335e48e8d18d1695327691492d10bda36bc275853524c624046c48c9d0a1e144c27e8049078a118c05990050de609ac14b82bf155a452c6374c9d95ae362464e816d23a14b466d784eb120214d40b692291b124b442898aad25ab1eec7c7818518be020c58452d1920248a46c48ad709d614d40b68c9d1a2a43a49568b5ea45317ac6dd92bd09d6240429a92291b1213ac29a816d25a14b4e289851d19614b4664e8daf15ae336428e91d0a437486c3d352cf82563a4a89bc529226d4b3632684ed219a11a2965c1150a554b2633185710cad4b1e06f809ca58b072483552c383ee0d92960c3f309254afe1b58367056a09d295ec5eb22354aee1b78368a297070c8a552b98ca60d9295bc5171a553f667ec8306a56b1eec0c252b389d613f4958c3c5255f01241fc490386fe240a956c08321d54aae1a09276a24344842bd52a987fe04ac78552298bd60f9c91484d90082124a953c2f907120d928f0c0d523c14a9617c865d0cad1af635e866aa5470e5c1b252a185f20db2705cd991b1234547058cd8a4cb0b7c9325277848249da94fcafd167204ac4de529d82fa009c13a49038bd616bc2f6868300fe1a8488f84b30c16240c063529b86fe447a94cc65d067e0caa94ac3ff0a2e4a5294bc179072214d4326869ea52b19a43d687770b214a4e2e18b9aa0730dbc81c529185d20eca947c663065d4a362988656a517170c5d042eb85d20aca16bc2eb05ad4a260e181bf13914a1e12086d2a50b196434d5283841246da940c209227344e42bf51bfa37e15fa93fc043014949f61048304a3b70f448ed527b810611ea93cc2f906f20d9a93bc66310c149d63268534a4e717046d752718086027a937c2df052949b6070809ea4d70f4c2bb5269a3ea1cd2933c2030609499625384b30c91498e279817b0a69382e2618e0aa4c3193c80b525f871a4976330869ea4b70be48b05259879612bc2315257843e0a52813c3c5204d447e88f869ea4ab0be41c58364a4a70d940d7817ca4a30184475524fa1d61bac39a524d81320a5a925c47f094e13f427684eb08d14926522851919ad491e21f84caa48b129c2735243816611a2920c1c3037e28a2691cd550a26348a91fc07f1fd213f41e2923d821a00b291dc12b22fd48e62648f56a46f11a42538492a46b170c2954fd79fae2a2a919d2331986148c51452338a3a14844fc523181860e5a917c1c3134548b619d8328a243143c890522b81ea048a914c0f52431489e28e85171a5948963528f3ea447018447d522180c223d290ec0611179486e3758f8ea4331b0c2938122a42b136c063520f803e483a3a6c74d0cd107460e880c6a41f02fc234520587a611a28fec38d0cc21a8a8fbc65f0b4d47be19691e5835a03ec0be51dd84060f5c2c551d581d2139a744ce890cdd47468748f8ea3831c7418351ad86de442a7b6c37f1ed945ee0b68f8ea2e7070c0c35159860e45641d151678f76061a8a5c3a320db41b43355131a16605aa892c2e105353db63548f6ca20313a42b150f185b60a6a873c0bd005943761f58492a1030fd4825c2290b1540ce4ac80610b7e23ca816c1a5018d409e10f858aa013018442e4fc58992) (ReplayFast.packedGroup 6 0x199432b40f981ee03e432b53b98166030c0f341d183ae0742909c08f0321409e2798534924f159c2f3826f0bb2484c8138175124e0da415e8699036e42fa813d3b9204d2e765d684c31739329626492ed19494ee62f3826f0136087c14c53b78d2a195a909c5670bce09bc2ec85dd00fe484c813826f0ace179c2ee85d909664ecc04d91bd257a0a64806854f0b5616242738492a04f09bc2b385e70bba1764259902708c142ee1bd90baa4274ecc0ba892706d240349098ffea76b05bc1b453b3811e0b8414b53b1965e2c5428c89b2a49349246a353af977a145c5ce53ad99b2145c6a453ab8a46284a9d4c3d71fdd4e9e87d892ca74b311c5fd812b13bd4e8e37091c8a7430184415539f82ea14e29cec0b1015e0e5a9cdcb5904122faa9ccc20304bd4e5e1e18414a72b0d1c88e539382563c3a9c8c2af072d4e3e9bf8312a5b30f5c6de51d1858a082493e90a90e3e0dbc35f92d88e231c441415179872205bc1b34d37871e45e41b247f39452146c69540a18fe602846bc835d8fe60d740508d9723a2144c69b51d181420d743f98d97023e466c5ef4dfb8a2614845084d238a262eda3f9c35d1a460bcc3f98bd523a2361a3f9cd2306020bfc32a835d1bf6143c27e8115023a4e3c969852107be1fc43f985baa71f25e44ba8a45005a147c1ef8cd69bf74e3c8cd835d1b5e4e3c1ae8d6f06ba2d741048d2305f20bcc17f80a102ea4c6c08a811d06b608ac6fd538f9a460bcc5f98d2305e60d7417c83010caa2f245ba8175221e4c6c2a48bbb027e04544e7835b271b04ac6ec538b8f0a4722722c56f1c894e26964802ca70f05d41b353858a3628ca9bbc53d0d414bde19d92918d5e4a42691d385023e4bdc5a08d2326ed4e161ae92f71add4e0e0e4812b1db54bde0ba836709d6240497b869718f94e06289852114194dfe10a822100594df61019012a6f70d4c88e53798bd6124a9bbcffb17914dc629e85f70d454db6101857ca6c71a9c860535787b636f26aad2e9018d1e763ce830686bb0d740508d551af11dae183876b0a1135561ae8d5517aa4a0c5a54d5586ba4d5c6aa52c385f24b0c43053418f1a1e1439e8797073a4d0431653618d4a3cfc9b3854c8eab1d543c5535d8b8235d2999c2c526654be639a8582a4530b1485451778bd644ea1aec35d1ae20d7497c4c7da2ee4afa5b5c3450d011c46388878c86bb2dac9ae86a50d0a17ac914835d1ada02849ae85c52452044c1ae8bc91abe4ddc63e435d8d4a1a1432c817526c24d8c32a835d0a72443c1b4807f090a14f42a4838f0322101c0eb80c6a45317149ae86a50d0a17ac050936d24524dc46b68d5f26ef2d041048cbb09924dd67f29373a2a61e5a9b8c6a50d0a19640ba93630caa0d7429c8369090a0dbc0c891c183724702914cc7d25d64d7432c817526c6195417f8539221e114c29e8407023a48a29b6d36d023e2f229b7c1c90e754d6616287498e9218c296cd2d90ec50d7617f835d26b14db69ae865902ea13ac480918b0a72047429e8453080e16ec9b1536ba4d21ee29b4c71b0dc94d5e179817526ad4d9e352876309723cfa9b2c40b07a94d8e95f836b09d607f29b0c547089e14da9afc4b10a99485625991db08d1135626a9214a30f0e3c3b182b7125944be0ba918688eb44bc23a535d81424d6e35285c10bea1a125b5d31b02ea2daa9acc763056e09d29abd019069e401a9aac4c508e94d4e3be93518d7e3f929a7c6a517e54d369938538a2eb45d407580c505dd4d2e06282b723394d2625c854ca33b1aa48ce534781fe04ea3cfc79f0ab54d1607481e72687030c27253418bee0dbc3b1533f80c223ca3cfc77f0f3d451e1b5914706cd4cf60598552a6370dfc98d533b8962118a99cc4bd0a7a156a99bc1f126194cd629e869ea66707241d15331858a1af2997c5ef002e025c1fa9236a65b12ac995c44f091545f603c807f015602e48be532980c21f7200cc07b00324c92984c5bb06c94bf6074903ca5f704e419452e58ad6085c2c5523b898e13245c950e78a262e525b5c65906fe4c0c3b184b90a9a02d497240a18b7a028223cc4b109664a12050c11f25f64bf423c932b09d6462c48081750a8e152429e853925c24ca40868115023a439c231802b257e193c98480a106de4cb45f88b6b0cd21ebc3bf855b098e2fba5b5cba3138648ec5b5532d976a2f645b7923b13914cae23c8bc8a65304542c28bd9177e14544e952cba59613f2993c4b10aa54c5e98b89c10a2a2e5298bc51f0a22271297dc11f08f22fca2c2c5851392146c5da52f5876a09441db45858a42144c4e24479a5f611e42c284eb120205d42a392f50a71161623c92fb0b0a355408a847907da4c5c4fa8d6ea64b0d9c1b4807d0b754c8e4dd8515166d4c8603d807d06d14c7e25c8ffc8b0b1a942c2531d944a145469349f58a42144c28e89f4a62714ac70d52eb815602d40f39188a45316ec0168171257d283e507851b0a4632ba507c9f70a2e283a62fc1b920d516ee17f8301005911e697d92fd24524c4c275918b120205d42a3854909fa14f429c850f021a045408e844921ce118c01592bf0c9e4c24050836f25c616ec23c83070e421dfc62f92eb0ab511e6183871f0e361d7c39a839f037207240c88081140e4bac23c40a1a0620da405880a103ce064298dc36906ce01f43279308a4c3)) (q (ReplayFast.packedGroup 6 0x1dce3b987e08f7b198429e87bd114614f43de890f02561f8a3dec64d221d1dc63b8891e8ee714848cd44a18a7a02141df864d094224dc3b98ed90f7a0d4c3fd47bd8a2619a43d786e7029a0704887881e8ee7247c250c085077e19343b8806111c2128428785210aaa1b0c3f080bf015a01641a985c309ca3c32250c6611142197c48a86a90a7a0e64334917f0f5a1e941b787770e4a1a8418f85f7094216422a2c5bf1225128611881a3094215141ba87310ee51dc604283bf0a26466c0f7450d9166131c44f450b817e02f42e5861e83df219404281ef112a0efc80485130cd21e9c3d687a50d7e1c94286850b0cc20c7c429476f8bee164a285c7690a26142c3928785083614fc33088530cbe21f43de858f0b7e170c43b88890af615f4316862b007203643b8450d8cc2214c02e850502561f54283c3531c2d07be1df808510ca144c28388950cbe1dbc42e8865077e021428988950cc2214c33487a50ed240943ea81ef017e02ec02d85271f1a15348a2840387ae1f9a0f7c66110a6197c43e88650a261ef402c805703de1dbc201885d0cd21e9428688eb1c963cdc2e1843f087622247998f21099e00cc43848eb82561f541a98e1c8a1b1da432f887d0b1e198442986930d2e142418b8e2483df198442988eb0d2e24440f7850c9223017409583170faa0d4c7d148eb80ba016479491fb02560d4c3ea43bf877e223c32c8894914b0f5c25e84468f9719643cac5c524450efe03083bf0cb2171447d43bf80c223d42e1891b114a0cec45a83530fee04ac042851500c223d43e583990c9a02fc05d805b00b201344bf88eb0cbe25ac3ca89431222153434b89471292100c4a78f391df208c41df852f087e16fc12a82591dae3cd44ae8eed1e0a06742678209208d253e02d80590b1e3bdc4ba843f0876408477a84c7120d252602e80591e4e3cac21f82591e4a18a478043bf80b2015c2c78f391c9a3cbc21f843b1e6a3c8c01983be928f017402d80591e323bc42c78f1492871aa429e893f86fe1a823cac65f0d52193405f80bd0c3e1a4c49887950a65244602c801b001e3cdc21f843b0b7e09547998eeb098e485c48384cb243123ae03088f5119316dc33248a580c223d42e1898900c223d448d864d00b2198435488b5114a1b0c29387f70d0a04ac8fc85f30bde485c77348a58cc222d432f896b12fe021405f80ad00ba016c02c890709ca131c7d98f7d1e1a0c5c2c78fa50d2a3efa407c4c70b8625fa3f3c3ed1b7a21da3e3c1d90dcb0d4c0b54085810a2442188c5272809033e329864b065d021604288a509c2253a042c08524a2252409587e7019e0c42371d1f50f4d0c46188808502561f9c02d805704be0afc928894900ba015c030866b11d61eb42e185bf0d7e251c49f8dbd0c620f5c25e8527088d0c4692889490406018433588eb0f4e16fc3c2857d127d0036018800d21b5053e06980d7029d021637289430622100c407858f0dc649444a480850a1e19a43d686bf0f4e1e143d2806111d61f1c2e185bf128e24fc2be8dbd0c5a18ac01c80d910e31c940308771863a1da402c80570a1237fc3648db28dcb01842db88ea8dc7229492880851292143c33487a70e363b6419b830710e10c469288949010a143c33487a50ed2142a042d2511292017402c80851e4e146c3f3805900ba3c2c1a6887124a21ae44a44085a4a2252476c8085019f0d3435c8870810b3b64030880f24a2252402c80570fce146c72480851dc6033c3718347062223247748feb037600c43d280630ed21b143b885090942150a371d25112921f9c28d86e2810b01643f380bb015a079c1d281e107320d1c1d58f1710e23c0c153817f0372063c0a68e9f0dca02148da4ed980b23762407c05b00b23bbc4078341069a2294438879d063d203e02c805b24a225243f3851b1dde016c02c87e7017602b4a068871068e047c46481e7101e06fc76c540da4a2466c4a452518b8a4942a05c6a70df5502627b8656a80f43fc13792b8a1ff179c87f540587da451298cc6a9263144b604d90dea10317cc84040cd8bde44b2044c0cd0111470e2f291c29e7f1a9479f415381e6054a904c051241104c602881308f23163c3c880da85a30b8416880c69e7f196434d82bd1e7d500e01e806ca8031b6439985fea7ff449c3cc53fd8bee18aa9fdc0e90f354fe613383689a6f1a7415b8d3706d204040be5109a21219aa886c60922194fde2278532a7eb0ecc9f9c2b122dd4fc61c38385018d44960479124a7df01e403f8490a7db01ec03f8538a17f44f4868848a848f0cb41238332826704cc197401980f601f405a80b7217e00629f5c56b042e08ec17d8200a7d3194c325832ca7cf08ec10053e5816a154a9f1c11525d54f86016817126494f7e1789160a6474c8c5a753dd80f601f41b553d580fe4f529edc1b706cd409e86b853682e705cc81353d98aa614da9ebc2ad056217620d6c1ad027104de0d680fb026d4f561e2802ca7a70b8c14d53d187a2118286cc32f21b20caa97dc11325f54f3e229848a9dfb13cc0b98efd279b4cec29c4efd8a6614d423181732009283e33193c90cad27d64fa8a0e84f33ba477e82791e0503fe19780ff0cad4f2e17a82f700594f2617d82fd00594f1e0e493c58986158a9e1c09b091d4f0632a832aa77f13147ee53bd9f4e3e5c1cd8f58a777) (ReplayFast.packedGroup 6 0x3fa427e472d85b63742393c45f0a651c5e19e81d907611b2619a90ca8cdb012c9ea462189024502284c36900fa1a142f285f32061141e138826701410d76027905484f3174c31041ef84b237420dec5670bb1049e30085d881a30afc9cc40bd8a521eaa006c00d10ca02f448d8773010902f6336800d851207bc042805d00b2003409380bd080e1a943d5853d0d3e1a6c068850701a2101c03080850fce15640de812b0b8a1f720dec059241a3cc2068c0bb015a487a05ec00d024e0c54030828903de021402c80d1017a48843ee8feb02561e94787917f0ed20d6c1b786a906b902f604280d1017a0214006812b0fee03448cd81bc81b73dfc18b8fa681a3144c28a87f6817b049c006831500c20a2405f80bd00ba016c02c80571e4e392477b8f0f06b60e6435482550b6e170c12c8ee91e0600c40f5829d01a2018c36286cb20ae1c5c06d82cb1e7209e430f85cd0d0906f6093800d062a0a240f7808500b240243ea851502563c3c2e2888f06b63fac3d287690379049e0068289024e142409586a503de101c29e869f06de0214030831d0e4e1cdc29293030f7222f2284c0610a4a1f72093c50f024e1f548cd87f686bb1a7c29e8508824f0034144812706ba223c0428feb0f4a1da40f781bd837a4c0a2e5c36f26690d76144800d024e1aa4295835d0d0a172c2df92170bce25d22e5c5bf236e25722abc53d0ab90d760068289024e1aa4095850f03de02147f5917f0f4a0dbc3b4869f037b14f481241278256143c18a8061010a02ec056805b00b2015c0f3835b1db6390c77784fb039206f40e38f0911ae00cc8bf82a706ea1b24396400d80c20a2404280bb015a016c02c80570aae14f4203835d03ce172c28787cd0f96214c3df835b113622d48f681c91fd613ec76d8e4f1e921dc47448f53024e00323e5c4e10511172e3e5851509c20d6c44d81c91eb10d762ab853d080e02ec05f854d00c20a2404286a906ba203c44e87d9116a14547f587af0efe13ac36187fe86bb0a241ae880f0fb10d7605d80bf0aae153429e840709d6143c14486a903de021440788b506fe1a147f5869d0f5e1dfc81f887d100a0d742e5939e901f0cec8f147ff913e22243424557851207bc98182890f9a02142ab81c909c2226a2abc557015a02ec0f382890f9a1ffc030880f0a0a47b443884e106b521c62929202901f02b405d81e700b2375a3ffc1ef2606021428a80bb015a006c00781e702461f9c0e4890111851f9e02e80591dc614147b247cd8f960a222abc2890aae1f2e27087d88aaf101c144855709c222d22abc557010a14548cd400d877a00322abc4e110a50a2644a82892436155a3dec56d21fd19b6030920a8aaf0a244c4852524450a2605f80bb0aa6006c00788950512155c0918901126d155e48f855706b2466c4c44557810a017402c85130a2a26243fd840702c2141e28084ff0aae3b82144c91f03de021402c80570512144c28a89890ff6370c08a81e902d50a2648f80bf0176154c336805d00b23c447e085031f6d07be04282890a0e19640f781150ff6145448f41ef83de07a428382890a1e016402b801b001e048c1ac816a8a0f0a243de828903de02143e585070e051f2e44781ef010a0a24287864d00ba01643e581e91236144447a86c3120e0c1c40787210efe157c28084ff1dc11f2e14485079236021428a81150fed0a260f780bb015a0a243e584070f9a1f9c283887103c9141e20380850a0e198445a805b0ffe21c438148578c9e193442b48718c9e1934498885782ea43bc88747ff8aba1dec3c1876d0e7a14241cf83171bd51f9e14487cb080e26223e6c2890f96101c48d47cb85121f2c48d8659123d1f2e0f782890a0e021405d80ad00b21f2c4c48661116a1f343fb81e706b64e0a3e6c7cb051202140f780590f9a14143f381150e0607a477147e78a4e48823e6c1ef05124884042805d0a4e045438181e91ec91e462828dd88cdb017402c8fb50a0a3c3a283c8d70cb2236a144c1ef0a0e466c144853d010a193433687a70dd621ac88787ff22f649d23c3c34106511dc63d8873d0f5e1dfc0e5856101b20e8a144c0850cd21ebc3bf8771193a0a248cd81150ffd1dc60f78507a336215a200cf11240239e2144c28923362192144c1ef015a02ec0f38085017e017402d805900ae0a24331866112de236c2a988950f9a1fec0e480611dca3d347b38e590e9a049c20080d1001a3a22144c28903de02b405d81e70cce021405f835b0a0e236c2a987fb03923d6a283c1ef0cce0d6c327801b001e048c70e8697270d0efe25181eb0f210a260f780bb010a199c05f854d051219841ad8e1c8513236c96287fa83df1dc435486850d52141c34b8085077e1ef433487af0efe07bc05d80bf0a9a21c42ae81b9076e0ed414485e70bc21e1c3f34289810a193c05e801d06ca09d41449155076d22262ad84c711661784457487d8be617b444f8837116521c6327864d273e14bc80b47bd810a144c43845078d52197c05d801b24c20dfc88f86a1111205f405f80bd0d0a173430f84a18dba02820f7c1ef077e12843b8887d0a0a141c3de48898d52193429986850b5e3db2283c05d0a0d21f68cd887180c2238432680bf015a017402b850f0d8621c48d3844690e3018447083d707da36f4489481f8a2614843f047bd8f7a1f9e007801b0245)))) (q (q (q (ReplayFast.packedGroup 6 0x89e88a822724314f9607a817ca4db010493653db81ba1bca9b4c14d26d20c1a9ecc3cf08294f0e3ae87812391329665292ed19ed3bd677a8bb4a3bf177414c84b323bd11d6261847527894f060ba9171032124662f28918a73315d48fd4f959cd63e542158f90a26b059489a47118e2215f29c1c5e704de0a629b3c4c70c554d7e300869ca16b181485a5341837e442a99ac66f029a1b9c3d7532784363892968c5f3053541a617886c9066a41a41d952c58052005c09152a18d060eca94cc1b126bd4a36326865506590b8e17183b2a4eb3a0c2158e86a4a315b42b385c68e8f1ab43a39298a447070c6fb43c98bc221cc1e485d6a35326848d4521f85f2483290cc5f10b15483e2fb81bca41b443c9cf8e41264d482e0db8552a40f179c13785dca407470c1f09201805a15d413991fb88ae431a8f1c09d016203848108274a39717942f980a0a19b1a0c827c48b09221be6070809c8d97069407a90cc8d8b17cc9e1432b8ca6192c19542338c36188c25985dc80cb01e404b93e0809f11442f290e0800b16748b64003809e1cfc833835d000a1b14380800300ca04ac119462588fe138a108c4250c4900c60f580310c4a084437c86ca846f08dc018904ea37f159c2c5440581d610123cdc69b0c96175a202c2b10f3504c60988404a373005c0365163883a42da21ac4351529034e069835ca09f413c0314fcd8f6a458a004c00904651896069806288c70adc25985d30c4a1ad423186a700561b7413a45958b361652745c6610d4e0e3434e860125853a0e7458e83084a3f32745c41d08423a2a8d4cf59028f393c0a38eda920b241473851a782f23e628cfc36b035e0d928c0c2df22ab080c6e851418aa24154063513581ca500a877c08322cd438e03f807d2159436e2638562a17b01fc03e807b06da195429c50a58bde429285cc07900fa4602852c3f127dd415e1d29320a0ab02e405a807f00f64f62825c07900fa1a0c14c503184060a4a808c08308f93ede85c85da9ea33d440a18f069f4b02e405a918b0a993df62f7917d07d24fba7bdc07d00f642f27bac07d00f60e349504f73817202dc03f807d233d3d9e05c93e49eb701f403d91349e9b17b489d4f399dc619fc76d42af850e0abc1b581af018d3cde8e583e709da48da79acf3304d64c22799c02d02f64c92797c3e108a6437a795c567005209bc18090ff215e0dac259817b08c13ca603e807f215d3c962f883f720953c8e1378dd10532037c04f4f218ad608640664f1986c6195a78bc21b05293c1615e85d89e0712cc8524f019462131c5054ef9845a164a77acbbd09922e5211bc1eb046d3bc68df847c9ddb05d493c4d5585a23552775c48101c2129c2714ee984de455a3a3c24b07651d063a38740891312248714ee593a6082451d4ed98cc60cca514c347252127660d581a524c11f961bf9367244a1d8c35487e48fd30d8c40c87a08fcb4fd498c4309945a18342c685ad145216c451783090b6a28c43f287bd13691f963f287e9231a272419b834713b2279c162866b0f5a1ec435f873d0b063f94316839d032e035c24e837128013b5e162934086130c242da8a3086133b5c4e48309145a18342b685d90b6228bc76c900d13cd3b66130866b0f4e1c241379007136a080c13e4ed7945a18342b683090bb216b4514918d04de26d207fc32b065e06cc07f81389da71aa41c190f49d930dfc1d947eb871a49da370c2c50c5a0e742fb91a886130c242f28a2c86130c242758a1a8b6709ac1b543098b5a28a43f58085061216d451886e107be0fbc2d989c92796043c96845b387ae483c2d946e18b6a28c418483d71d9227244fa85ad14521b8410485b38b6626d2370c5ad14521b842c04ec98612197c08787eb010a01241798e509cbb39742138f748def005437b43098cbe1fac0428309002a00ac2b885bb0cad0c2632f85ad0b620c242d9c5e714590c2627e850f145226d42fa856d0cae3b2408f811d139208ac10483090e461ec476985b30cd228c2769ca05145e27dc26f83db098a3dca764c9b50a1e2814517899d01063b4c518852513ee137c1ed84c51d923b5602080a49da707fc10482f313913b461018ff29cf3038c0f04e59898a18c2726c3f109f9392e25c93f292af115c4ab4e4183624f6a02ac04f00a20154723401d8056008c00e8015261138e602484fc8f8b4a341b541018bce09bc1b483650ca604043e285dc9c4b0cdc8654dff80fa0adc9fd44a38c9a4f02005c4a30015032e06580628db3065c06b86d89b67186c30f84b90d3d2a562548416951b1aa49f8869e93534ffc31849a1a40e05240a18f0e92df25bc0a481431e0525be72081451cd9253e0138122929300941fc494781f2048a1e4c3c907f1250e2c487e6926f065c768491f9c723b542138ed282af03cc0ab4911810626ea45ec0131179243e0da813c91d701d40398ea0917b00a41fc4087806a021a459cf7b062e3e8a44fcac113420724546429185220a1c10041ad81f606b244dc03d2021225609e813b015e004c0364889895e0f2c20c487d90fa32344f881c1152921f643e8ac9037e28ca43ec1c9038626a2438c3c52675214e252849d0ab506f62f181bc901f0d4c94847ff88ae14e23f3c04b04551f5617986568f9b194429a853907a64cea3e5c5e522991efe26283db0ee718ac8dc857a8ee3) (ReplayFast.packedGroup 6 0x205680190a7091d1c062eb85dd096e205236fc52f25310c9e0918049228904be014813b064a0c9c1e740098dbe1c04004812e890701141e2848307f11896253862496d714bc80041cf828a073a589c64d1f7520b64168e83084e108c20f8e80905b20b4589842d08523a12589cfc9085e39fa416c82d1f951f0e3e18fb295db192c32993d8951f1ab4a0a4a6f94de07040e48a8e94df48bc4f549cf8a4211d6274903e85cb4e2c3bc40c997e62f540648b8b08ea2fc44e78bbb0a2641ac29e887f17de1a9c5e4890322120dbc172869e939f03245c58bd50386273c5374885858617ec316473b83861cea43fcbbb08ea2fc45ea85130cd21e9c3d786eb0efe22145378aed10fe2eaa576c47517e22f5428986690f4e1bac3d7877f110a29bc23a8bf10cd21ebc3bf8bd501922e2c5768563139f072408a89ce95db2f5425e84c917360f9c7a8488597aa11d45f8851301922e2c64e853d179245ec73e487f88ea2fc45ea85130cd21ebc3bf84c70ab62f243aac53d1201164e3aa8fe088eb4d3c43f8bab0b262f540648b8b0b822fbc26385c51736137c5e48e2f0a52273c0e48df503c611d405086850be22f7a23ac3db08ea1124897487f90fe220e7f680a091034d4c2b1487f819221fc0f18a6f1102220c5cd852516261a02441c5c117de03245c58bd514de070c2c984c90ac61df435f8fed1cf5220633f80c917162f542c9922290ff14a45f983590f551db62948b6a8b272eec5f98bd50a2a273c1ac8e1281932fcc5dd8bd511022214354859317e2196443f87e526060cfc1ab853d16ea273c064902517561db43bd8685207e472c53740c98b262fc40648dc3139d03265ea80c917de131c43f855b0efa1afc3bd876d17764d9c2fb8941204a2dd243fc59317e219645dd8bd50a1e145489f89ce8b272f242c9852d8caa1934981852d202d164e43f8bbb17aa144c0648bef0cd21eb43d786bf0efe156c29e93fd0b2521fe5dd8bd50a26032433487af0efe21fc441855d0a7a24fe7b685329107273c0dc8353263121fe0648bef17aa131c5d584c9173612f41f3887f03823d44537487f97aa2eec28986690f5e1dfc2ae882f0a7a46145ba484386765042417c12b26691dde0958f308b271aa449f44a185ce076c1dc41838be60d8c92685ba819320bc5f985c117e22eec5ea84a114de1abc43f88831102221462f918510862dd45f386690f4e1eb43d787770efe419429f854117923d742b180c90dba2bb2064c6eb0d5e189c1bf92610d4205b40bc85f7221a060c94a85930192020c11884d29ebb2f542508a6f037207047ae506597aa17045f886690f5e1dfc2508a6f0aba40fc0dc8f5da6f6273a62fc5c117e22f5444088850a7a1abc5e485490a8e0dfc16c8c5f076d128635784a09ea3132c0504e7b9fca2bb2709cbd50a1e144c3d58bf0963b14948a44b19835641f258bc67f1e192c4e32c8bf295ff0f7c27e4af58cc24b8417c838d23dd2b868b4866a8acb159406649af8a364e4a417cbbb0b822fc428b9292905b49d47e8482b8be20b6c92b42e38d5e0b8a414c2b91fc60d923cecf511cdd1dbe7ae8f13028639ea2c8c5ef08a60f8c24842ed88ae1a0c2ee85db0ca21a3429941af8a9214dc29981af0c9a1a8a132c0c70a8e184c117c5370a66193432886a306c2177a0acc5dd0bae0adc311414b80ea0992098c0e703cd04b6a0b8ae10f3a056457a85b5163216f458b85c1163a505c5708829105a04b418f831d04620dbc0988aff06e60c1c8db8b210e3e1c64390820d244a1d8c3ba87770d7e1da4373853d0bee15ec2c8862d0c560b241cd849901a6419c0a59065135e42dc1ac82ed0f5504c6417882b06aa1f94590412d82b22bd4a0b876f026204b457f837f164104b62da8b19062e16f458b85c1163a2b84414882d060e46dc38f871b041a1dd43bb86bf0e6a15ec1cf839d164203540ca812d0bee163c9428b130b6a04ac85889af06b2385a096c22f046204b2098c15915ea16d458c822f04620c5c2de8b170b822c74a0b8ae1105220b47098aff060e46dc38f871b041a1dd43bb86bf0e6a15ec1cf839d164203540ca87630bee04b62c8862b077a126490486b7025a04c2709c3551c251dbe0ac8af50b6a2c64a0b8ae106360dbc1838b210e3e1d8c3bb876e9df304ac9b44eef84e608020accb2120e2505c57081590b6a197407c8b19060e0d0c38f8777071a1d8c77785f71df20ca20acc3450f56056483882f90cba4c0432b50718cba194c838834516421eac0ac92fea0e30d0c838838d164141c6329865d065a03cc5908eefa0e24892730cf491dde050c730541b84be0ae615c8242a83306bc1cb54179626505c0a090cb15ea423c095834f1bb1432e19c90caa82f26bc1a89006a82b0d2c189864f0d01370e32c8dc2a8270dfca08ce4b260550360ee940ca37f178c8df4ec98d523b229ffd3ff0c55503e10491b4a15b47ec32887fe9ee3337c665851319693dae84890ac9dcf3dac7b883171dcd503617383b8a80b10fc26f54018a36238231ec143028a38da31ac63d0c6a1a128f1d2c50aee40a400a81228517159c8fd85ef237e470c0f880430516478a725c6a9076a0ecc725869c9e373a6478d53fb879e10429fac0dd01454fce1a48312a327197c34f4211842212648c953f1808206429efc34f229d4e2617893df2711)) (q (ReplayFast.packedGroup 6 0x1fb2281c5bf00c6140a3e8c04d00b2015c162896f0b05140e02688090002244c28d8085001a072419b882f114d083e03180610b8616e4476406380c619ac3d3878500c215ec1eb85030b86083a281d1451255083e8a288e480c70134000866b0f4e1e142bc86670b1a202402e80570c4e15f42bd820300720f5c412835b0606140c15f82c9058a171c22384bd27fe018c43b87d11ba21fc2031c5f700c2016c44e80630d8e1acc1078e08913b016c02b8e8f1cd121de2908084909b179c34245038c4e15e4333858d0a06171a412c6270af2199c2c685c7009a19ac3d387850afa080c28182bf058a13844268dd112f520260008061101220941ac88f48bf717ec2e3486b80c217ee47d85fb11e120960008809069a1ae480448138a2641aa404c5bf00020d341ac85271012223c4ae83070e3e1dd42bd893107ae4512404c66b0f4e1e1438d830710ee15ec1eb914510d51f6e2bd89548f2b026c968450380ba015c6de88a5135110062db881283d30dbc83d41478436097a068d1450fc50006068800d023e1e540a380d10fee02143f091130f5e1dfc289804d0f9e070c0008c9c81a3034405d80ad00b2015c293816b022a0792000c147009a017402d805900ae07a476d8f551e92393c000874c828f051c0a0800c81b7036c7874147828202ec05681e70f2a013405f80bb00b6016402b91ed023e02140e48edb028e246c0958505116a100419491eb0d2e154a0a3c059010a072476d80572352143c8f6805b1cc222cc3ed86690f5e1dfc45088050a0a40fa068c795009a016c02c805700c2488428180d1023e04644049329037e398476d8147104a2274459c3172215034602690090a061e549108061010a22cc8f9921101a122ce030805d00b2015c0b581150a1e202447081c320d63b6c2828f54904b016c02c87dba35a0ca2281c50307ae1e5403087db09d623923edc0bb015a1f6a281c04d0f2a488402d80590a060ca41b7882503724422412c05900ae20940b584fb022a02147a981c31011209602c8057265246a427d87c180b2015c48245039c2a13ec28140d18cd21e9c38d805b00ae0c14068874c8a070184470889d009a016402b850306de1f040959329023205ac8e090088f831e54910805925923c3a281c06111c201646ec87c100ba016c45983170a063dfa3e0c0590f823c1c2818fa68fb74b2c0f247c180ba016c02c87c08f2b1f6c3ca48078cb61a023edc7ab0fb614a400647db8b8201342e2933f00c216f44769007040615f43c68723060a402410d8ed727411f064598f148e7f38ec2108ee08deb14ac8d4404d91aa1cfc90e85c511ae19ac3d7877f009a143c04286f50fb6003481f88068e7f48743e0921d0b8a235c026805d00ae1cfa3e0c5bf11951cfe6de83d7088e12f404288c10a26407237ac5272439013690e804d0b8a235a026d21d009a233a2fdc05d00b615b430691f6809b021494b929911a217ec25285f70cd61ebc3bf853d25fe05044608541118601340e6c9190ca2448a026c66b0f5e1dfc3d3875b11b61f04056804d001e22fc86d84c71352035415f873f0dea07340bf809f045e4a4c22492d710494bfe29e87db001a230c2759123117e436c0e08807823e201a964c51301094a6633587ad0d7e14f40429367117e230c275912311a1233e2db88cea52f144c46048d591aa170c90e521383b6484a94ac65509e640b6139836a9f87179c137912b06d2194c17c81b70d0a1ecc87f4f9789d6040a7aec37f2642504a79dc35328193cb626b84dd22813c6e487904924491db632e876c9dbb0e3444d4ecf80f640b2754c07100ee3aa274dc65709e713cc278802c9d333f0c3148f969c073a6478d8e9b08e63cb26dfcf5d02b1314690384b321fd00c67178e091b7e380c2628030953b14ac959493798a22a740e18cc6833b179c2ba826d0bb1066e0ce819b032a067c79d419d926e064c0ce8edc926f24dc767529384de1eda420c07d108149d605780c309cd495e2b9857518bd49368109339224548be1bf8364a413240c88851698ae6117c2ef51638172117429b85391ffe19442ef513f81d6139a89ac9f5199214544ff4e4b8d5247c219ad18507060cd47254fc79f8e061a894c26f037944364fa8a171966147c6984ddd891e377424550b7813617cc91b50a784da15d49f350719c9a194406650318a4e45220f6c71b0b95052e0f6814a8e2b131c31846fd810240c2044c0890e2a1bf24a4c60d21c11ee600889488b971de439a81c90f72172c2ae50658ace195a800c3e9237d3f2e25984609f9301e41494fbb8042048a7aec61121c13d46109821d00593cf621f848a9dfb2f4453681c3170d3b4e12f8fe305253a160e191089d0729bc6438ac3037e28b2740ca2f13da070c4d24e7f9b163cf456c4e7b932a2a0c0e48a989c2705b48944d37994a3862677c4c9098a33ba62fc109022e00b2441d04311052fc61bf932097df06ac0f34bab804e2eaa1c2c0c107092f9e35786dc893312648b1489b8d4e4d7a0aac1551135188619d8ed2819700bc06545af894e188213cc4b304f1142e2d7850a824f17840934019804a00625efc5ed27a52f560c793da8883110489a48eb80e223aa244c0e109112eee1c78d3681df01440774bab80263bf21c2c38526952e6e9c0931c8033004400c4b8b8a924a5a5bac2fb2591) (ReplayFast.packedGroup 6 0x14ac09e9135028d058e66292d320d5051e4fd812b1bc1032e981864d127d02fe26f8e2e81771aa41bf91930d42447c34285cd197644447b685eb08c502b630691ce810b18342e34061921e457473e405d858a0e7439c86bf25a9016e0f6830680b31b042b1405784d6026c00f83c707a2437a00fc0011fcd006e0008929221e09ac279400f87c213f2006c0010bce4a4c13792070bb6194c8cf84048003006c2e2801b0002003c1a5800d200d003e02e800d0002016c02b805904be0b6c030900927424a0c476400d8002006c1aa801b0b8a000400d86ad001a1a0432684fd0b121eac00f800f07f21f2c4bd400d80020034042801b017602b4292811f03c2018498c88fa801b0034042c0010036101c29e811905120dfc912405d8b7a006a02cc01b00020d2c1ab800c805f18c41049372803702fc006811f017e0034000801b005e094c364402f817e003c0008347015a006c16d809d00ba016402b8061010a1fdc422881b123622d4910812b1e16390c74b802f0196020c36389070db60f9c7848113877a0f72042c0bf010a21dc96487e0810b02fc00083470cd21eb43d786bf0dce1dfc08987d9100a228405d80ad00b202140f0903f0f2247b2089c061017e00041a3801b05d20afc02e805b02261fd49948e1b09f616fc3f68e171c0a385431681ff077a0efa089c061017e003c0008347015a006c16d809d0176016c02c8057010a078427191a91cc247b427d87c1077a044c0e08edb1d6205442b1812b005e0842089c01b00020ba415f88170c5a163c20040d18a3620ba05fc01b0002096416d80d10226006c00082db010a02fc28e85130232219441a88e1231a1512089c00f015a02740a0800100b6016402b811905124c641bf81631f4e3dfc73b8f0f07823b1a068c01b04b2000408981d926320a2205fc0bf01a2143491040bf817e034600d825304b2401c02c801b04b2016c00080570dca0e9c19488b504a60b6c9108ee70b7e485a05fc0010586262200dc147003610fc8ff401b8002016402b801b0f8e0344006401b81a2051c00080bf015a016c02b801b04be0a2435491ff0b8613948fc868481a300041a38147017602b48ff843f0872046408f81e101a1051e201850b0a06000402e805b00ae02140a3844707ae0d1c2df85c304be080c1f38119103e016402b86690f4e1ebc3c2877f0b0225643f688ff1342436a0a3c5030876140c293850f0a06015c04280010806142c05d80ad00b6003c1a381470b7e170c12f811f0406078404e83b90d061aa424987fb0cd213848f387a7098e1e142be88fe8807142c28186f50a1a017402b8403088d1bd635c850a8bf7080c8da450d8a4e0032285c50b0bf6257428682030fa2485a2fdc5bf0a05143628591b7111d142e00083471d92262200dc0010036003c8c745038002140c1a983470019140e910808500b6015c03088e104be144c10184e31d122172271c0bb015a016402b811f0232078437a87dc89c3080c11181ff12b10b0e1a481632631034602c805723520342141c129034645fa11bd1430141083e2f385d883bf10847b141478002016c02b82db028d018e0418282809b04ac3b5400b8f021bb2001c2f3245d0006000811f10120032000c00b00c60214404800d0a4a02ec05681df0002016419b8003116a1fdc48d8703006304ac6eb4003800600c434240038002002c287804d010a19a43d786e71012003419b80bb015a077c107800310161f3c09581c90299000e005850f009a021433487af0efe1e9c375806121da070c64e910b0e9a158c1b9837101b2126c02e805b00b2015c6f58df31bae000c6da420f809a19a43d7877f100a070c64e853d1176158c45186a709d6143489188ae8063002c018864d0ca21954a0440318d060004005850f009a021433487b10e7a1ebc3bf8809001a0cdc018820f100a1f640df8c9d073e14f445d836f11461a842858532841f1a0c005850f009a021433487af0efe00c4404820f0f9e070c64e910b0a7a0dbc3f185330a161a843fd420f809a002c04281c90a1e19a43d786e7017602b440481df00b605344598dea80c7002c0318001069e08da031c0011012002c031820f06b508de404852a841f018427088fa80c719fc00040318b6e21aa005c061017e02b40188063001623bc27184e7041d002e026800100c200c403185031012171412a85b70fde25ac10784bd122a3fac28d89a90f5a1ebc16182c90d7e1dfc315800b0bf61d12005c05d00b2015c0058e870a0a3922005c05d00b601640058f891e4e3ddc09582368017016c02c800b0a0a3bda3a2c05d00b6015c7468f8d00163f522fdc4bd10121fbc026853d010a07242b0450391e616dc4b444e38b6a16dc47a420f80c200c410785ad0b7e23ba107c05d00ae083c22383d70cd61e9c3c280310b6e1f6a107c66700c601842fd4063806201842d885c311dd00c6031803110120004026805d00b2015c10785030fee25742e1825912fe1fc4422874509c51fc601885030002095412c87d19ba225d2281c5c5041d138e3e8896f0e921cd425e8785222e111a107c03110120004910834f0019018e01885bf0b7a4882018c063041e40cc281800100c223b44049329017e02b412c825520e2138ca00806111da41c446f866b0f621cf440493290fa2016c02b80308a07018c40485030b7e))) (q (q (ReplayFast.packedGroup 6 0x20c0e0813e86db0db45318b93010606fc6e2436d860e1c6c2e58a991986329c04181bf027f08247e3404d8176017404283c103c6058c28786a5171619648c584eb078e195c09f802702f6043c93180f30a7214f419c912b0ace17543ff822b06da04b41b7838d009a0b0e4ef899513f227cc4fb89c1010608240e18fc6809b0b0c5fd8b7d009a311a161c3c916d22e54531812b05850f269b58caf009a303a19cc0bb189e27ec662805b019104fe05d81e30272048c1af89fb196204fc6eb812b18220e3419c93e8878f0c0417981228783000404281630a1e017432c86a5231613ac0ba811f120244bc086811d11064b8429e83c10cae16ec22f89fb196203240268c108783462c1af87cc82c7000402e84eb09fa01241e08175120244bc91f83c505fe058a1e0c05d09d613f402480850cb2462c05d83c1078e14e40bd832706be1f521e3c00109d613f48c583c508ae16ec83292b28783078c4fd8cb1198a04fc28a8df6810b00041e0808500ba462c275852b09fa01241e285bb078e05d44808163247d0f1e000805d231613ac042852b09fa01241e083c50b760a2405d81e31bee39ec09f84572566159c32b8661211e37841ee93a48783021402e918b09d602ec888939f0a72078c0bd852b051237dc19384fd05e6048409f835f0cae1a4c439891907923fda1afc001212104fe5378cc4810b046402e84eb078204fc29c800100ba462c08c83c124ae13ac09f83c70cae0d7c1b1889b0bbe42bc04243c780ba04fc88886930d1221cc8a18ff6827f000402e918b24ae045c275845708be317c2dd82730cae0d940938695027e06f40b392b28783032466b8cc519620ef6289919a82c70004992836b0d2e07f209fc16307220e341e0850f078e46643918401077a0e441c6805d24c604fc6ec8403060e2e521dec3bd06de466439e839f073a02ec29e86910d32387c49b86291c32407426f90431989100e70e91110a0a400c70b4401a1660c1c6ec8b69172a04ac08a89c0878f100470e8cb319ae0e441c6805d216637642828e17200608bc306916c87830e441c6805d1c360f046598401078e3872200ccdb19ae1a448218cc91952137c2638e188783058c35c83c0878f140427f8dd91c2e45748ec90030a750f0670d8b9f172a144c5cc43bd82c602ec5be83bd01760e345fd836f060e1c64392831d0d72314c3d5852927490ef60b180bb16fa0e345fd836f060e1c64392831d0d72314c1ac93a482c7017405d82f31eb6058c1de83c70782314a1e3c0bb077a0e345fd81631eb60bcc1b7805d0cd61e94392831d078e1a5434b93a5045e0d3422f810706ad0f1e1b780bb071a0ef45fd866b0f4a1c9418e8163078e401c1a693a4877b10041de82231fed0ef6200869500ba215c0b18697045e400c3269123077a199c05d9007069a41bc4fa852b03c6137c6f08e331c5637dc71785050ab232ba200c2f3077a199c0b1805d24a20efa1eec1c3037e27da1e3c0010cce3d6c179805d042a08849288e9a877b058c7ad82f300ba0ef41e0c659069e0c4c110810f05b10ef60b18cdb077a0afc1628b1f0bce09bc78b43bd82c6336c1de82f306de0e7439a87390f0a1afc66d805d19920efc2b38ccd0af618c41eb84bd098e408465443bf89d6195a1dec36f00ba193432588570d2a1a5c8918a9f21fe08bc6548b1f08920b141ce87350eb64b5c66443a78c1a1ef20b1c0bb189e33540b183a719ad058e1b780bb189e0174662811913f60ef40e4853d02c50ef67ad83bd073a0e7c16281bf16362a6c08dc11b00350ef639b87a91fd632c21d3c34f05e60c4c8a7825316360b14706435780024e3a16cc001042a4dfc2b98e9a80bb32ec02e8cbd028f17846dd4087913641ec327864b06ce1b7c2eb405d8176312404386a500ba32ec162884d162901760438cb70176312402e876306de0e7431387390d7e18c465280870d4a410c65d40878c4e017465b80bb189232ec47388e3197e051c33587a70f5a1ec438486bf0e7a494487f8b15058a3f942c1839d25da329426084cf032e070c15585e50da21764366826104fa021c13f405d800202ec6248cbb11d217dc30a86010c2632f416c8cbf06ae0dbc1c880c71976017458a85e704de0b7414a85bd1e2e080c65c91b7172d0b6616c8cba86af0d5c65d8601197a18542fb8cb7017631249b080af035606c41b4826f074e2c541779179058a37b40e18a96874f32ec1378b1525aa1e5c1798b97281e16f465c43579976180465e85f7244a051c65f42d98bee18040a38cbc858706fc6eb42b38cfe37da0a3c66b0f5a1afc05d8c4919762b8496a82bf162a179c1378dd11e2e080c81d8b968177051c0f68cbf197632dc05d853d0566193c3258693202e32b436f85130bae40742f285e119490ace0a381ed197e32ec05d837f0d521a7444d85f7097232f457082bf1ffa0eda0f6c00106fe4c841aa87e4828f02ec2a3814705660d540f642b380020dfc9908f5d1d924c64327916f04e248ba0f6c37f264202ec2a38549028e07b4354900d0bc6171c7fb8606851344d4886421184c2483a0f6c0010d520b6430085e111360edc159864b12321e4a0a3c0bb0a9214f466281ed19ae4b4c83581b9028e4c620f6c00119620dfc99087e506ae27ec28a833f13f632c4608813d025619fc6f0414799620d5419d83531822) (ReplayFast.packedGroup 6 0x143628690e091834b1499d48bf85f206c41b34333a3ca0cca45dc1c3010637123f4c37f0cc246143f48940810f18042f080868fd31fa48ab48b58dba08da459c52b1eb122be1b7844a914f070428a8ef8914b0d4c87a48a39b661a72450c65f10152276931832685b30b64961488f837e160a440c2cf05ba031a43bc657242a13d4245486b8cbe1834351486586fe1aa40ed81d30312498480b83690c9e206c34e447182de0b42237c1db03a63ff440d817506d111b6238886508de11b475f48659f5611cc76144719d8a3ee42388fac90bb1a7c98f869c908b115c8974843838e411a420c96f1e9d20d639b832e905f4acc8884349847a1d5a156c3550fc909961bf86a926064d2434e410786a6202a001c37f26420bcc0018f9906924fcc7649319050a011c0f882ad03aa077408386cb005a09d422f8264904b0dfc1a3881f1d924c648d382e703c11e8e17387a2903f0dfc7cc83470d964c62051c0df01450006000929490370004420481780023b3a279c00109e5202e0008f5c9013000492b480580023d423fdc00118bd1fde00091628e0300043804265800209923f2c0010fc91fd60009412830700040c142d780020b5a3f8c0011ed5089e00082268fdf000472247ed80024e223f1c0012169019600080648fc3000482f47dd80023f32336c0010cd90abe00082ae8fb700046aa47d980023cd23eac001141d1f460008f328f9f000488a47c7800245023d1c0010f451f060008a8c8ee300043b847b3800237fa3d4c00126110b4600082d08f2300049f041d1800207423c7c00127a91e0600090ba8ed7000491e474580024f2a39bc0012791135600084d48b7700042dd472780024c9238cc0011ca11c0e00091c68deb00048b746e58002459236dc00122d50b4e00082d28da3000487246cd80024172363c00120c1031e00080c6805b000401646c180023fa234cc6010d4e43fc13786530c9643141b586df0d351a2612986488c0f070c2c145cd85e60e4472092248b974b840d6832c8b4b0bcc1a6914e8b03080c7f7454586be43fa176c26f05d9143680185a68a1717cc80645018cc21402281c20321e1140600083831085133e2f9809b05310cd600086610669013632f860d260a2522005c00b0b72002c0268cd9198223f427584cf09ff1304271c3e109c30fcc09644cf809a002c6608cd90bc2133c27084e32566143c27f892d1742466c89d8cde89ff00040268cc109c64acc2878cd908be133c0bd800b0bc2333c47e827304de00b4590913b0242337c7fd8ba089c7013466084cf02ea3364270911102022c84005853d154205b465585e1223631542758ccf2276332c66f81c3255a1bb48358781224113860268cc102ea2a840058cd90bc2446c62a836f2276332c66f81c31ee2442a267c04d198213ac29c92b30a1e133c7cc8ba106d201340058cd9199e09bc5908ffb0b82337a267c04d1982336473e84eb0a72117490544c180021ffc0bc912308ae178481084dd1e5a42d413885da88eb00043ff817b2246115c2f083611ed6176c7ff84dd07930234247413984de4ae4903400b800201346608cd90792002c2f1856723ae23f409c847508be14bc9924475800213ac2f1856723ae100c08090af10e614e413982710fd212e40bd802d0c4616941f283d4880700040ba912f08be4c9209cc04d1982002c66c85e30ace475c1e488fd24c6058c17f827306c9002e0268cc109d6336447e8ccf0272115c89187ff225e05b40bd8aa108c60204005840300820d7a231c00124060fcc8e141398002013466083c919ba336447e8cab1996137c263813908c605d4897938708ba117c2dd907f27e1118e0268cab079233640808aa11642020c76a8dd282730f2426f804d1956337466584c71c42333c66084eb11f2498c29989011cfa38c422492b3154205e40d1850f0272337c0ff86690f4e1eb43d7875b0d7e1dfc87993670c62436c25282ab03861e3a005c04d198213ac231850f09fa0f5c0c2800b0af5118e0268cdf0cd21e9c3758184880b02948dd8043237d100e3ff8457218e24641388f190972196c31143c98002013466e8cd9198223f41e48ccb080a06dc27584071956137c20184c70ace118c27e804907ca16ec32b865b0aa642ac22e8872880f101c1b087fe8807013466084eb080a06dc66583c919ba336447e8cab09be131c23192b309fa44bc29c804907ae2a840b6817b06be456c2014463809a332c66c8cc10a52154c500845d225e2a8483e81c11be9101e2f2845723f6176c2b690aa880b013466583c919ba336466083391956137c2638e3109d639f4888926302f20d8409c92b30bc6159c0de8685229a4a943d94139809a14a465a9003027238a42828dde8807481c59044018386220219cd1230ca20ce21e4c04d1ee201341e48ba12336337a1e4c04d1996337c1e4853d023e2a8408c847514010f7625c8552879301346658cdd19b2330427591231956137c2638e2f078f046429543c181020984882436da2a61de219cc45723f60d8429b42c38386131c02c4163800213cc393802c827f1734350412d80020fe43ff817b240102ee1c692aa810b0d7c32b405d87ae474a026c0850d4a196489b805d010a196435280bb02c6143c27d83c103c60134090804700820ce48df91c3270604b4161836d16fa2a0c6258c4d188a)) (q (ReplayFast.packedGroup 6 0x143c627438185660e041a38a9b1b5d0e06467838106963514521908f271a30f2467c6ad0696233c54787ab0d02196c30d82530772236c364d00b23a90e0632e82f10d921ab41a590690702092449548cf919e0d2c54d48cf919e16f433a834b0d5a3d6c17990072032277c27b810f024205f432b81f50fde49ac129911116320ee2627c34b0d5a1a043268a8f09fa1a142c48f5b119e085447883e10be90d467898f0d0c523bfa159cc9b0b8a0acc6278c870a2231ba159c2b306a232b62948e1a85673a0c0f182b31bdd2d6e6698da716b632b46884a99a14a2a62291c5230a2e28424d1c4eb13460f1429c4ccfa2c21fbc3ea4aad8cc22ab2666c20305010aee15d869c998b42940668109022e1f3a164c2c90d6d0b361668119158932f638d8cba997316fc0054c1f898e4d9c86d88370c62214c150819920a5301e03e807905312ab6353869e94df32747098f8e85af0b5c32449fb8a26339247fd0a51e4223fc72649eb86d6467c9f2446780560b7c40285ed08cd268e27593cd1cf90b36556866b0f4e1e14166850f14de27ec4f58a3707da268a4f5c9eb0af52b1635c80c8955b0b34290851b1a5926664ce8513133129fe0e08b06874306fc56241bb86e606ec1d04a13a5e21daa4eec08313c1256608e8a988f1f132c3c786c4915b020c45648b189922c92456c4c508f9046e179811b21424e1a29fd08f135d0b364ac8cb9083619a43d8873d0f4e284c45888ad13ba307c65e8a7f268230c40df83a3053e1bac4e782cd0a7e15040e286d49443466c0644a13980e256665e895893234a244c849eb87ae268e8a28a2092b32564333835b03c63a0c6f74959942625644f58e8301a1256650986690f621cf43d386eb1d06268c1cf836f01a2256451649a381a2268a509c6690f4e1bac5568a1318de4d041b78f9902da3e3c6964cc38d4e1b7265cccb9197b19a43d3871b023e32ee18380c89313033485289889973199c29581e31d0637da562ca9103922b12113c10f0242089a65bc6670b8d267e4cf92411fae32121e6c415079a13f258ecb1d1e6d05de0108176952f42f454b48bf871622fa412c0031049006e8d2801a8237469408d44d3a316134a5f7c0e917dd2eae0148baa996301cc7544747a3be176219fc33f0e8d0abe03c82ae977703045dd4463a316118a3e8d0bd0fa132be2f38f22844f46c411347d9a6421f623d4d3210f51267e545899f03922afa4c8c99114d532b62628fe499572eb42c18ae2994f160c5794ac38e36169618280c886130c242d28ac298bf17cc0498e2698a7005c04c8049246d2b0e1848ac304360bcc7ad810f02420d243f786570cbe16c42f98685119e199c3584ac3861216b42d885b704360bcc7ad810f02420d243f786571fee2b0a626d19f2545311622c91109237197c48d43098b5a0c22561cac3001619a46cc87a727163452561cac30015246e3f7891a861304641844ac38a2e148c50c4309861216dc33389f50a5602841798ac32026080c6224ac390fa078c6fb43098cbe0c243fac3471eb61fd2184c5b7061129be28b93aa8613046462680a10cce14ac0f18df714de2b0c1844c4d823227d2370c7b10e7a1eb435f86e098970bd44784c498a3a148c1844c478ca64df42be46db87220e3c36d4c4583fe3662608c3470caa13bc2768356847b0dfc4514201847a08023f9cdfb0fe5303e2c18a5697f71a0c14a4b9f8fde0efa166d0ed05990806135820086930d243604b958d520dfc8c94b93976e144c5e84b7d8382158a5b4c51317790d26135834896430f9c2494b1f8d82048c57fc52715fe1fea58dcf99125a05bc28380c6962b05e439385370caa3902393c1790a7105de01480130f521c9c1338177018d2b0e56181bf190d2a6e98c8ec913b21b3a54cc10d0f9d2a5e2dd9386951b0bcc8038a8d28324062546c2f3200e43ec1b24a83818209d4531c37d125928562939144941f05b4881496b92d60a524fcc3e50059277e060837d274d091e0d68246934306f4857861308c1182e1c9860b281526562778217844a085c01649898ad215ac478497fa352289a09ac13507160ca24bdc1350651227e44f81bf038628aa4bac1c3278925ae938829689bb4cb42a944d789ba135c06349698166030c0f248efa05203e2269c52711de4512166c5210cd21ec439e87af0efe1e9c37581c9207e158c3a6839f093603640d1829f059a134c041818692bb0b7c6e84959a2f63e624aac9151bb9251e1ef876a927f0de497b415382a60ca249bd1e3128d24c69698cc492570cc4197491b8d82195a48ac0af2679244e80c80a11f2d119e135829487130e241c580c687d7119c1f58099246d23c609088f0920f23fc27e83e10ff523fe27687fa91fb154c0d88538811b123c299808d09e505ae864816a91f723ec6998521143123ee289938491d313ac47448f9a30a12e44a048f585f20de48f7927891e723cc697851b145d23ce2908513142923c6087802c91df0f7c3fd413385fa04ca30cc38d0bf9185e30c8617018d23b608e876a91d3011c84e48e7835a3b622e5c38d0b9523961bc833b24ed0b66330838d05b22bd2471c0f3065d2386360800e91bf115486648db9d323ef246bc45f240d235629081c121b52346101872c85070a0c82648cf85e60d1c8a748cb88be175a461c09b032118463078611018d) (q (ReplayFast.packedGroup 6 0xd433942399dde09cc11c8c4c806b0bcc7ad803501b60d3c12a824d021e04841af8eef0d824eea3bbc2c51bd900d62db80348dff0f7c47846f3a27a426c2eb46b38bce3c5a31ec81f148d167e31e8f4704f6210211ac0410df100d606d834f006a171a0f5c825134d00d606d825d006902967ad88f0806b036c1a7810b006a1ac44fb4035823e029406d8255021e137c12682590b1a0d3c08586b1069a0c0c7ad82f31ba2106409082cd06921fbc2ca852b0512195c3bb859f006a1bcc34280b1051e3132052c0db04aa093412c810b069e0d3408f8673021e137c2c683030ada3d6c17981210a560a240528eef0696331c2ca800b006b36ec4fe8d1103d608d437f86b3150600d48414a83950638da2e4c5750b9131f69eb82ee988f04843b84c4181062d524aad0d712a9304692284908b930d7c2e4807d1bc11cfe39f8ede963305d4278845f0a712a6e062923081b7047c06d4a8fa77241fa546c223237d174605880b30c45172630d835f0ba2172405b8b1893ef410c339440d88be0f5206dc11901b5102e1ea840b081a056246fc5b7001520be7ef89f6905307fc6b244e5838206fc64544978ca23dcc36040db81b6170c41490070442086c10a80db02160bcc0878f5b11e21b0400783df228a125c06080af01862a34272835f1822195c20685c50cc920a617984fb09ee043c08580db0a4a1ac480382151eb61a144788f5b0442088c10d810b0b6e10fc332865723b60d7c2fa8a8d091a02c404e48259462070c4f7481f988204ac6a547f59de6109c71f4673859a36ba32dc3e11535036e7ad865b0216036c166927301b6042c1799007151a08541118221021e23c406080c50d82125c339800f0aa620ba339c7f523b6114c2fa86850ce61ac23fac5532221036e06d865b85e6453a06dc0db0b82401c110821511e215cc36082f30cae16c4332439787c2237c34242b38566393a06dd007042a0884478857300521b0408582f30cae036c3cf80af122a058c24b40db805204ec2b986c103c61fd422f872702c624542a990d7096a03141ea839705de13ec8d4881f0cb620a406d8a8f0015036e9de80db13ad207e0f18289277a27c23fac0290276078c40f802902761fd240fca270cea46a23fac52b12fd1f0e06080af05dd125e0be9146883304dc8248366868f151c6bf410b82160d1c20c8857103d1066412810a868f1fd4085429d8832111a085c119053a43dc1a387c302160de42fe8c7d092e091497d4c13a2d242ac0b1415382a60ec2608c257088d2c662b98de1200a188a3e1c29d06f23d6c08790f70442086c10a83471bd6091458c45df88aa431a14ec0030b86047c14e43d38ae6177a187d34d0a690a767ad90f7042a000c60888f107be13f46098f5b21ee085447880031822149414e830f0cca195c2b98dae853b304c00185250cca143c0878f5b21ee08541a388f107be304418782230436088414e83bf07a614e429981790a7a435c3e18c46853b021414e4b19876224b424b8b1919aa058c13a4497892e0ec2623c223040619a43d387af0f0a1dfc6238ca91afa20dc6864ca98afa367263ec16f06fa3e62226c44d07a9304e2db80028ac313242b047c38916123434185f30bca1f0c82c4a839c263b323acc75902b1298e7988f1f1c911dde26f87768007047c00149fd9cda3e742128f9a8c7b3a7c31e8eb48eef27fc6598c130eee27de66d8ca9098e3322001c34700050a7614e81fd18fa298c9f246cba1820fe224bc6cb1f310a7617992bf15064f9211ac497046a0a747cf49f393fa27cc26389f6869713b4478400399a6000c706834a9bd749e41bc8c4b835a0ca21e1c5e509210d2e803834b09f63d6c625821511e20f0c6f5800a9c2710bc2128eca9bd7137c6daca8f1bd528262118e46878f282451784c514090d2e1a58f5b18220f1c27e434ba00e000c3e585b50232088410a82531eb61b041a584fd280a402c20b8dfa9453400c8b688728007401c0019395023228a46da86af1c2614ac14490c120161e4c005811903520784055821511e20f0c6f54db580064e5408c86af1c2614ac860900b0f2616c420b8db49c27170400142899c260a22504c4c309922822403c6ad100d384e4fa8a169c1b1abc8a14e099cca107c7314dff8f1233026fdc789001537ae7da8f5f1ced08ce11985d88b3b400c2ce88729bc317642ed807f06bd0d2e1a58dd78d5a0ee26ddce5f1ef210947bb4db5905a002a6bfc4590a750ace1598f569aab355473384231cc93556213842f1f0d335e66b8e689a2339a47c484251f15337e7c98f91084239aa66cd16d07a9334e12b900680070e64181822319a6000a66bcf8508423e2266ac0b101820782669c6670612171a142c285266d331e2cf83cf200a4fea627d41b07650e0626483808f8717d4963848c8f3f048403647898f861e7c3c48e74942f313c28f8511142d313e51885191a61312e60884fd07c2043c54dcc4b06ad2a3e5478e75084639ca547c4271c79290e858916d2509277e50b8d3103822ac2495c4c31a2d236e6bf8d2f07fe331a3cfd1e9083a39c21c0c79f0c610ace2158f5280070324159800307010cd607484e480070d1c001428d851a1a12001c5c512f2000c19a8dae8007000c2e28d47148a30fc467d08f27190d460958350800717140018dae8703046415983812492) (ReplayFast.packedGroup 6 0x840859327059a179c01a81ff0ada197c30685b70436092c286421b8042086c0859327059a179c0ff85ad217200d42d885b700160f1c189860d129215b432f829b1dd6120c02087450796169c127878881f303e401641ff83fe199c1dd849f0b8e008410d83c706260bdc17a810b264e0b342f390b911e20e2c32d84551e79127e010810b264e0b342f380350c021a9c16f863f0c910f1e010810b264e0b3410d81ee8777042c0109327059a086c1dd82f3225606349c143bb8042042c99382cd0436091e6578041270507fe010821b200e042c0109327059a2a342f390b904b21acc1368038827f0f1c4f940218042088c71280210446042c1668567151a3ca41799007049a3bbc01cc3e511e1008601085b1027e00e40108e8b048e0bc4803821520323d6c110816d0406042c08f81190d82170c0ff850f24664ea427e438b82422384478424782320eec1108215048e008401c82f1027e199c085849f023e125c7ad88f1021e078c35d85c30a561c9c1c582570dd11c9e62583668dd30cc44bf46bb8bc20f0c0b1845f0e4e180c2a9440d89e6103235bc38b234d127e12483ba845b08b48714441805a117c3f843c39bc201f41af88cb00590e5e1448e1a8613039412f4021827e00e417883091eb60f0c0108d71077608541cb850f040604648a283d70dfe3fbc91943c38776085401083971eb60f0c22086ff0897002c28b8d28888300841dd8221042a125c1cb850f09f90f0e28786670786451221ec36118250f6621e84fc87871bfc2e34021827e00e41788661023200841dd83c3049203fa1e1c66120520f0a1aec10f024200b43da8c468043046401c813f0cc20bc41dd822106ba00841e1c24921b10d76178810f06b90eee09f90068613198c12083090ada046407f4397827e091c8038203105204fc8038215040604641238039023e0bc408583bb072e4afa1ddc13f1eb6401c10a88f104421b0410181190216091c08f845f0a720e5e0b681ff8cd21e9c37581ff159e28f41e18c94826f072409b424780720bc409f90070232091a1aec66106be195c07f823b0d810d2e8c5881e848f1984970838d048d0b6625c8158858f401c7ad82f105b10b061eb84bd204108b632893ec840b131c20041c593ea4c4a0c2c3e70b8d054619b81470069050e62488de827f0cdc01cc10b059a199c01c40f1827e0d9201cc035028e00e2026c85702ea000432b4039823e00e4026810b02320bcc1b7836504e6078c07780f11bde3a041d082c681e30bcc1b7836706ca09cc077900704063fcc4cf8143058227a2077cf5b024223c42f2839680730bcc026836f06ce0d34085836504e603bc01c82f306de0d9c0b680f1074223cc8cc90e90dd206040a68a8102562aba078c9a5145e3e3c47990e880730bcc026836f06ce0d9413980ef069a00d411682f306de0d9c1b2827302da3d6c07a812111e20d2c48d835f077619ac7f987a70f5a1ebc3d891d30dd61afc3bf873d07ae00e40c281c5078603c4290815081e3295453d880d10222aac560820525aa0dc41b9812b0bf203c435b41518cd61ec439e81c50f5e1dfc37387a70dd63e3c0e4906b0e9a160c0a885630346126c14f87fd08560d720c2c1851f1e26641ec4185936a267450d92d5030a17dc041891914090f667c7898f13363f9492684c7132d0f0e0df8180845b03bc1a6810b133e050e0b687f321d246640c0873d181d03be085834d02da03bc7ad88f1069619ac3d387a50f5e474c37587690efe0f5c0a18b07151231dc0c2845f0102020c1e18c5a828708b44f18513028508b656b8a87150a117c888853d204a29da0a1c9ad132627940c2924d13b903be4cf8c85151627a429090e903010136085804d045a04641ec80ef02860e821ecc1e31bdd08b6026810b0232401c1798419040608b40f18dd91bde05140ff899e845b3fcc4f4404d82160d3402680ef02860e8411640ef81de3a04116c8f32215050e2259109266204de0df8a5481df4cc44da8e85131d0136085834d03c600d402680ef026e0b04163866b0f4a1ebc392877f07b20c741168df1028609746dc43d994ee300446a8bfc858f2a445858c8918c20704290808321d2061a116c66b1fe61e941018725063608b41798f5b0242043c1af83bf1dde1a5c0b142c19922267c6428c5d0a423fd4105c4c712e104de62c8c7f18ee2a1c2638521038237dca028df481df27b44f389ad132627a44eb89e10cd6131c0418ff30f4e1eb43d291d31352082c10286eb0eb61afc39283d9058e0b0496b9367063a127c0778184809b042c1a681e305e600d42f289f706ce04dc0268df11bb6050c0a28db91c461aec22084fb09250136179836504e23d6c4f489e50cd6469c22b91d3009a0f5c2e384d5204127de085834d006a27dc4f289f718ee2ffc54381c101a2319a4fbc3390d22410a420c1c9037e2b1a272c5c3001512fe27281df03922b1a01ac11f01b60d3c0858035097e19ca412d13d216244423f7d2bf0fde4f9225fc2f31eb6199425f810f0242207e1af83be897f0bcc3328f5b13d609cc0878121069602120efc9ef09ca2a4a054c0a9097e10ac0ef44d98bd6136459047ef818209d48cf40358b6200d22cfc1c900b108e64f7859f161900d606d834f021619cc01a8a8d04460124085856705e608e4794810f13f100d608580db069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc3d28769001636846a280cb0a7a40da1eac3d5066e0d2c2df8cf500163404394840d8a7a032a1eac3370b7e199c26f800b098a38bc29583531c310d363ad834c8743132466584c51a090d2e2dc91bf0b5a199c1d086650bc6159c79483e507ee16ec1a5435d86ba147487342f383aa077417943cb8d52178c34243c786fe1aa482d93188743178c8068336870f466c5d24337859a0e1c19b856707420eee22b920687430b342b391bf0bc60cdc1c5c26f0e8d0e1e16691bf066e0e06657804527050d765da851717310cde2dc8337059a46fc79483e507ee16ea19bc33700420b348df83d70ace03341f6866b0f4e1c6c1ae8307275d0d7633587a70eb6002c28b851d19c62aac4568b3086af115c48c81590ba212b46ee434f87fe385a1a6d35500150d2e32b83bf092e1d6413980c504650cde19b82cd0ace46fc1f280211e52199c70d835b049a3bbc3fd4337859a13ec8df43339c2e38642648cff07fe338a189c00b19e633846778fdc861b0ccc1b342f7815e4d0a111c7b504450bd6077932285e73ca411042f1895a12ac35042ed8dbe3db216bc56d0a190b1e22880c6857709c4063422383ea4352110c6150c26031a10dd367234620da10ac4df1f79082e0e184c90a3a158a056c6a90cbe179c3068949015a1a7425883870a9907a60e0820a824316ac2ce411988ae1ffc29b86510d1a2462087c6510bad042e59b808319d503ee35481b9074a4ddc2ae40ef81de148428989b081df26d428d8b30815335ec56681c3192500e60518f610c9100d664e81c30a7a07a41cf40319a5a146c5164021804200c47ad82f3006a0cdc120928f1c4a1fac079821504421fb410d85b51aed00d601885b5023e00d401c80310cbe0bcc7ad80310242043c5cf4039804200c47ad82f3006a0484087891b13d609cc6b7403181de00c41a79007042a0bcc9ef8f5b0b7a00e40858035230e17042e287ab0d4a19642e68a430016095c28790b301f6406487d80f506ae1f748ed888313d613c408c82f313d614cc29e90070406078c054822313da31c45488c09191204ac4554223991e15f43c5877f2082321a054c1e305e627ac299853d200e40640b68203015215f43c5878d0de21dfc39e8223057629bc4d28aaf15020e84095873e8577078c51788db07423d52111ce830ac2160c5a540a983c6267c39f80a9097a088c61a8a39025634e2111cd791ede0e041628a5681f700c401a86a5208600e2077c0310cba0bc41a7810f0232436412490ca8063047c010803101f636bc01893271c4a0854077803881f738941108337264e0bcc330838d25c20b1c07d832c830b18fc4164031807200d49b18030823709bc4f54031806a00e401081850062088c2f9811b1add088e0188185014100c60858021030a0464179841903c629146a38c3f1d0600c20c2c11f030902460488490830b088c01a803905e6410c0c282bb04de0bb44f542bba0860bcc09080ef219a09cc22b89ea8447088c01c42b987fe27fa111c223131108e62f586a70c02191c26b82d6844f476c24841ef87fe3c2a076c3f50b15036e2b980a08073047c01c40a59e7e187a01cc039200e089c179914f03de088c07680db0d6e49fc010810b02320cc40f182390b82170c0528a9d0a5646a488889150f3d08e60858039200e3d6c179914f01da036c11182150bea1a14358865d0cf20d720f7c0ed0072401c1108f5b042a089c279810f11e21aec1138039200e08847ad821509e623c422f85390232043c17980ed01b610f4124872681db00e4803822104460854179914f01da08e49ad40ed80720464179914f200e088408782c7083249fc010810b014a03b40f785c31082078c14488b283df0ae401c811905e6453c8038221021e0b1c10a8f5b11e2089c11185f50d0a07bc345869123b644420f7c10b200e0bcc8a7802124fe106405280ed03c60854496930d03dd0ae601c90070446088408782151eb623c4113814706be171c37f9145086e1032113c039200e0854179914f0fde0884113823985e63d6c08786c106be195c95286590069089e010803905e6453c803810b023235dc93f80a503c62bd484780ed108237ba10dcf5b09e502960f180a4840b26841e290ae82a3090c15c82ba81db078c5868a93181603b463140a5814a27ba076cc7303be020c96740a59376282c4d388bb146100e608f8205066e00d466180a5069a0d3c0108a45021600841a7834d0242029412c8039013e49b405880b30c3e326c0f188411bf237d46f686291b5500e6085834d03c600e4090810f040a097412c8255066e00d48d7829b00fa1a0c0a88b8b04ce09ac01686ff228a10fc07680c70a8e311201cc20504b20d3c2e385f12362089c78b826b0071081619b82050b86002c84a8021069e097412c8255069a042c08f8ed503c6285c29582390436269c9118a308437078c2958a17047221046fb4205814a09641a6834f0042042c08f8a4503c608120f7c84116ba07bc68b863d15b2020c749420596ba36ac64d81ef90821dda0a8c0a500420d3c6b740a5814a09540f740a5861a081410d815104aa3d6c126830d0c963bbc17a864d040a0d3c2e380a507be117c1ea843722890bd601c8a8c8437043c090834a840b047c19b8035028e00841a7810b069a35cc6408d5915762d1467c8b9b040907fe487869e8043) (ReplayFast.packedGroup 6 0xdfc0438cbc82870d4c16d8ec8813f0a5404f865f020e050a077c0ef231a16120a1c40d013e050c14a409f8cce008414a840d0de60b6c3a380190d52188404f850f0d520dfc6e883b713b2335480588a30c3e193c8ce833d202d1bce35c80210de60a5420687270a261d145d180210a260d4c354837f1d924c8498c8f3b05aa028c0ea80c715ca2ef453382f125351c9e14a86f30d720084064802110ea0d4c354837f1d92202c98c8f3b0c9e075480b872704421a842a393e48de7006420680210de6143c35c8dbd07ae45145e147458e8a1d4a3acc3db25011d4e3a9840c8de7148428980210de5103620682db004219bc3d3871b1ba232ea04fc2db06a6171c0358c4f002a027a117c54708ba08ba206c40d06a60a544508759081a0d4c00c86671c36149c2e34759881a1d161a982e90529120e1a982e985d23b22206c6b9052a00842418745070f19a43d687af0d7e1dfc3ac89c314ca0e1c206903e8eb31aa43ac877713a24d9c41b837f23451dde81f81c10a7a436c0658bca8eb329c4534840d106d1d165d38a6b15d227240418bc3080e032c4878ed516de37040958bb48907008433491d30b86002c1ed8482852b006414a8d7d0e8a144c69e474580321cfe010919b17c910e68cd8bd0852b1cfc14a8d050a2633b214ac73f0e8a144c21c82471a91027e16d835304be3b4c7f1809f052a1a0c79d44398eee1cfc3a285130a3a1d64287800b0f9a131c21c8b390f3e34a23eec209259910e652e8abd0412451421c8e008f9b2b6c5b18d750f3f082404191452376371a3bbc73f0e8a144c0108bc08e8b1cfc287802117b61d145648b510412020c6e391bb228a356a3acc73f0e8e1cfc3ac876b0a3a13923b5d18d16a11d660108bdb0a3a4a2a3a3c74706a61d4e2e189f48e8f2f7c5ea8dc88e8b091c6c4473fa33600845ed8bb114ea1cfc5fb84e9038227545e786690f4e474c9c583d7142a002a274c4e921b51cfe0108e0d17e51ca6330880a8e4f0b9c16a8bf1018d1bfe8c68bce8de727144d8918d142115c671c84fd117a048a233c02308cd08062b8820080130c5c004434789e20d1a2efc5730bbd003e276800e8dd30efc43b46bb8caa244a237c4b908dd0fae00b83ea811b02ac04646b780424272100c2ff040111d61cc889e880f1fa493c405780fa015a0b1d1a502c50ce623a840706711ace05987f680130a9c004418380f6060a34fc619243d0abe06f82ae8c931aa42968175221e2e2c40d83688b3b09bc080911e893f179c6e89383224a01e404a84710f023144329835f02e244aa230d20718a21182018d311006111c6137813906d2501c259847087ef4634596433d82f60c9a0adc6af116901361ed800a803316b4000c04d02b6000400c833d27c6127c1fb83e525be09ac3b5456ba01e206a286c6611db90066000804d02b60cf417c8019093e0fdc1f2876b0ad609ac9f3433d809a028402680011e5246fc1f283f70e6e159c32d859c809b013428685bf067914360268021144108161c686fb11460adc1b2404d800201343308f29237e159c1fb83e50e6e195c1df86c104e60812026c50d0a1e013432483ed228a35c2324c04d275a1436010804d14410cf6913893086674514196c7fb0a5501368df83ed067a00042b391bf02b616e41f685e30de60f5c010832d0cd61eb43a987af0efe192434f850d09be1afc0268b5b00160d049df83328d3f346466e8da71fc23632026c66b0f5a1d4c286804d0f621cf434f919b15e6223c4ea469fa3362fda286c50d19411a2e29e92628cb708ec777464999da34cc63a8cb512ea2aca1d0c51716610cb61c091be862707641dc415b8b7e000419689410cc20e0c35483130c92056a196c33d0659056e00083a1065a056c4fa434d9c7248aa0adc31302b6000219ed2ef069a332a0adc33d02b5192615882e90b5a36ca196c5ad0659112e17c837922ae07dc393432d865a0c4c000864906260cb422582bf0cd21eb435f8d15001639646d646498d520e0c330894105620ba46d9444b85d20cb6000832d074317c414d837906762f541d8433790e24512196c31300020cb40adc2f906f2455c0fb872702b6097a196c33b00010c4e00091bf07ca0fdc794873706260fb44fa8337067a0cb4225415b867a0ec40ad922c869b145c69943138b5a192400091bf07ca3ca41fb873706760c4c196c3830cc225048c289a1065a403c0da881a862746fc2dc864907da0f5c33487ad0d7e0c4c22488730bee35d431583a119810c4e33487ad0ea61e9c6ba834d0625192600091bf07ca0fdc19b45cd836a39f219bc37922ae09cc3e8404d95a62b6c5508ab3154e13141ff8f828003013400082cd066e17c48068d70866f013419b800102ea1f344d19218809b0004050833680030cdc79491bf000201342e682048c7b09cc3b5404d800246fc2b38f29066e04741f285bb009918a635886848003000419b85b9237e159c79485e30b5a1d6406282330b9b09cc2cec3f707ca1daa000c337237e3ca40ba8b19009216ec000920c8ac30084064450d9932319462a93bf18e9127e4ac9218892f18040de448381922ec421ec37f010d10662f8900c83d307a433743d584de20aa19bc5b9066e16fc01086b906b90d2e5e1851d172d0cde19b834b004219bc3d3871b060e2fca19bc66f07aa0cdc1a58d6d0b5a)) (q (ReplayFast.packedGroup 6 0x17d41bf83711686086c59d428380a2403414185e701910a0e02e8051201a0ce42bc85f505060dfc1b88ba485070174028900d067215e42fa866f0f5e1dfc3d686bf05060dfc990837117861c5415f8052850701741bf837117950356262800a80a70dfc35492e91c963b240e9822101f50146028805d022a23ea028c28300ba19bc3d3878500a2100c68a4051867219bc3d7877f0f4a1c943d686bf0f4e1d6c14182770732127c268883721b61c5487c9367094a066415080d50596411c389805100a622e439583750631134602e866f0f4e1e142018d88893f19bc3d3878500ba36b4201d36d093d0e8602e81150b090c6e3d7877f0f5a1afc3d3875b21f2307a141c33907320174141836f04720e8433587ad0f4a1ebc35f87250efe0454201918d0636212c5b1884f165a26f418e9367098e1c54290812910a60aa4421856288072ec44ea8bf7098e148420187550ab50a0e02e8115067201741cc82390cd61eb43d786bf0efe0e840508371080646344258b63109e2cb44de9367098e1c5429082a110a6156c141856288071bfc57943a18ed62f6a1b9c7ed0f210dc608e84028673056c02e42398e9a2dea070c4eb23164af426e91230ffe138c0bd8ff901c2118a02ec0210d720e843bb82390cd60ce40c382cd0c8e01745e5866b0f621cf43d287690f5a1afc2358ff3040613fc5c1886d10d22b9c99892d51fca160c1b88373093a035c0e186d90e861d9c39984d10a8617fc2748bb285770c04402405d8f5e1dfc3d686bf0db601740d7c4570bca40848e193ef097a038431585f7039a06bc2ed854705751b6e5c68bd7177a070c2898dbd0582158a323c777047219ac3d686bf030e0b345308a69100629c43a58a4d1fca0b046de43a18d720e8227fc5e504de4e0c04c80930bbe01e42dd87a9233e1b6c11084510bb50e8611c8777059a061c5b3885516ee0e8456f874b16d90e861628a5f22962dba19cc2390eee0b340c386b906710abe1378dd12706177c03c80990b761ea454d82ae86732fdc44c8b9106721f3457943398cd61eb435f87a70f0a179437f8fe508ae12f488b848a8473061c3bb82cd06720e84353826f0b3a43141c8838f08a208e21d0c33907422f3c3bb82cd230240ea1d0c7770672061c3ea82cc869709bc626433989fe0d2c2e1866b00160ce428e83a086731ddc0c382cd06721ec439e87af0efe2cec529803516090d2e3bb82cd030e13fc19c85c3231a19ac3d7906d0efe0d2c5c18bc3006a29a219cc6470c022464328864b0672226a27fc777059a061c27f86b915e513fe2bc86ff20aa13ac26e84fe8983138426047ed84e61ea23f5c6ff168d138e27584e320411dde01087768fd340848e184db1c151dde5628777030e17cc80687e9030e1f545e747e991a240ea3ead0550e951f363a58bce8eef1ae43bb479f8d52410a3bbc1870192179480681871b7a0f5c5e78235a38608d48104753a31a2d7a3a6d18d15f91d2e22b92070272194419c46f784de43f4628915f0f01137622b85e509d60f9c88887ff03621372351c0472146048a1fbc6f70fcd061e76880878032061c1fb8d0700320fdc0c3874b1a1a19845518cfd010e31740e18ce50a26204c885853d19e20dbc88886a30ba64b7a3a5c3f70032061c0438c5d154633f468682cd038619ac3d787b10efe1cf41238b270b0634244fd803489d3145c81b43f78042061c043801907ee1ae45db8bd11dfa144c83584e90a7a2f845f280c90c0247f21fbc6b907ed1d16353833c87ef1d1400c8087030e0b345e88efd07ee144c3d78be50efe051c86d8be08e8b00640c386b9176d0ef66358b87077a32121fbcbb722262f4219ec5e11fe1061e01086b9010e061c19e8b7f14ca2e9c0e18bb10cc20e3483680c9048e226c65542d78cc2183412085b705ad09ee87e90391ba1061e01086b9030d07a628984e8830f03240438745067a36f41ed800b1fe60e34330824711361d2c0c38b8317862f2c57382c507ed061e3a583d7228a28540f4850f132219bc874874d030e1ebc13d84730efe158c574474b94c229ac5268a71058a131c4d44745810e1ae43a24747a31a2d1a3a2ca75172236f41eb8bcf0cd613ac8a287a70f5e143c375877f14de2f6a393c56d0fa90fde0e184c70e910cf61fb833d00421ae404382cd16fe2e9c5d68a65038619ac3d8873d0746160c15f8dd115c5120e29e836f10d50fde19e80211b7a0f5c1ed800b0d72021c333866b0f621cf416681e907ee120c39381c307460afc6e88a151796160c5734727942a29a2241ca1517850fde0f1835b132237ba0f4cb8d17062e145309145142a143c0f489be867b021c19e80210906463439383f709ca021c33587b10e7a1ebc3bf82cd12ba2c94528851d00691c9e04382cd12ba2c02379c7af0a3a1d2a241c2cd16fe2e9c532866b0f5e1ec43bf873d176200d42898ba28873020c4a2440d8b8601321fbc087059a091c1fb43879102374219ec5c326ae002a04fc51d2745021e35c8019013e021c0108b928287002c28e92b6810f006414a80870286027c19e83530d5219a43d687af0d7e1dfc1c3837f26423b2498c8f3b057e0b540dc81d5018e157429e86a10bee184c3168d94870f2afc67e8b4901063b240518dcc867b0a54241808780320a5404f87f30042021c21c919b070d021e01086690f4e) (ReplayFast.packedGroup 6 0x1022067c5cd019e4a92159caed2549077e858916d0d3504be144852b025e4b1420a8fb481b7036c2e0852b072d04be144852b03c63d640ef89df10820ae423a40db81b6127c17e874d04760474360869f0476085412085c705fa093c125874d021a047401684df0cba289c3b3832519821e241598f95079e04bc191879d0736320a192c65d09f61ed419291a88ecf08ec086811d005a137c12093b9082e0be43da8dfe8e9b093c12092c5082a4b1495784df1bf51ca626f8dfe85fb09042e3865d0476092c124879525a2010436081231ba20bf206dc49f01b5188e31184c3098a2d32311c8b11651036e11d80db0d82047431140db8482171c11d92a501b6188e10a81e310fa37ba06dc0db11d91546256862285fb0bf48174215867637ac000c18f0b7e09040c785bd042a14ac36d8000842b063c2de833b0a560a2436d85b90a06085226ec2db043e1e52000c24900010f6622283d8831f063c19d8728831f063c19d8dea831f092c0c7423f9dca26ea0c7c379031d03fe32680fe831f0cec0c78329035a49e20c7c18f06761d341d8418f8aa2137419d823f25420ec412490f1031e402c36844dd86760ec426e874d834a49e226ec33b07624a8426e8743831249e226ec23f20161b440f080e916421714124900b047e1b4404384dd1b3d1d0601380130455154619f88e5127e171a258c4b10aa1196e7808a46814b0294942444d8cb60ed2207c40f08991cce3288f250d810a4e40282928e573bb46bb47138d4a3fb2380c889152a4e5c24546f98b5a1be237fccc500311be62b383f1198a4b9411286c1075a1fea36dc00f20e2265472646d98ace2462257c4af0e011a3e26b9378823715cc46b811a81e7198c07946878a1e29ba32dc6cf0765192660884de8c8f15cc0b8835f100a02549c1433f85f20de419f44e991f215348c240ef81de444217dc2fb09d10f7e08e837308b60f7c9b2430f835a0c3a320c65d01ff194432a80fe8b9b06b42e684da8c231154896459387b6164c8e445ff802638e432a90d88bab0be487e420585f213bc10245cb84124dd2021c0430df11606801881509210ea633083a88a8713b41d64503905e362c4958cda89df0be41c690fc88cf119c01644e98426429a271cceb07fe343a26ecadd17f22d943ee8d1a89b713ac18744d18bca448c22b80ee896f011c11540f3a51e03cc86c449f8cc20be42e5429d8166136c14e443b85f2196a205c4eb24b62dd43fd44038c82123a089c74102250ebe135801c875b0f8430e845519b10cf63538601067a226c34d81b709ad0e561ca897a87530e34430433980fa3f2216cc02705f608ec86c42cb928e1dc2163c6c115fd03ee7748d70807f017407d803e80a717941f08455091500fe02e8239059a00fc9b1805300421faa04bc09721b909a613684ce843708ac0f8909e81df0b642eb403f804209a4077823900ba0b34422803e81df10ec077403f8472199c33787a708760d6c166805d22a61fac70d820325d614ac2db811d0bca1a1401f865109de13b4165868f06e500fe2f283e704361a14086835f18fa0b2c30a868f0d0e1e841b982ff08aa090c01f4279a526094c9c1426980ba03ee04d8239059a3fcc101938280a703ec3288052823317943428175023108e6010803082c705cc0b1421b89b640f20f9c4c707ae1dca070c1f104bd0346275854727ed01962f28451095a122a018c031257a034407083d700ba00c403285f3075e16043ca40e180ba03440ed81d30062019433587a70be644b426593ef094e1f8416891bd0f2a09a41018ac281a300c402e80650a1619ac3d39189023a043406883e109f200b4070835f04da06748de84cf218e12cc2a781f30b2903862f9809b0192140c8da40d180ba00c4032810d023a4624333912d01a21154016826d06710346265912d249613dc18992ca80cb00c495e805d00ca100c01885790142472c44183a9075a4c840688573023a0dca068d1cb07524c841d781db03b2074c06882c7043609e422a811d0f51019602e8031023a4624201866701c202848e592bd00ca0dcc27683e108aa102c96540e180ba100c018857906de10ec05080e10cd61e9c11c88fb179e45fca07929e88e31b04042443b822a0172201c03100ba0f763548882874312d425b86a086730b6c8de431988e24a4a189c43b248d0bd606384d526550b2e30e826304e600b2163c61101a1086e2f290c704e61ecc7f1848b0fce00fe12f803f0435019632993dd0aea15cc3c8804900c9086e248848b088600ea032c5750ae6194c2f2836500ca175424840fb88ae4e7a068c5e504c6175c28382c680a7115c48c8957162a0f72028d3b30f0100c6028805301a2017435482db043640342f3803081a3034402e80530cce463408a82f481a30e84029c0510d52017402982db01f6086c80685e71c9606e460c8a0701a2339a10dc353062503ee02982db00a20ce433787af0efe1eb435f86a9201a179c1bf8e4b114a06e416580fb043628b40688d2c81f719bc3d7877f00ba40342f3837f05b6392c76486a925d2361407d86491ad90b2e3548c3d043630c2141c221280d014e02883390cde1e9c141940f0f5e1dfc02e82cb1652503c59288330d520dfc0508053057e2b842fb869d10ae2c8a165c3390af2014433787a70506503c3d7877f0f5a1afc354805d201a))) (q (q (ReplayFast.packedGroup 6 0x79a134c2e306ae0b0c46180f500f609a421983e3225a0d8c8ed42698586230c07a826900f60ea499787cf06490ea6161817511850d5e17182c3118601ec07a864b2102087c192d21907c60c4e135802c84d30c4c2b390811e5210cc134802c86270f8c30842c3924e04542dc84dd1efa4ee41618313064a11a2189c4dd27720b0c04d85f1005600a400b83e307a21e3c97e8649062613f2161c6c501d21b1489683e909cd0a0e6d48d6900422fac1d48283192e0d5c568869b0586143c8a28d810f763e3c0b689a31f8639f2161c69b07520d5c39482c3008e091c6d147298752330c6d2869b1a1e0d5c1418c9700422fac5688d810f763e3c0e184c702da37dc71787651cf90b0e1ab869b1a1e0ea46618da515a20a0c64b872906de0b0c6c047298752330c6d2869b1a1e00841ab8ad10506325c4b687d9005600a458f8cd1098a360426f81c31c3237d4363c16903c51a6e1d4896d0e96368a259c35f09a10ea65ac8283192e0ea416284b31b490ea61d4835715a22d6468780831daa372c22dc2591b990ea61418c9706ae2b446b48da308ae13ac29c8d8102da05ec0e1846307460204927435786ae1a6c0508d6908b636442598da507520dbc1b8469b8506368c1378d6902ea153e7e1892888b7368c2a7845b1a1d153e0108beb096636944938b590506325c6c084c726a21c7c18344b39b521a9c8a18da287530c0c1418c9716b24e6c91442e3843e133a141c69b05060ea4171825512ba368a0c1c267052d040687e826f280e04e408085df0c9e0da48af84b30f82153c0c144d58bce09bca03813902023db425985d10a9e25aa141c2830d360ea46d48da30d521672141c69b07520a0c133836902ea35a204bc5f309aa025c3c742838d360ea414180c302de0d9c1b4864f04de187c8618da885071a6c1d482831b46179c87e826f0ca608ca141c69b075225b435487db01660a0c6d1469b86fe36a2220c17b08810ea61d48da9087a368a1d4cb590d362b446d286c71a1e00845f587291b2236042638d69075236a2394c5bf0d362b445ac8d811b4a1b1c6878083098e137c39491bb1ba51cae0e091668e531b1c26f8da51b02343c2638b590d362b44041872924fe374a394d1bf1b451b1e6d4879f1b451a6e6d18d691b520dfc1b8445b908a35a21abc02117d50cae6da800a838b0c540a0812b0cfe071484a832a838b106c0e29397082a2a54014813b14c50cae33f8f2686532e145eb82c515d10a565c489cd03922f4a138c015129d091612282711caa108c72b4271884a109c7b442459ec6394c2178f64826b355468840cf814200060678eed05f24f74280893f00020cec1bc8135076a0ec434182bf048a19ac3d686bf04960cac2eb85f70c5a35d2122c33f05f24f74280872b019d04d63a180cf85f24f74280893f00020cec472915704e209cc7748379048a4a841d880cf026a0a5419485d704920caa194c29504060cec1d893f50042154433587a70e360ca41828bb08653250c236413586f20cec12283b11dd24a8406793f505f24f74280833f0269033e000833b05f24f7428088e5127e455c1388ee90652175c06786cd091e03741ab43298aa217441ab42458676116c70e8ee9067e0ca417382f927ba1404000833b22ae09c472086c706ae0912194c2e700020be49ee850122ae09c477483291c821b1c1ab825305290d5e2f28ddc86530cec93c837904a6092c043832906ae479222dc2530a7a49e41bc845b010e1a6c1abc00106760be49ee850111ca24fc1ab445b85f214f4000833b27ba1404472893f1dd20cfc6bb824506af033c1ab4245814604d66e68add16ca020c68d40cf8ca2192c29988f480030004125800108b60cec17c93dd24f20de409a400188b6091493c82f927ba140419d802122ae09c41bc833f0762033c916800103ba205c228845d052a35da22dc2f927ba00841bc872924f205bc0b882f927ba455c19d82730f46116c016824b022237aa122c253048a0be49ee802106f21ca638b8214848b0cec1bc82450762033c124922c819f455c17c93dd0a0209c493c91e50a62117406781dd102d091619d82f927ba49e41bc8245026b37ac194813523ca11743d1469ba3ca092c916464183b6031a2ffc11d0d8117365e68abb144a1eec56b43f58d52425a0dbc1b70dc90e2e1fa91bf265d0e062f88567124e09bc8df838b23f60e022c8c3590179127e277832288eb36ec72e842f0846396a219c229043200b2204c23905990f3e0f880210b7212da1ddc1f1004208aa18cc6a906fe0c642ce43578bca0eec1ab43a986fe1aa4041827702fe032c76a85470fba374c19a92f4872f44ac329920686630fb48df43258136164479088ec86471d2c2b3912904de42042ef87a90b760af4895919f0696040c9db430f841200845bc42fd88664e5a15cc1a903564892159d3b923a9071620b8415016646e20d3cec11c6a108475f412fa58a105207fc03d0cce071206dca0114820ffc50c40cf834e0c3a01ec0db075200f406785b5072d033e06d8215019e04bc6bb80ff0d3d033e01e80db0cba17fc06792c502461cdc471403d8a5616d406d852b0cba00f4067c10d05f2436201ec0cf0a56197406d8155007a4b1441a40cf842a036c29586410566170406784fb057214ac33c8fed0e510ae632e82d90b8212dc12f87c30662) (ReplayFast.packedGroup 6 0xf7464043ed8a4a00845e68b45060a08242df8d6287bf00845e68d590b9a2aec0b688a725c230a21e4c5250b8635cc12985270a1e0f242858d27004235bc2778c2906b6233a1e4c021179a356467c90db0ef21e0c38d873d079232041d182bf1ade455418243c98d520db64268d6e84cb462405086a906fe47c444182e7238a05bc13287a30c9a192c1ef431b8d520b6c8f8428b844215120c1c18315f5094e2e180210a4e0c6c292836d141628c4523850f02c6094c14583c9106e1de438d85bf047e0c2a1e4ca450bce0f241928a2487934034525436d8a4e14941f38021063628940ce8a4485170c6c293852504a614f44808a2484a70c6c29385251462143c4d38253051613ac1b6853d1cfa292c0b68021079229142f39123201a196c7b789ee8793444451d83c908ae29121e4c9bb134e058c5058ed509821f721b6c28b0636149c292836d148a0f2432d81cd1daa50146e943c987ce1fa21b6c52706361494522828b0636149c29282530a1e291c51d8a310ff21d2c1238a0b04060db441b428b8636149c2928a2484a70c6c2928527144a0fb418d85250a4e0a2c3bc871b04a60c2c10183c885170fb418d85250a4e28c4523850f07ea0084260853d106e282c1458a4487eb0fb418d85250a4e0f268df8a4486bb033400c431b8a4e486c129c02102c70b044e5816307ea0c6a0b1c47d13a6058c4e585ad13aa0c6c308847d13a6058c4e585bf07924b141f889c10bde26fc85f80c9237e0d74129825704aa337a23ec2c108f90c6e18d89cb05830b044ea431b863616e44e8431b863616f44e944c189d614d4023922a88fb16f44e542c182c6274c4e485b5139a17144e0847d138603240b189d30d4a410a0b1c0c908a6271c4ea816313a218444e189c9013e170c4e04163937e199c26089ab02c60b144e18dbd058226a2260c9d50a2e274427784c08a2f1a644ea44c18cce08e401f8163138506768e184eb031a1ffa0b1c9d3137e11ac2608ff3019227243d68203098e1afc0438fe526ce26ac2fb8585033a407408e8163138d130633589d288fb164c4e244678dfa43aa229c0010471100e26193c308f90c6e201831b0b7e2702201c9c3003227242c284c70cd2271c3d780470efe048c345855a8637100c3d686bf0635100e88389c48637270c26280190c620d7418d89be86bb0b1410f89aa8637106c0bf87d307320d744e4831b0cdd0f261e4866f0f5a1afc20185f701921b644e3440384d226ac96a89bf07eb0fd44ea43c99382145c4e243138f020e24166430f87fe0712186c2f9061908b62b4858a839b282c48889a6811b0df41db40138026008404681cd061e005417c92bf045a14bc481422da18208b42f586430915023600990c105861a9c2f58457011a2c544aa430fa1821a9c35586af0ce50736010822d0026430416181cd219908b600990c10d4e41541f084eb07e20f9c26083f30b760b0c2f58021241207347208954839b4304353890320aa115c227845316d6482c2dd8366811b430435390550bd6115c11681cd162a09cc31d808d0fc508b62f58457045a42b49cc85db088205e430287e309ae0f220c1c30f186d004e2f5868500261a9c82a81830806119c04d809906262064239446785be119a279cca31b1e070c56e44678bd61a9c82a801303060264189840308ce4224996817b07c22012233c0130d4e41540c18099062605ec58a85eb04d6099c01684d707c24f3a189c5390caa16cc27940138bd61a1416f801308a601fc2f5880505362fec04c83128027100c229844f0a5e01fc013801306021f44720836b0dca099c049868f08ce1a9c9054467802646842e186ca880746942989263234a14cc27881830132119a0c1cb150bd6123c201818309ad14c63a58021120507fe82481fe820714c408146d584d20b8a362c21f070108a680080188433159c903821904523cac22f802c82c714f40b1463982320a2a018c6390062021c10186c51fe62f82362c6390062021c10f8cb9006229c431c8bad15de020c043927f17ae106c261869b89be374a018c69b17ee00c45f080a10bc61a145e584eb221e1a441b8469b80622f8431c82e28063223434d8bf70a0200c234dcbbd171a2f5c28986690f5e1dfc08a89d1039215743aa8bca8c732fdc34d86391105027691b809d2486413a34dcbf70d362e3428586c517c2101c02e46c597ee18e484b469b97ae29c40e18bbd073218e488988130f622f2c29e873d09d60e7c891836f24ba0b3231cc88711161aa45eb8b8d16d21a6c18a866f0f5e1ec43bf873d0c7229c40e18c9d2216158c1d181a3053e126c06c86d48d371aa4166803f17c20fc431c828b179518e63548639059a04645e546398c322f2a308c61113a1063602080f5031a048a308c6390cc2182c30887d7067a032231cc5c10c7118462e086110c73274c01f85b91395184631c82bf0d4e17044a086fb13a626fc1b785850fbd153e55883ff153d08ae011807d002201fc11585e70bb9152e015801704550a5e04a829689bb080c8db41a9835239e224cc5e7054511ce47e854a8867004c180912b013910ae217800a885312e4063442382ca500a1f4c42d00150f8e214800a8227108c0054037893200dc239811287a3109c00543a98856002a1abc6a511050c960ba826f0a9d0b8e10f80188587211405041e78572)) (q (ReplayFast.packedGroup 6 0x34946618d28852f131c33589a90f5e0afc3bf82970596148488c42c188120174932826f0bce37449c1827b180e0afc06f809506021af4145836f2769061e0c382c1231a008407c8dbd07ae0f3a0c3c605030d0ce608e8b1902ea0ce42dd836a8c0b047c8c682c104ee22640508bcf0ab713ac58c920d023a16ea160d18d05810dce31593710ab50b0630386170c0a184401080c906e62e0c33787b10e7a00843338115028e0b04999833c86e7008406486050c220dcc42d8b1910ae13ac08e810d0b7602121b9c6070c2e19bc3d686bf0c0a008406488450f621cf41b9814700610dce9988fe50b060dbc26381c910c6058c58c811106e5181630b866f0f5a1afc01086050cce29a46de8ff307ae080c064860f010d185e30380210c0a144c53380210c0e148408a81628c2300848c684530191181e010918d01f118160bf805d231a3fcc10180871b7a0f5c302802101f241b4333866b01921eb435f860f01921434000833d0c0e2e0a307c013035e0cf2302c02101f205fc6de83d7010e0f3e5e784eb228a143c33787af01921dfc926437b86f633541db415b828217042e1852b02820f3c948837d223a056c8058e790b864b146f4832a879f4a441be911d01d2056c0f0401180223eea172c2e5079d17fe87688008bf301f403f80b701723eda2e6caa518c6070c68145c98136192426545b381d6137c2f986488adf35e451b89cf159509b601585e70aea09b42b74585805a16ec2d9456f8bb23f2c2ee44bf9e5208aa0f5c4bf03d50e6e7c98fa307363d522b5c3af014114d627e87570bfd10a60d58428869b20641a644d5816241ca268c0830e55121e28f8486885b0d54216448789922df2216c5c1004210b2107c5f7041d10b62e285bd09aa10b43d586ad17822e84340864b0c9a201c5f280f90b262ec406484d1179d10b62e08487085a1eac29a45458b8a002a29ad1451ae9121e2e08487085a1eac2de8d9c890f0f5c7ec442d8b8a10b412d874f1bad10b600588070a6a4e5c3138db5229a121c26f442799ae382421684271f0114d635688668a63193427e44d589aa201c3d591451ad513561eb84d5100e1eac2de8fd91b25145e0108bb889ab008440387ab17d913062178a08893f095404344978d722fca04ec00f07e217bc08b9145013911f60108ac488ef1984970838d25be497c0d8856b0d390ae615c904488df3c341598f38826f04dc4c789ad038626d209bc13714fe293a225c04b0d6d08f61bf823d1c961a74058846f03c100f633385c5068616f401e42cb84a60b2a1adc02106b5112698a8cb88877080c1ae440f84a614aa206c3430042171407f42199e52086201bc41d006d0fd62b7840e87bf000422543d58aea10ea1e7c51f278d0cfe85286da8403084c100433d80622fd2027c60f009d0ce603e863c865315b42e442059eb62c6a07cc0f917a20ca40dd8bd9040a08e2194c1bb10ea0d543f28bda81f30cfc0dd820504722f4406483d501f1040608084d4840b03240dd8ee901f106ee064814b17a603e41d38bda82972f6c0a58bd7198603e20a7c89b20720cf20a5c14b173203e40a78bd103762e9c06480f910ea1d2c5e141bb898a0f6c8e487bf0f161e142fb87610f2e032431885e704de0afc2ed92930892020423b414f83762e9c0a7833e837703e443a80c904d2127a0a5c14b0b7e2f420a7c0f908d60b8a0a5c0f90b8a2f645c2827710de19ac7f987ad0f5e1ec410186bf0dce1cf44428205010e04545da80c902c61614277826f1ba22dbc1ad908f057e04ac31689a903763bec2fc814f0295081627f80c8838b1a9432c820481f303e41ef8b9881f307145ed80f90b222f620e2c41b06720fb419483cf17a603e45ec8163038a2f6c32c86a50f562ed40ef83ff0a3209647cd41c597b6106c07c8bd910ea07141a185bd01fd071607c8bd90d4a106c1e7865903be2f4c5da83ff0a1e058c5b78f1b0256071478543ed90ea0f7c1fa83ed04290fd607c8bd906aa03e45ec86ad17320fb41fa867502c60f3c5e98b6f176a0ffc0958bdb03be3c6c78543f581f22f643d58bda87db03e45ec8dc317b50f7e07c85c517b10f3e07c85b517b10cfe2de8bd8867303e42e08bd881f303245ed80f906722f4402e866115d2199c1e78bd7067e19ac6de8ff3170a0ca41eb82030dc226a45e180870d0612f480f43cf97b603e419c8bd10a1a017219cc0c901f229ac5ed8ae9178608445d3801924fe020c12a8dcc84230fc431c41198cd61e9c3d687090d7e09f410892d481f303e45eb811901922f6c2b38497079e0d7208cc0f917ae2f446de8339007e10345d340f995d221fc07c8bd107be2e14998836f06e22f0a07cc87f0ace2f6c5e1811900322f6c43a8bc3163205d442b901b008e03e21efc0cf04710f7635492e9076e06ac30b433f88a62f6219ccbdb0c322f0a0d2c8191e31062e16d83391ba20cfc93c915711ca24fc1bc8621067609ac95083b121e203740c581a503c23e5c57f83dd010e36ba1eeccc50b8d086610c8380879319fc735436d87fe14640e2410b82162ac2198c5bf0be909962928d5904a60cc40e08abb0392320435481b906da0992198c52500422f342e18d731ab2143c1e48b4507ba33e486d87791ade1c6c182820304120cc46b143dd8a4a0f245a285c31ae6349c129852707be0fb438d87350b06) (q (ReplayFast.packedGroup 6 0x269c0248a310042058c522889d069a0c9c3dd917301ee44ac0e64049881e13ac2bc87f9229245140078e39025a2912006cbaf14e6020c5784007800e4644010807723ea1c24006807100ea208c882888b1046001c0c3804880ef47d43758077001a0e6401081bb0bfe0c9443640658bca114403285d6812f499c043407788fa001a02bc26b0e650036003866b001a015c03b80970042173c88d4105a086021a04bc00712b6114c4b9407780421e9c38d85b9060e222a02bc00d000e015c11c8077012e1aa413b883d0d09025e003823912ca008444b80970f4e1c6c003843b0609029e9338380812f159c4be40778f4e1c6c03b8021197501de03b87a70eb6025c41890f91075025e82186a9109d01de3718021000e08e43d3870900e201d443c8ccd0f5a1afc00380190452217c43686d90bee18ac26483ec80af015c006406f843e062a02bc06f000214044be400d863e0034413800700e201d48c688cd00ae1e9c38482810406234c039c56706b90036469800d09de237202bc66b000d003618f8007059a01c403a800d104e3f6c4668567224e1c2c21d8280801b001c166806f001a2334493832304322312006c007059a017419288c4800f001c02b83870019001e18185cf001a0a8c003829711ba25443dd90ec800f001c410800d0d4a0c0c0fd40578042225a024c5b910f1003614b88d9001a2604003881d00e201d402b8847220a1c3c378804880af25dc499800d130201bc03b807100ae1bbc3af874b121243cc4a54057852e2364003881d009343b44a5400d9266001c40e829711b2252c8768013001a257c2f4897712121bbc3af870d000e207403b807100ea08642b388470502477493d400d800e207414b88d9129643b400989090dde1d7c03b807108f60f6c2e188f6800f001c4998007001a22dc30c898a801b001c1658007001a211c0038977000e0a5c1928932801b001c49983030b9e09dc0508297000e0c54037807300ee01d40ba8de71bc6379422e85d30a0e09cc1ad81d1020a4fc41e14007852e008400383751271001e0108375000e0284422800d12a2213c03b807100ea173c89d8985220a1c3c3b0831c801b00842e786850d4a2372003c111054a06ac1ab800d009212c4003404986ae45dc00691cb00e601c403a80af018605bc750826f08d20f1458e85c8800f0a9408881ab06ae00348e5807300e201d40038ea11d5a230c137901518a63a9c02b804920a23a442828920809301cc03892a51d4648140b093b8800f06ac1ab8883054a05fc053800700e201d40248361237a3af49c882671d6e04c4190867d1d5e3a540e78eba80930ebc0b882a5022206ac1ab9177001a09a48e58049016203142838205099e46f43368f1d05621724a0383ea809305c415281110356025c26580490f1d025e0378171012e0d5c8bb800d110611fc2d991bd25260d8c85b867123b500368e5806f091e00344be426780e201d41a28eb683570444152807700e201d40d58eb919620d840b79361127106ae08882a5035611e40888938835701bc232929304de23ac0b7888082230a94037807300e201d47a68175064a32c40c88ea104d6099c0d58bab24b23a9c08893b9268a4bcc7558ea5228a1074292800a822307440888459200906ae0ba8357032239f40d584da854b0a941c3c02106eb1a940fd437186d20e3c06342f7a25609bc180836907220a2a152cf4d12720a9404d895105ee261404d8371098e24321b8c07300ea3d0414786850cf63d0a17bc5af05ee409a18fc02110b10c76879890c85830ca490342a5854a1a940ba893880a3179c1378050852f0b04010829685830b044c542cb80422242160c6a9054b00840fd42978b9e45320fdc5cf0d0906868c185f8813f027c33587a70e36008418380f8813f027c0c3805d007e06840fd853d12022c8a0fdc187007e10240d0811f16222c9428e901d0c46051c59641a180ba199c08f803f0812068496c92ca8343194427584ed08c1027e04f800b023f07ec08f805d04720684289851b022a279a0d0c239023e19a43d2872503f6102402e81a1180204544f3812b063a0dbc1b88c768343017408f84090472061c3028b0500ba08e420486050f4a047c08a8bff13ca0174333823927c6102408a835b211e09bc39281fb023e061c303812b1df60c7418f836f054a068409c87070dbe1cbc788854106e907ee11c811f081201740c38b03064a319a08fc11f04720174204860527c607ec610803f182a0174204803f04da09bc2f38297184e330c61541fb830e2bda08fc23900ba1024302818705822cec16581fb00ba0b0411c84090c0a045408f80f900ba05bc11c93e30812286c28d86471d12314410183868597017416082390812181468e41fb858208e402e84090c0a4f8c01f811d059607ec68e42cb830e2cea0fdc26f04da181c16581fb25cd0b061e7823900ba1024302803f19c201741e782390812181401f818722261ec4591873d023e2e941608cfa879f08e402e84090c0a4f8c01f8667079e444c3d8873d0c1e09b42f3811504de0a5c1ad908f023e185c34c82c10061185e9c68a268c1f0f3c88987a70e3608e402e8409030e181408f830715cd181e08e836906d60dbc17f9035059518169f18338879f061c1e780210d722b921e7c05d04724f8c01f84090bce09bc192826d052e) (ReplayFast.packedGroup 6 0x350c2778d3e85631714156c34301fd0a8e1088d43013e0a0c352884d1a7d084628b8d43055a35041088d3516660a8c636918d23a20a0a156c5c1042234d45998283004246345dc4211966616f410842a58b7a34d2151c2a50546350a152c2830d72145a151c91705590a5e1aa815a8423350c14180211772463469a8d212076080c00c82111a7d0a061a281328453036424d8228845b0f94116427da3160cca13dc4ed212506ae0d5882c81db03b400c426d97e61d4c6cc426784824a1c473426589de2c0a06bc197093a035c1bb824d8e6208a2003c00723c1034e00380d28463001c8334229800e1b5a107c007208d04de09b8187133d08362e8861b0aa212b43128dbe840f48ec5ce41e782fe277c8b341ab82ce1e220b5cb371a9634c40b58ab10386160c39a87390e361afc1828209089234ea0b5cb371a9606ac69d8021177e0824693817502d506ae6a780a1123a349c58c885709d60474509416b858a42a495d81ce8293170402f41458b7a2872094c05f0b7a358202fc0bf0b2207ec02f8129141a286c0a28a030b2616d450f41298292017c10780bf02d626cc09491d113c905ae2c880be8293017c05f80210b22058a02fc05f025307b405f405f80be04a410741458e2602fa094c0bf00422e0c0fd86a501f2147c0b582c515ce2ecc7f680bf004203e40fd8ba50b262f241d38bc680bf02fc0a081fb041e106c02f8129028a06ac78d85b51486079c0a48c6717fe4aa463d41e79a3a30849548d528293083c0fd841b017e017c3d5850f025205140d581411e3616d452184c9039205ac23782c503ce08a40a48b2e83cf3ecc1598f54835705040fd85790836008407f4145817e05040fd841b015602e4463892503ce139c0e492388253017c05f81258cb2202a02fc3550686049433f81fb028a02fc0a086a50cb207fc107841b0b6a0964521812900be05240d58c21061e354a0d5c141083613240e481ab07fe30940958f3105663b8a0d5cfd105663d920a4c0bf0d4a07ec68e82e51fda33820a2c5190a3e3472094cc6717fe0db463d405f8282106c02f842f276205249ac405f80be0b145978af7061e2cfa02fc05f1f3625bc2128748824b0d0c12e867f06aa050410780bf0d4a19640fd841b0b6a093412c81ff1486099405f81410b6a1a9432c81fb083607fc5218d21183a319c8db820d040e049409487f51c8e13042c7841f0ee504a60a283070e3e1c6c3ba87350af60e7c1eb8317084d049600380551c923a1c73481ab024a04a41fe83fb04620b22132c5191c923a1c114c12b07fe3092107c579125e083c294840d017e083c2948a231a4a355c0fd841b184e3c6c0958229280a329458b423f994a377a114c0211796355c45383571571083e05f87ab06b202fc3d583431aae07ec511851f017e1eac61385b51ace0c3c69241fb81f607ec27285451ae508164ec8e4a83f7008400585c30d722f2a0e8cbcb168646346b041cda0762f2a0d8c4ef08f903ee05f81b101f506ee327922f070a197c1bf86a90c3e1a84720919c82030dfc354885d1c9503ee0dd80bf0a8a03ec6b789350c4e01c61bf8071074e040207dc0bf0a8a32fc0dd80fb039a32040e882030b7e358c13783a71ba24b7c27f82bf059e09b412181fb0f1a1e1439e879704f618b4329820e83f713fc13789350af60f5c1328535048d074618285bf232a358a0e6c5451add06ee05f8545037632fc2df81cc839f3f4c13e41cd8a8a2d1407d92831ac506ee05f81b18cd61e9c38d830701f5033e067840682c34a0c5a240fb8a8a00845e68b9702c203ec57385bf0c222f1207dc0210c4216fc07d4161804215145e68b97170605841628ae70b7e2f1404f802109de03220b0c021019200842a28bcd172e26a42df8bc5030e2b9c0b08ba509de00fa0b0c021098e03e207dc239178902fe0538d77017e171466040a782c2029c6b280bf0b7e3302053c74701f635946ad8d2922261e9c38d80a71ae103ee81d866701f6080c18181b105be1ac44268496836337446b840fb81f608e20d5c3c91cd905ae264936e817f02fc0d58d7706b205ac65640bf817e35dc0d5c021179e05ac8cd418b80320e2c54c835c817f02fc6ad8d290042289c20d893b06aa056c6ba84c91ae20854615812b0f96423c26f8f0c817f4d740108bcf127602fc0c585bd0819062e6ad84c91906289c0e486271a52106c615812b114e2af4847818b110619f478682b31db5062e6ad84c90c4e106c26f8dde817f189c0108bcf1a52289c0b5893b1ab600f461580bf0256229c55e8883211e19ec78740bf9ab635d4264816b083602fa0b5cd5b0a2234a20b0c021179d04b635a85d3155a41e2088c2b500fa1c0c0b5408d8a8e1bd203bc0c106fa05bc04681910a1245c41b4407584de11048954049948a01244f78a4b00ea0f2c51d4075809227bc01081630af2292c354807506fe167411f91b30dda1c2c82180210af208fc4dd804913de0dfc4d381631416073421c806304c20afc1b48a0f1c9501d6525804913de15e401081630ff201c411f91b680e30dfc354831904de447ca03808f06d206c41104049944a01c40248a3b09d6103c7264071948a012451d82191376178c2b380210ff2475c2dc8a47058a01d42dd8071077d01d658c92c480e3292c1cc802102c6215c0f5915880930e645228605081e))))) (q (q (q (ReplayFast.packedGroup 6 0x248c126416195ce061c5e240ad82c202b431080be82c302b406780be815b07ec05f820703d208546b18021179a0584354820703d208546b18fed1a4e33e46ac8593050602b46b74215840e07a410a8cf90bde403405f4215840e07a410a8b45157600845e6846b01063564395804906a6049405f4215883202fa103c019017d07be2de8bc483d307a46e180be83d307a405f8f1b029205140a481ef040b16f461141ef817e052432c85c500161ab409585b506aa16f46ae81df03dd07a62e2800b00422ecc68e8aa9141a077414b8d2483b7070c96e41c7817e052e01086a702960e34556940b0cc222fc30481a7010e153436e88e8834f0e3455688bf28161824009854c8297029c0a5808700ba004c611414b8406029c02e802120762dc2053c021062a017405383bc81f715d4013827305fe05bc8fd9252814f029c0a593630d72052c0e3858d0cce171c20d80210062069c81880fa834f0f9c20d8315059a067407d414b814e069c0a583150d320b320a5c08704060c5401081c700ba40ec5d48031176e052c77e81e8834f021c10183150042069c0ed80870406008418a805d0cd640ec3d38aeb175200c438482c500c5069e04380a70042152c93f8203038e163418a805d059a178435386010b860954344800b07ee434481d825714da2bac5d48083034d029e18a805d014e021c101802120762f92053c02123220c5402e8be5014e0b3438d830504060aba053c0a7062a01741668b57002617946ce82c50cd626a457087a7097a17dc38480a708ae176c1e0848e83b337341288dca838f1ae418a802100ba2f945368bdd059a03e469181d881b303640e3856280af0be433092df00ae195a100c0e5219d07ce07284ad0c6d079607381e483db008410a41e7840a42da0f0c20701f10336066810d042d0776183902b090d076e02e903b14d903b611280ec83b3070c0ead10b090641aa0ddd03b019102462f282210ba602420b7c2ff205902560d6807984de179c03c829925260b7410e8095072e01fc17b409584de179c03c8299043a4a4c16e807b02dd01e603c808f012a0bdc0b7c17102de0a2a0dac4c906e506b600c82cc82fb032c1e3415b8196392a080c64b0c9e0402092c0cb2631041e0fd8b4519022aec2648400820343f434a90fe8197032c083837f2642032c080864f202e203c11e82ed0a8e4442080c37f019607740ec89d900e21aa4080864f245e405c1c2817d004e229413a410186fe4c8435493030d3a2eec21440cb90ca0dfc0f686a901960404319869c8203008432685b9246a170c2b840cb93b2078407480dd06fe1aa466a900b0d9e01c40f6801900924c8401081010a5a1a1406588c10a7206b41a6817b0a5604943278661245e0cc41358b1f07de06d4675815b175d06d600c86611c0630fc0958d46824b1a7445181250b5617d2092c02104022c7c00b829306c61652080c37f0d5206ec42e407180e203c632f86a90c1a3f3a038c86500e102360b08d6280e301c4046835313b20782038c08d06a60cec8458355003201241d586a90042076c06e80e90e8a01c45df833d01f22de45d784c702563a74426800c80e302341d580e90e8a076c1a9833b21160d5400c804920ae06e403880f1024a04040adcc1b1a06229c55241018032040400c80490a2a006435486850bc6032c29e855d0ef2056c3c28c37030615f20adc12b114e2b642638dde824b2ac408581e681e3023405983a50d5221747fe864f01e21a12080cac721de2d3a046c6a9011a04041bf89d91016215c2264101803202340928101004201240ad828d0b8d02366e18101036a170c00c81dd03aa0ad404685f70c26185411086d100fe260c4858961129a07cc236408d820206d420d86a906fe0ecc350932105aa02340fd42b78b1e381215ac5c30d520cd41bf82f0836b1aa42e386010bc20bac1bf82f10f25040600c85b9000216f42df828302020bcc26f8503037a21cc7df8fe3111238142c78fb2820316f400c85bf0b7214ac26f850305123ef200cc019020104168c283830a4e1b0c27481b5251904060828101051b106c0fd4227a6363b24405931905aa193c4ec929d245d08163da82268203081432f8105051a0964080428d9142081633385c7040a0cec11c8105087a357a102c66705d2171a082c6a906fe081408280a1051a447c35082b721f6021c86080ca851b0814082931b01420a3400c837f217a199c35480210a8e14bc11e87a3076e0dec36886cd0d0a0d3429582b50b8617d215ac3e709190416102837f00321aa401081050d3a410c3278857010e48bc0f884b6820b0a34102837f217a006435480210c261e8c11092e9056a1a4c4748104856b0dfc85e8613051a1e8c354822125d23b242969123093d0a362a4817924c108f61a982b513b24c62102c37f0d52081434e864f10ae0d94285828d010d08161bf90bd040a1804038420586fe1aa416d88a5059208143548be701961a4c11e42c980320dfc35488a5217a140411c82db172a0f7429e856e856b0d4c3d18ec8803340342f7858700310a966e286c71b990a8e662852a842308441518d35056a0a941718282854b0a8c15242b58a2e0a8c69a8211122e3c843998e4d056a1c8c3d88f4b0a1e19e43378282856b08441518d35122e3c843998e4d0616080c6628fed0cf24b8a151c2a30422) (ReplayFast.packedGroup 6 0xb0a035d03107ce00840ce406989d640c4240853900420632032c3e700d24fbc0328105005e01ac1f380bf013a170c03493ef00ca07b42e280cd0c5102fe04e85c3004201ac96283e700d24fbc03281ed0b8a48dc05f8628813b019403483e7013a01ac1f3806927de01942df85b7004209c4962818d0082382c382904f163e02cc47784690cc2136a035c5c300ca0f9c03493ef03da171417c80a10d0a026c35886610c32079a032c06b022a0192035c02107ce0674017406587ce01a49f7806b0682149c4048117120e13f4007806504760bec2518b131c16413c5908451213204442ec410580d60d042938115142a045c084890709fa003c03292370e6e08ec3288e0b0522201412f40bfa29201a405f80cd87ce16fc330806927de00840c68041012639f417c89370a9241d41208ed907260bd205fc43f164102765908491087e492a048c0c91b562d7496d8c9a80e7006403981871b3101ce00c8b5e80d301a42f2847c80d317cc2f285eb0bde1714010806900e6326c05080c91b56365c6c38ad5058a503c0ed40738bde1714010833b031e17941f38a15020a36ba034c5f30bca17145ae406587ce01a42db829c80a7005400b8576806b00d412b8072806b014c4fa8035017e137c039820300423a240f082551c3100d602980350cce14ac19f4053806a01942f790a50df201940298035012223fc04e4091806a019404885ef017e03342c084a9260d03360b38db7001600d403281671c2e0fc42108e1481230fc40059023200606aa032c073006a162405f84df00ca00d416680730016046412a878880cb02fc26f8035001600bc1a987890b5a2092029c03500e6162402980bf006a11f426f80730016095412b81190f11014e01a80bf021a16b41f890a512b201942f780cd00a6115430e85df24ea02440ac4119824228a2086c03504d20282039c03500e611f205fc5b9006b027c05f803518d602fc01a8c03014e043408a89e8821b199c0a0835b0a5614fa01ac10d023202fc166800b185a00d457c8095186a1a9c45a814a812b14747e24035985a147433480950f621cf43d7877f185a147453e8035038606d461a410d817e029c3338021028619a43d3871b021a0454183813b06b614ac5db89af02c5047602386b6823302fc61c8967014e0b342ad802e817f006411c8d7d001614748cd80be81b320dc86d80d90332083a05fc003047200645f240ad9e521d2c10c4031916a137a017c031029200ba018c03103f6106c01780bf0d4a19642de83590b6a347c0ef834f1ab9023628f800a806300bc0a480ad040a00bc0a4808d1abe046401780bf029202b40fd841b0d4a196401881ff1a3e04ac6a89043116a137c11f4119805e05240a240ad811a00bc6b286a508ed02362de802f815a02fc2dc8119005e308c2868d5e805f00bc05680bf19860084046811d160a46345c1411d805e02b405f8cc30b7200840b081fb005e19ac3d3878523921ec439e8119015a02fc661918d10722bdc5a08b230c1619840a74119817e02b4017808d062a051c16640ad8252158401780ad004202fc08c816100f200c208cc02f025a463401880bf023201e441c809f05f20f5433092e102e20474238412d815a00845e281298d7200ba08cc203005e40ec101802f015a008433587ad232e2f12056c021011a00bc0568b8324ca00bc0c58030815b00bc01886d50042062c10180ad023240ec57340ad806200bc0c5820303990236103802f805e00c46b780791aed00be0108bcd011a00bc01889271add00be01780bf02fa2d142dc8d7319020b140178cf903f6131420d8d5909be34dc12c8e10805f02fc018802f168a01e46b7402f83f602fc01893631ae602b46ac84c90d5232040108683179a24d4162802f1ac60fc44ac93150b1617ec3cb40ad910600c605685c1006102b601885b9015a35bc0568d63006204a45a28699017d04a6056802125062f32056c0ad0062071c2dc803080bf178c37c4031825200c40b5805f006104a601881290042065a094c12d006202fc0fd805f025207742c88144832f017c0f7410786d205b42338304806300c40568107059a35ba018c021025a041c0cb8d730d7200c20cbc0ad0042065c5c186b91901065e0fd81971842069461441b589921474880419783f602b40da8197014e358c6ac81c309921d2415f82c5168a13746e841b580422f3407c81a58cd6070c26486f2832f07ec35c8d59032e1324362873926a22d120cbcd5903861b142c18b44825b041c0568a8714f22ad455c812d15760b3405391270f321b14529931503f504b602f81b4820f02fc0968107025235ca083c12d020e35640a4816b8b7a3542083c12d032e07ec1c680ad004207440e181a5179a35bc2ea81070a2205aa0d2c1fb099219841c682f902921d8c912853d0abe1e0c39e858303aa4b841b2830d038a168c0d241d58b7a2cf20e8cabb029206d62de8ab6836317dc3174197815a32040a485bd18f104b605f81b1017e07ec1c6866b0f5e1dfc0568021032e31fc6ab8ab903a214740e189750aba158c6b68cf70a7a12f40ea91fd20464b7c309812c832f07ec33587af0efe02b40cb8b051676082c529419783f6198433587af0efe1eb435f819718ee14740da419783f619ac3d8873d0f5a1afc18a8fe525aa160c9879315093a1334155819706ee)) (q (ReplayFast.packedGroup 6 0x1b448382fb08f904a601985f301961c04005866702d60d040948db482d700cc2f981430e02002c00c803f0cce171c31f899f03c609120b4c4fb007700ec4ae816702d200cc65b4169819600ec2f980190cce16c416b86b08077050c04280330076400c843863f0952139a01dc03b209617cc0b484fd228a314c1a441698076050c04285f302d205ac2d880cb16ea090482580330032199c29586b106821fec1ca825f07ea22020b5c0cb0482198c01986510caa169c2d886e9095a139a0b4c033084500ee0b380cb0066002c2f986670e02171c31f803b0a560d040b28788807717cc33381670066050c06587010b8e002c0109145007606120b3c0330cce0a8c19f416182e600ba04dc5f301361e542658c5f05be19220aac66117c9054e22f802e829f00fc6cc414b8042080c0dd414985f2195a0a1c02f0032050c9f180f709d61a7c16641438142006404ed3e300df0ce401740658b7e00d200cc01900ca00d419d806f00020de48ab83df03ee1bfc142815280cb16fc00cc019127e051a00cc02102860b6c032801906f21c5c0c740198286019413b8019007e0e6406581150fe619a43d687af0d7e1dfc51e89631afa343404e8d9c80cb050c00c803f029201943f9873e80cb032c0438213006a006433384d300c9052600c803f000236620a1c0190042050c000826c828700fc0a180191aca032c0438021003200d447486671191050e00c80a1028641542ad41478b8600d206bc3150cd61eb43d886bf0e7a4b547f28583261e0aac06b414584e64faa0a1c03f1ac904de17082d10f0205e41b4412d8cae314490393d1020b481c13787c4819700cc01a409f89de00d201fc03f012713ac017403f813e00fc76880870d3e00ba03ed18b005d01768b08726807f4b6402e807d006617cc01f8093025a026c0824093819619ac3d3805d012617ec3ca4093819619ac3d385fb00ba17cc01f82f91ef600cc06583030af2199c14d90890132024c13586c109fa108c196812180164b148b081670e0204a43c441058be61a1417c8f7b0cce04b404c8093050e0484245810513d504b62488493094e03ac32241298c7e171a090c2f925be455c953919f09ae1ac201dc15500760d040b284fd049e2c4a01dd2c50be600ec91b411f805a0d7c3608ccf0759044622b802e820b17cc9e787d9089e0c4a065c021019201f6065807b00fa42b401740d38bbe2012065c05d0e9600ba039c533005d0176065805d0af201ca065c45300b902ee73e802e80bb02ec04f866b030e01748e98ff307ae080c01780cb0c3217f44de8b51115e2c3a065c02f046a021a05dc09f0cd61ec439e87af0efe0c542bc818700ba028409b8a5913722c2441f8b4b073e0e8c29089cf22320a7c0d19085045102a6962803309d613840ce405d822a3b44043805d0af2199c01980a9029602ec2e340a9822a01740548ed1010e061c065802f09d60424205801308c6010425940cb9eea2142054c021022a19ac3d3871b0152021c10185a4815300bc019811500ba15e4333918b0026034a042cc5f010d01c602e80a7180500de6cf8d3b005e01c40248d7b0a2a04140108be3159a00dc64987bb09d60c1c8158a6e80e304146cb803701522b346bd80711a1602146cd86a70c02178469d869916aa00e404184e50a220a946ea4085806e02a46bd80711a16189c042800b09be032c086c4c71bea38640b48e2e810b01c46858d7b006e2b340108be319262584293802f09d6134c71c802705fe02143dd8101188245ca038cd7b005e00cc00580710197144469d40718066002c0828acd006e324c4b080131b36132439d82c516aa1d2c6cb4037819600dc03840cb8a16032c18d40719a161aa40108be306fe032c1db82bf05b62d5408680711599043618380830e3e4ad4386816d04fe09841bf8368820b367c038c0711b2d03de0ba826f064a0da490986b30f0100de354904300421aa44418961019e00dc51d8353047a0346068822681b300845f1407180422f8c03c8b5500e2324c0178b19028e366c93482c502ea160c1ce81b906de4fc454b40718d520dfc82180711c9600bc0ba93c106d1034e20585c6819b0dbc9a040bf8b32168432b4097905a111c005406b832a064c48f406980d631c42e0806880d700845c0809718d601ac581940f0f2e082405f8c57227231bc1eb8c75035e00ba035c06b00d102fe04b8c6b00d200845c080bf00161d640358b02817f171403440978b7a01a66398097006a19ac3d38021170201a4635940f017e31d2034cc730cd61e9c38d8021170201a44f192670dfd02fe1328c6e812f31cc03489e3022a00cc639866b0f4e1c6c01080971701027641b93670e2a129415080d880d731d424c8c6e80d331a4290802123362e02019c5c5006600ba032cd77023e3592030c0a713b500de5f18c371af634ec4538acc806716dc032803300d616fc6d7811f1b3100ce2df803300d6019426c914904a60f9c8188061087e111421b8b21091a17cc16181ad004209c425b803705da4c6a01bc35b03c607ac4828f571d623b6c7aa8f45006e04ac0c1403380d601940d6914904a600841f3903100c213ac20d804100d2063473e8539090a111404e8123126e03dc34986970066405c1ad40338042063480681e303d6066c482876f0f3a3d5c72782ab093a00cc069409d8996) (ReplayFast.packedGroup 6 0xec00680950386028c0f291751d65022604493830bce301c07b8dd101be053a044c0ad0c4e179c2fc80f7011102b605680210202042c1159207020a117c15d410b84de194c2b993dd0215022608b85e70c4e17e413790ff240e117c044896b0f6e022c2e885bb0b361f1208bc5e70c4e17e413786530ae6042e1b5817b100902262f385f904de314409b8628808b03b4068814b00d60c1c003871b25f2033201cc0210031004e04f81c3010d001e35386dd000e1a9c11b4007805e004c01c8089000e011427240078b8216e40034089804217040764045804200e407c802f0026330c02285c1001900e62dc85c11986059c01780130b86002c01b81690b621a9c313801b0bc21804093822f0072105c0b5825504b2045c7168e0f1bfa381c6e782a90412042c0448593011d045e1ff8135022e042c022416b9c2e0adc70f41698b6217040a141678a1a170400d41659eaa19fc7b2415183f20542093c5b11fc61a9c093864b0aea05420abc45d005d053e9388246813303ec03f8099005a03d42194131829e17b493781310d32006a0aac4c3001504c6010836f00362f9c1018131003201c438e83250289053e137801a81b324040174007800e036201bc007006d0036003800c8093001c024414b800e1732085c0070215052600381ea828f001c2a74145800e13ca0a1c007050504d600384e28267001c2814131800e35da094c0071cfd04860038892823f001c4c64117800e34c2084c0071915041e0038c9e81e7001c60d40ef800e2caa076c007175d035e0038cea81a3001c63140cd800e345a065c0071a05031e0038aa48153001c56340a7800e2b6204fc00714b502560038b8e8123001c5b0408f800e2d3a043c007161902160038b648103001c4244075800e362a038c007194501b60038db080d7001c68d4065800e353a030c0071b1d01660038a9280af001c56e4053800e2cda01fc00715e100ee0038a728037001c6d780070076326c01080c900362b544bc8d87007e101c6a38c3f114e01241a9823d01a2049201fc0070042032400d8ad51b0e00ec64d86a90c42351c61f88a700920dfc452403b80760be41c6836704ce001c030803b0042006c01f838d05f20d9413583670cc225e402b802f02f60efc0298b1e80af01642e3803f805e001c02c806100760e3417c836512f2015c2b4826b0e6636ac01f87d90b7e14ac71c4061800e016400d8ad51b0e070c1cc802101210166003801b15aa361c01d8cc316ba16e401b81a71a26170c041800b008b0f6c201403b800e30fc01d8d86807f001c2f88d470042032400d8ad51b0e070c4bc831100161324288873b00b2158c15f836f0ef21bac38d821f020e08b414d826b066601143ec403b800e00ec01080c91a8e006c56a88a70092070c4bc8d6f09d6042408b83070f7606048b9872102da02043bf8e7d0a7229bc28785851e5e0cda01dc0070042032400d8ad516ba00ec003801b15aa070c01083990b72024201dc007006e082493e8d6f0e3e1c8427587750de21dfc2bf83d70d0e451200dc02f000e25e40ba80a1198636ac01d803f11864fc40c88bab0b0a006c04783470a921a449fc80c6807f001c30c80a1198636ac01d8d4702ea001c61f86a920a239f408a85490d1a01245f7835b02620d4201dc0070142361c0ba8021019225e444186851716344c5d584c7007606e418387210efe46ac73e403b82ea4fc40c88585011e0a3c1a38370806b001c6d7401997f2001e0a18019010e001c009802e8033001c0a3803b0b72001e00385bf08fa01942b381451e52178c07686c1029219842d6835d0cce00bc077845f0b1209f2003c061006a006401f802f00da001c647803500c201b401f806b1b29001e01a8061007e00bc036800716a501b68c580cb05f200cc0a1802101520f540848117023d01ae01a80cb0066002c01f8095127a035a030c0350076032a01ac143010e00d401dc66b0f4e1c6c1018007004200fc017830502aa23a201ac143010e001c93f8019007e029c0388a7d186a2be460b82c501060762003c0350b8600fc0a18007010e087c00c80a700763dec454403b807609bc01a8019000e199c0a18087043e029c10e8213004200fc42682c7163e1ac43f9802925be1ea40388061019a29f201dc143000e052c0434035800e050c0438203004200d404f81ba806b00d401d80070286021c10e82131ef61b0417c916104821fec12a80f2807700d47bd82f90286001c043821d0426087c00c806b038e01d401d406b8286001c043821f196d00ee0a18007010e087c0a740078066001c10f803b001600fc29181430032199c295899f03c609547ac403b800e0874109821f0196050c01985f30042199c01d806b0d820be427d816502421fea035c007043e080c33587a70e36008401f830b10f500ee065800704263dec48340079fda032c825803b07e60f8439b81290cc6090400384f50e3201ac1a0813280d700cc00386670a55001e06581290482412c01d83f307c21cdc0a1808502ce00cc00585f30032008401f806d02d2148c07984f90246055c07a8ed921a6096414d848904823b642c68597071211d409a89fd048a1254035800682d3032c094904b0076241c27c8b7480db032c825803b07e6050c042803300d904a601d83f3028602148258167019600cc0b4812900db))) (q (q (ReplayFast.packedGroup 6 0x662f783f1003e006a00bc5b9001f003c2e18034801f000400b800f005a01bc010806b0002003c032801900c2051401b91b302d205543bd8562806b003c000802d00de003c04280170072010a00bc02100de0004007802d008200cc0328061006e05140b491b3006a1dec2ab80168087003c00080708083003c00c40398042003c02b800f00d601b401b8019058a014201bc00f010a00dc1048038805344cc3a8400f801a006c2f2800f02222522007c00d0066001c2e340018036003c0788000801f0004007806f0052010401985f322fa00d42f980330ada09bc6289207015a177c8af85bb0132139c9604041805200d4037824701ee00042b692070f7a024c0a980470b761652014c0010082006c02780288083010401b806f001e0004010801900d602140c680570412020c2db804d1de101062d68000801f16c4000c01b004200042df8033001a003c00c803709ba0102007c033001a006401b92830109000600085e3001d000688d80008053024c0888473002d000600080290a560cfc2e340298002017c2e34017822200ea000c00d223604cc26f8001082a005c1a9814300ca05ac7d940258126195a00bc52b0512137c0998e2e800315cc0a980430002149c090800d002e041401285d70052446c0ac40298c06171a012c0430002149c0a98573002e041400740179452105c0c3800f8bc2171a000c001001e00342768153002e00a4012802b0cca11c40b3803b06c611cc25c83d28087008403792c4807f0634035403b812601ca017c09303e9007e08885670b16029c248802f0085004e093801f02cd002e0b5800a801b05f4037805d000e0084009803f067a025400680f900ee0b1401d4013808a01bc00d805d0092004c08480a9011e0b140418051041200dc202845b01790146031830480270174024804500de001c2638013013e01640289283006d0146162801b00a2080c18281cf0e3e098435f81b10379014600d91bf0b7e16b417e84df0286051c7144013808a017402484c700de006c0038021018e020404380530026024c04580370bc6159c2df805123ae137c0b48079021a0282063c05d009201140378083018e00dc10480cd019607047e340498036001c02440cd81060b1438840cb806e08240418007020e131c04991b31daa1d743ee8dd32022047426f83d704a614c2063c045010601bc02e801b000e10140638107098e062c6e940c7803601bc02e8405008a020c00381c3009237346e284c7058a09644b483351c210116037805d004203bc06580c7008a017406b802101da033c092818301e502f66e584050035017602e801a816f05b429e80ba80bb1b1402e408b81263f6426383d7009a13f42878253223202268fa877880bb179c0178021011200dc8db8203048d01462b391d7005600a40a98105163e0462025c0510b6a012a028c6830ed9012e2c482490202012c1a2865d00a219443298223017a0ca2028c3450b120924080805100ba012c010865d0776112c10d8de109ea128c3d58f0280bb014401084bf0492040410988050cda1874342848f0d4a0832028c2f9049204041a2865d0cae1ed4369832f27ba06cc40286ba808300b4396801a805b006c016813126420144137940721fa0c04020805d015e034c2f682df12d50176a03860326421f8c169808b25250106137863520c500b60288035016e0be4895802d270603d40238040805b014401a802d016d010617c912b04de4a9c92a85e70bf20d7c160823302060172016c2f9225609bc95385e70bf203d408d8041005a0d7c07d82330cc604b205bc051016a00d2045c26f06ca022c09c40b584de179c2fc80b50ca6177413c80b70117022c0a985ba816f02640a740b584de179c1a590fd233e02c49c882bd12d64a4c2ed809988aa0262053c1110915028e95784fc81430d6c0f181491ead02465f9928316bd01d60b9862a8093012403a803700de024406680a7010608240948fc680eb01d403780a680eb0334048817f010610142df81330d35012603780a700ea033404884d100920d4c092806c80f3198439b865680ef028c07c406f80a201bc04e80a080df01e402880a100de1aa41bf815b00ee4c843d1861305e20e8409b8157097501be02880a1023e01ba051c0a3067901e68e5802f826a01e4087807f015602d405b80b90f8e00ba087c07900a202840b7816102ae00bc0b384b9021d05be283836b06d2194c782416180a20284093816f031e4fc43c885bb005a0dac0b08915036d063e02880a1013a074c3204127824e054c0b3407980a20284806809c80a3014403c801a80a3006c09a826f072e21341b4807f02ae04c402886b0831b01b42638060831716fc26f402f826a00ba0c3c0c3016602e425741859c863c3c1e88f0a80c742340314183914e0d4c0244181a73a2a6c273403b807638447b08dca82f7184c0ab81370f35002e218800a82f310740054175884a002a0b9c4c9001505c628c800a82d70ffc00541698a22002a017c537005d059e29c802e829714ec01741378a8e00ba09ac175005d049e278802e80bf3ca402f41218ae6150a08bc007114501de0e98076814b001c052410b888607ca082c3e504f5040632e828081ef179c0d040df87b2500a056d3dd0ded022600d81210032001c19e802f0e960222051c4c701d900ee00387c30042) (ReplayFast.packedGroup 6 0x640958edb014a386200ec211003a4e34617401d80ea01b4000850f00b500560348001002a0074027805e803b00dc0038001009e000c030806302e6007470c400b8052002a00ec037000e01d40368017012600e40a8804b1fda047200dc00709be01d42f281110069005600b938d00ba014c01b8095001f05ac70b400981d60192001c001009e01ac26f813f1c31000601b8003001a02040128e1909be1a0c8be8021007a241c000803909cd000e001801701160144001806902d6022c0128e19000601a400b8a95001e00fa001c00d0116002401280031c3100260128e1900120394006802309cd00260128e19002a0034004927500390026004908f002a009470c8017152a0e6c04591a901b5002612d82bf004a3864006824b227e125400a80251c32003493a9131216646a400b8a9500aa00ac045801b030a3814519819f00120a9c11881cb0e9100ae00b80410116003400b8da7007e35340b4816b1f69009601b80170056005400b808b004a3ebc7ac81791f6a42c47e08559007d009600b808b07c6044c7d48025082d00ae17e8e170226386a012c1131f5212d47d88555007d005600a8087022a023a011c0391c31006607c817317d1005601b800d23aa386401b80170032057c00a4019803239dc1d481751f5e41dc7da401987c610ac0898e7120ee39ca00ac08b003100060008021004a008c00a402584ba022a011c0b3015e154c06c401580ce09c2000c02b000200542f185e500850056006800104e60054011802706be00ac2dd8017016208cc0368024800300ec00a8021000202bc013802f003a15ac091403b80420004057802b00ae00bc044801d0086028c138402f808e01bc01d823b005e097a02bc01700e2015c0444071816602bc036809d0f924bc202bc0150046009c3e780930105011e07580b30056005c2098259065500760269130800303a407180b3005600542088097003e0fe40008075014e220c023400181d2038c01580b30822025c00a8017003e0fe400680e701ba015c03b8071003a08ec16c800104bd007607180e7011200747f180e080af03a4071802b0166104404b8015002e007c1fc80e701ba009c0118081015a0a4c05a8021003e00342e88047009a015c32582630122366205ac0b303ae006683f8019017502b600b80e301ce3f8c0f8825f00e6024c0fe404b89ce44fc184400180960002001c003030102a61588000814f164400040a580060ae4000403d807a0002051c3570001028600182b2813f000c14a409d814a000204cc0030f8502565218000811f000c4b4408d800621f2045c7ab00010226001939c810f000c9dc4085a50a0002041d2a5000102068e6800080f31d8c00040778cf6000203ac6a5000101ce33b800080e319c4000406f8cba0002036c659000101ae292800080d3000c034406580060bba031c00313d9018600189e680bf000c4f8405d8006301202cc67f0001015e340800080a7000c606405180063262027c529000101361ac80008093000c547401980060062021c093014500e606180b3018a12ac01c403f80021704010803f000602746c4403f80062b2464680430006078c01f4043800214a469985b506b2360c0b58e1700834e5c1e6403f8006000401f887d0082012402680431a66360c4a983070e421b9c0a6812b186616a415640438092010c0b981551a9a34644538c4300a21c84185804f040636742b28da680a31bc43bf8ad7016e3272027c0010af2261c156404d800216d45204049809228640b48a32809305c40264041800621f401f858d025e010402480db02d601360468d328093000c43e858d025e37ca020c04102d63534699804582e6010e044856280830594000403f800201040b18045037e010c5e0801717da00dc0b8816b007e011e00181e28087000c0008041008a00340f185b5006e000407c8163037e4c5c5218047177a010c5f44047800203e4352865902e644642cf877d06de1afc34e85f700ea03e2022c0030082058c0348b9101f2078c0e08515002e2e2401b80011486010e0b58164808300042c88001008216f45f2404180062e4402081c301f10106000800d113214a404984fd07ae01040648809254901060018bf7172215ec064878d016a1cf4653403f825e059201dc343000100d60bd8034806f17140004003800210b427d8002803f16f40004003800210b4294800304b619fc00f86ad077206a41d940338d46054412f4003800210b429285b50a52000c00f92c5082a19fc01985c10d9237ea019c001085a1494001801f0a5200440f68001085a1ab433f83b500021ab4216867f22a2007c2da8525000614a413885bd0d4600dc16a82e70b824b1420a837d1bf600cc01cc7e1007500dea0d83b0806b4c2c26f4031910600c200fc0010d5a10b433f85290942007c04980de803f0004356842d0cfe12842e085b5003e149406c80339ff242c46fd402d826a059a00fc00109f610b200dce6f1f4e0f441f48fa3272e3e8200cc18903c5005e2da8000801f05a47da400d8b82000600b8001001a00cc00c400d801e005c00d800d214a3c843998e4d043e0a8a006c00d00d5006e000801708d60066006802c802f005c000800f00360064068401b802e0004235800d00e1005e00b801b001a00fc00d806f001a01b40068001010a05149ac401b801e)) (q (ReplayFast.packedGroup 4 0x1ec07f4009800600847b380fe80070034000804f00064d1c09e813b0182009c07e8009017e090a004c003027a030c09d9049015e002400581770131002e001813b209204f406180af02ee008400f874104bd00260018001006e057444a4003803e00dc00180070042003c00080151c32137c00584d500ea005c0518fed00120004027807500da008427b8032802b01d40038ef5003205cc00a401980ea001c6978d3902aa4a0c6748fed1669005606a8d2b19c64a0c7f68b30801f00dc0018017012a003c00c400b800e08040858084800700dc00c8015002e00fc00181410392002c0b5801d001a00fc0008c4302e6386421a80a11ea9002e01b800d002a000c011803f0392000428780451a99000e0008003009e2862001c023006e00fc00c80170002143c0b5804f147a4a0c4de800d1492000c0b991b70be6386400582030e0202841eb809b011a3d52011c0370032005400b800100422dec012803f004207245e0801d828205ac0958f0b1db6021c20b4019806e005400b8019003a008c0008021004b013c0b1402380ea001c000804f000628ac51f8a3502e6172c7f689b6803b006400b8001009e290200cc015002e006461d8211007e07240108bed028204ac4538edb15a6012406c4019802a005c108801d000e00840a08b73013e) (q (ReplayFast.packedGroup 3 0xa002c009004200140058883002100260108005001e4b141388017003e001c0048093008638e449b922b0222004a007c007002e010400f8001001600c44418003256213e4016400184ba0002005c077000100260398000800f01640004005809a0002001c00100b2025a000c037003e001400180010042013c0544005800a000403d807f09ea3e940a54005800600241c68001001e00240018079000a005c0038dfb02ba002a003c00900ea001c001806f09aa006c08b400f80fa000c010801f01fd0026000804f0011002e1278786801300dc00785790012002a007c01f006e000c010896701fd002e00180210176) (ReplayFast.packedGroup 0 0x6e0004003801f001a005c0208009015602e427380050f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30941 : (runProg 6 (evenMask 217) (s30941,get4 s30941 0) p30941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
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
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h93 h94 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s30941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4848 u63 63),Z859,Z859⟩,⟨Z1779,(R Z5436 u112 112),Z1779,Z1779⟩,⟨Z2853,(R u61 Z6383 61),Z2853,Z2853⟩⟩,⟨⟨Z247,(R Z4298 u53 53),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z4963,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,(R Z5630 u45 45),Z1954,Z1954⟩,⟨(R Z3120 u122 122),Z6858,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5236,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2196,(R (R Z5734 u53 53) u112 112),Z2196,Z2196⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4723,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1585,(R Z5343 u107 107),Z1585,Z1585⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5845 u112 112),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z7605,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4119 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R (R Z4879 u45 45) u53 53),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,(R (R Z5481 u45 45) u112 112),Z1822,Z1822⟩,⟨Z2875,(R u61 Z6583 61),Z2875,Z2875⟩⟩,⟨⟨Z296,(R Z4334 u107 107),Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5001 u63 63),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z5651 u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3261 u125 125),Z6920,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R (R Z4619 u63 63) u107 107),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨Z1373,(R Z5257 u63 63),Z1373,Z1373⟩,⟨Z2261,(R (R Z5791 u45 45) u107 107),Z2261,Z2261⟩,⟨Z3569,Z7269,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z4746,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5362 u63 63),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2648 116),(R Z5863 u53 53),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3832,(R Z7733 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4239 u53 53),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z952 84),(R Z4897 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1862,Z5506,Z1862,Z1862⟩,⟨Z2920,Z6753,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),(R Z4434 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1186,(R Z5037 u112 112),Z1186,Z1186⟩,⟨Z2038,(R (R Z5686 u45 45) u63 63),Z2038,Z2038⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z546,(R Z4651 u112 112),Z546,Z546⟩,⟨(R u84 Z1428 84),(R (R Z5288 u45 45) u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2408,(R Z5808 u107 107),Z2408,Z2408⟩,⟨Z3632,Z7338,Z3632,Z3632⟩⟩,⟨⟨Z771,Z4787,Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5389 u63 63) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 Z6035 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3923,(R Z7763 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4271,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z4939,Z1023,Z1023⟩,⟨Z1919,Z5605,Z1919,Z1919⟩,⟨(R u121 Z3057 121),(R Z6808 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5196,Z1222,Z1222⟩,⟨(R Z2078 u112 112),(R (R Z5717 u45 45) u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3427,Z7195,Z3427,Z3427⟩⟩,⟨⟨(R u74 Z584 74),Z4688,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u93 Z1487 93),Z5310,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2479 u64 64),(R Z5825 u45 45),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3677,Z7463,Z3677,Z3677⟩⟩,⟨⟨(R Z806 u112 112),Z4827,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u106 Z1743 106),Z5405,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u126 Z2800 126),(R u61 Z6219 61),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4856,Z882,Z882⟩,⟨Z1790,Z5440,Z1790,Z1790⟩,⟨Z2859,(R u61 Z6435 61),Z2859,Z2859⟩⟩,⟨⟨Z270,Z4302,Z270,Z270⟩,⟨Z1106,(R Z4984 u112 112),Z1106,Z1106⟩,⟨Z1963,(R Z5635 u112 112),Z1963,Z1963⟩,⟨Z3243,Z6866,Z3243,Z3243⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4547,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R Z5243 u53 53),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨(R (R Z2212 u41 41) u59 59),Z5740,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3528,(R Z7249 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u74 Z679 74),(R Z4730 u63 63),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2602 116),(R (R (R Z5849 u53 53) u63 63) u112 112),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3780,Z7614,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4205,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z4883 u112 112),Z909,Z909⟩,⟨Z1829,(R Z5486 u45 45),Z1829,Z1829⟩,⟨Z2888,(R u61 Z6635 61),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4348,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5021 u45 45) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5661,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3294 126),Z6926,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z499,(R (R Z4635 u45 45) u53 53),Z499,Z499⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨(R u106 Z2284 106),(R (R (R Z5795 u45 45) u63 63) u107 107),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3579,Z7275,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R Z4750 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,Z5367,Z1642,Z1642⟩,⟨(R u116 Z2694 116),(R Z5868 u63 63),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3860,(R Z7741 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4248,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4902 u63 63),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1871,(R Z5590 u45 45),Z1871,Z1871⟩,⟨Z2928,Z6760,Z2928,Z2928⟩⟩,⟨⟨Z334,(R Z4442 u112 112),Z334,Z334⟩,⟨Z1202,(R (R Z5041 u63 63) u112 112),Z1202,Z1202⟩,⟨Z2047,(R Z5691 u112 112),Z2047,Z2047⟩,⟨Z3353,Z7011,Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4666 u112 112),Z564,Z564⟩,⟨Z1432,(R Z5292 u112 112),Z1432,Z1432⟩,⟨Z2443,(R (R (R Z5813 u53 53) u63 63) u107 107),Z2443,Z2443⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z777,(R Z4792 u112 112),Z777,Z777⟩,⟨(R u65 Z1695 65),(R (R Z5393 u45 45) u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2746,(R u61 Z6055 61),Z2746,Z2746⟩,⟨Z3963,Z7798,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4281 u45 45),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1053,(R Z4944 u45 45),Z1053,Z1053⟩,⟨Z1923,(R (R Z5618 u107 107) u112 112),Z1923,Z1923⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6814,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4484 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),(R Z5201 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2082 u112 112),(R Z5722 u107 107),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3439,Z7211,Z3439,Z3439⟩⟩,⟨⟨Z591,Z4698,Z591,Z591⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5315,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z5830 u45 45),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7479,Z3716,Z3716⟩⟩,⟨⟨(R Z810 u112 112),Z4832,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1750,Z5409,Z1750,Z1750⟩,⟨(R u126 Z2809 126),(R u61 Z6275 61),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4023 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4095 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R Z4870 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),(R Z5450 u53 53),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2864,(R u61 Z6515 61),Z2864,Z2864⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨Z1114,Z4988,Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z5640,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3247,Z6901,Z3247,Z3247⟩⟩,⟨⟨(R u74 Z477 74),(R (R Z4594 u107 107) u112 112),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u74 Z1328 74),Z5247,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2247,(R Z5746 u63 63),Z2247,Z2247⟩,⟨Z3534,(R Z7254 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4735,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u93 Z1595 93),(R Z5351 u63 63),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z5855,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3823,(R Z7689 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z4887 u112 112),Z935,Z935⟩,⟨(R Z1839 u52 52),(R (R Z5490 u53 53) u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R u61 Z6679 61),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5027 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R (R Z5676 u53 53) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3315 u112 112),(R Z6936 u28 28),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z515,(R Z4642 u45 45),Z515,Z515⟩,⟨Z1392,(R (R Z5278 u107 107) u112 112),Z1392,Z1392⟩,⟨Z2339,(R (R Z5800 u107 107) u112 112),Z2339,Z2339⟩,⟨Z3611,Z7283,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z4775 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u94 94),(R Z5372 u63 63),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5872 u63 63),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3864,(R Z7745 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4252 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z4926,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1900,Z5595,Z1900,Z1900⟩,⟨(R u121 Z2961 121),Z6785,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4454 u53 53),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,Z5049,Z1210,Z1210⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4671 u63 63) u112 112),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1436,(R (R Z5297 u63 63) u112 112),Z1436,Z1436⟩,⟨(R Z2451 u112 112),(R (R Z5817 u45 45) u112 112),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3653,(R Z7444 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z785,Z4796,Z785,Z785⟩,⟨(R u65 Z1703 65),(R Z5397 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,(R u61 Z6079 61),Z2758,Z2758⟩,⟨Z3982,Z7823,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4286 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),Z4949,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1931,(R Z5622 u107 107),Z1931,Z1931⟩,⟨(R u116 Z3102 116),(R Z6840 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R Z4498 u53 53),(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z5726 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3456,Z7218,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z631 93),(R Z4710 u53 53),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,Z5321,Z1558,Z1558⟩,⟨(R u121 Z2548 121),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,(R Z7522 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z843 65),(R Z4837 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1755 106),(R Z5413 u53 53),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 Z2816 126),(R u61 Z6315 61),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4034 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z4875 u63 63) u107 107),Z897,Z897⟩,⟨(R Z1817 u107 107),(R Z5460 u53 53),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2869,(R u61 (R Z6551 u28 28) 61),Z2869,Z2869⟩⟩,⟨⟨Z292,(R Z4312 u63 63),Z292,Z292⟩,⟨(R Z1127 u94 94),(R Z4995 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5646 u63 63),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3257,Z6909,Z3257,Z3257⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4610 u107 107),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R (R Z1362 u25 25) u28 28),Z5253,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2251,(R Z5751 u63 63),Z2251,Z2251⟩,⟨Z3563,Z7264,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R Z4742 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5356 u112 112),Z1606,Z1606⟩,⟨(R u116 Z2643 116),(R (R Z5859 u53 53) u63 63),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3828,Z7707,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4224 u45 45),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),Z4891,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1856 116),(R Z5498 u63 63),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2911 116),Z6748,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4365 u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5033 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5681 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4647 u45 45) u63 63),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1424,(R (R Z5284 u63 63) u107 107),Z1424,Z1424⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5804 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3617,Z7289,Z3617,Z3617⟩⟩,⟨⟨Z758,(R Z4780 u53 53),Z758,Z758⟩,⟨(R Z1658 u94 94),(R Z5385 u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z5995 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3881,(R Z7754 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4263,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4933 u53 53),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1908,(R Z5600 u45 45),Z1908,Z1908⟩,⟨(R u121 Z3045 121),Z6790,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4463,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z5054,Z1217,Z1217⟩,⟨Z2068,(R (R Z5704 u53 53) u63 63),Z2068,Z2068⟩,⟨Z3390,Z7189,Z3390,Z3390⟩⟩,⟨⟨(R u74 Z576 74),Z4682,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u84 Z1440 84),Z5305,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2463,(R (R Z5821 u45 45) u112 112),Z2463,Z2463⟩,⟨Z3668,(R Z7449 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z796,(R Z4806 u112 112),Z796,Z796⟩,⟨Z1718,(R Z5401 u112 112),Z1718,Z1718⟩,⟨(R Z2767 u125 125),(R u61 (R Z6195 u28 28) 61),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3990,Z7843,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4291,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4958 u45 45),Z1077,Z1077⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5626 u45 45),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z3114 116),(R Z6845 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4509 u63 63),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5216,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5730 u45 45),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3489,Z7226,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z641 93),(R Z4716 u53 53),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1580 93),Z5325,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2560,(R (R Z5839 u53 53) u112 112),Z2560,Z2560⟩,⟨Z3759,Z7557,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),Z4843,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5417 u63 63),Z1761,Z1761⟩,⟨Z2831,(R u61 Z6347 61),Z2831,Z2831⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4851 u45 45),Z864,Z864⟩,⟨Z1782,Z5437,Z1782,Z1782⟩,⟨Z2854,(R u61 Z6387 61),Z2854,Z2854⟩⟩,⟨⟨Z267,(R Z4299 u53 53),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z4979,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,(R (R Z5631 u45 45) u63 63),Z1957,Z1957⟩,⟨(R u126 Z3201 126),Z6859,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4539 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5238 u107 107),Z1288,Z1288⟩,⟨Z2198,(R Z5736 u112 112),Z2198,Z2198⟩,⟨Z3505,Z7244,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4724,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1586,(R Z5344 u45 45),Z1586,Z1586⟩,⟨(R u116 Z2589 116),(R (R Z5846 u63 63) u112 112),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3764,Z7607,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4191,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4880 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,(R Z5482 u45 45),Z1823,Z1823⟩,⟨Z2876,(R u61 Z6587 61),Z2876,Z2876⟩⟩,⟨⟨Z297,(R Z4338 u45 45),Z297,Z297⟩,⟨(R u7 Z1141 7),Z5006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5652 u63 63),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3263 u125 125),(R Z6922 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z4621 u45 45) u112 112),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1378,(R Z5260 u45 45),Z1378,Z1378⟩,⟨Z2262,(R (R (R Z5792 u45 45) u53 53) u107 107),Z2262,Z2262⟩,⟨Z3570,Z7271,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R Z4747 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5364 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z5864 u53 53),Z2652,Z2652⟩,⟨Z3854,(R Z7734 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4243,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z4898 u53 53),Z969,Z969⟩,⟨(R u116 Z1863 116),(R Z5507 u63 63),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2921 116),(R Z6754 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4438 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R (R Z5038 u53 53) u112 112),Z1191,Z1191⟩,⟨Z2041,(R Z5687 u112 112),Z2041,Z2041⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4654 u112 112),Z551,Z551⟩,⟨(R u84 Z1429 84),(R Z5289 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z5810 u63 63) u107 107),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3633,(R Z7357 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z774,Z4788,Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R Z5390 u45 45) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R u61 Z6039 61),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3927,(R Z7765 u28 28),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4272,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u29 29),Z4940,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1920,Z5606,Z1920,Z1920⟩,⟨(R u121 Z3059 121),Z6810,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4481 u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1223,Z5197,Z1223,Z1223⟩,⟨Z2079,(R (R Z5718 u107 107) u112 112),Z2079,Z2079⟩,⟨Z3428,Z7198,Z3428,Z3428⟩⟩,⟨⟨(R u74 Z585 74),(R Z4689 u63 63),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u93 Z1490 93),(R Z5311 u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5826 u45 45),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3679,Z7469,Z3679,Z3679⟩⟩,⟨⟨(R Z807 u112 112),(R Z4829 u107 107),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1744,Z5406,Z1744,Z1744⟩,⟨(R u126 Z2803 126),(R u61 Z6247 61),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4018 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4086 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,Z4857,Z883,Z883⟩,⟨Z1792,Z5441,Z1792,Z1792⟩,⟨Z2860,(R u61 Z6471 61),Z2860,Z2860⟩⟩,⟨⟨Z285,Z4303,Z285,Z285⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨(R Z1971 u110 110),(R Z5636 u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3244,Z6874,Z3244,Z3244⟩⟩,⟨⟨(R u74 Z472 74),Z4548,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5244,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2213 u41 41) u59 59),Z5741,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3530,(R Z7250 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z680,(R Z4731 u63 63),Z680,Z680⟩,⟨(R u93 Z1591 93),(R Z5348 u53 53),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2611 u122 122),(R Z5850 u112 112),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3782,Z7623,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z4884 u112 112),Z915,Z915⟩,⟨Z1831,(R (R Z5487 u45 45) u63 63),Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R u61 Z6639 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5022 u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5662 u63 63),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3301 126),Z6927,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z503,(R Z4638 u45 45),Z503,Z503⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z5796 u107 107) u112 112),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3606,Z7277,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),Z4768,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5369 u53 53),Z1649,Z1649⟩,⟨(R u116 Z2695 116),(R Z5869 u53 53),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4249 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4903 u63 63),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1893 u45 45),(R Z5591 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2955 121),Z6761,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4446,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R Z5043 u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,(R (R Z5692 u63 63) u112 112),Z2048,Z2048⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),(R Z4667 u112 112),(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨Z1433,(R (R Z5294 u53 53) u112 112),Z1433,Z1433⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5814 u107 107),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3647,Z7419,Z3647,Z3647⟩⟩,⟨⟨Z778,Z4793,Z778,Z778⟩,⟨(R u65 Z1698 65),(R Z5394 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2748,(R u61 Z6059 61),Z2748,Z2748⟩,⟨Z3967,Z7799,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4282 u45 45),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1054 93),(R Z4945 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,(R Z5619 u107 107),Z1924,Z1924⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z6829 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4486 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5202,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5723 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3452,Z7212,Z3452,Z3452⟩⟩,⟨⟨Z597,Z4702,Z597,Z597⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5316,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z5831 u45 45) u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z7491 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R Z4834 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z5410,Z1751,Z1751⟩,⟨(R u126 Z2812 126),(R u61 Z6299 61),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4024 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R (R Z4872 u53 53) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨Z2865,(R u61 (R Z6535 u28 28) 61),Z2865,Z2865⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨(R Z1123 u94 94),Z4989,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1976 u110 110),Z5641,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3254,Z6902,Z3254,Z3254⟩⟩,⟨⟨(R u74 Z478 74),(R Z4598 u107 107),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5249 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2248,(R Z5748 u53 53),Z2248,Z2248⟩,⟨Z3545,(R Z7256 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4738,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,Z5352,Z1597,Z1597⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z5856 u63 63),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3824,(R Z7690 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z4888 u63 63) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1847 116),(R (R Z5493 u63 63) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2905 116),(R u61 Z6691 61),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4358,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5028 u63 63) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5678 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z6941,Z3317,Z3317⟩⟩,⟨⟨Z522,(R Z4643 u45 45),Z522,Z522⟩,⟨Z1393,(R Z5280 u107 107),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5801 u63 63) u107 107) u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3613,Z7284,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z4776 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),(R (R Z5382 u45 45) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2700 116),(R u61 Z5963 61),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3866,(R Z7749 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4254,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4929 u45 45),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,Z5596,Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z6786,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4455 u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R Z5050 u63 63),Z1212,Z1212⟩,⟨Z2053,(R Z5701 u63 63),Z2053,Z2053⟩,⟨Z3385,Z7181,Z3385,Z3385⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4672 u63 63) u112 112),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1437 84),(R Z5299 u53 53),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5818 u45 45) u112 112),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3656,(R Z7445 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z787,Z4797,Z787,Z787⟩,⟨(R u65 Z1704 65),(R Z5398 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,(R u61 Z6083 61),Z2761,Z2761⟩,⟨Z3985,Z7824,Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4287 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z4950,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1937,(R Z5623 u107 107),Z1937,Z1937⟩,⟨Z3103,(R Z6841 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4502,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5207 u63 63),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2128 121),(R Z5727 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩,⟨⟨Z632,(R Z4711 u53 53),Z632,Z632⟩,⟨Z1559,Z5322,Z1559,Z1559⟩,⟨(R u121 Z2550 121),(R Z5835 u45 45),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3755,Z7541,Z3755,Z3755⟩⟩,⟨⟨(R u65 Z845 65),Z4838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1756 106),(R (R Z5414 u53 53) u63 63),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 Z2818 126),(R u61 Z6323 61),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4036 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R (R Z4876 u45 45) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨Z2872,(R u61 (R Z6555 u28 28) 61),Z2872,Z2872⟩⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨(R Z1128 u94 94),(R Z4998 u53 53),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5648 u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3258 u125 125),Z6911,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4614 u107 107),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5254 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2252,(R Z5752 u63 63),Z2252,Z2252⟩,⟨Z3564,Z7266,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4743 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5359 u53 53),Z1614,Z1614⟩,⟨(R u116 Z2644 116),Z5860,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3829,Z7714,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4227 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z4892,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1858 116),(R Z5502 u63 63),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2912,Z6749,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z327 71),(R Z4366 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5034 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,(R (R Z5683 u45 45) u53 53),Z2024,Z2024⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4648 u45 45) u63 63),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1425 84),(R (R Z5285 u45 45) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),(R Z5805 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3618,Z7298,Z3618,Z3618⟩⟩,⟨⟨Z764,Z4782,Z764,Z764⟩,⟨Z1659,(R (R Z5386 u53 53) u107 107),Z1659,Z1659⟩,⟨(R u116 Z2706 116),(R u61 Z6003 61),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3895,(R Z7755 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4264,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4935,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1909,(R Z5601 u112 112),Z1909,Z1909⟩,⟨(R u121 Z3046 121),Z6799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4466 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R Z5055 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2069,Z5705,Z2069,Z2069⟩,⟨Z3410,(R Z7192 u28 28),Z3410,Z3410⟩⟩,⟨⟨Z577,Z4683,Z577,Z577⟩,⟨Z1443,(R Z5306 u63 63),Z1443,Z1443⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5822 u45 45) u63 63) u112 112),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3672,(R Z7450 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z798,Z4807,Z798,Z798⟩,⟨Z1724,(R (R Z5402 u63 63) u112 112),Z1724,Z1724⟩,⟨(R Z2769 u125 125),(R u61 Z6199 61),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3998,Z7845,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z4959 u112 112),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5627 u45 45),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z3115 116),(R Z6847 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4510 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z5731 u45 45) u63 63),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3495,(R Z7228 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4718 u53 53) u63 63),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),(R Z5326 u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z5841 u112 112),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3760,(R Z7590 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z853 65),(R Z4845 u53 53),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z5431,Z1768,Z1768⟩,⟨Z2832,(R u61 (R Z6363 u28 28) 61),Z2832,Z2832⟩,(R Z4046 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4062,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,(R Z4852 u112 112),Z871,Z871⟩,⟨Z1787,Z5438,Z1787,Z1787⟩,⟨Z2855,(R u61 (R Z6411 u28 28) 61),Z2855,Z2855⟩⟩,⟨⟨Z268,(R Z4300 u53 53),Z268,Z268⟩,⟨Z1103,(R Z4982 u107 107),Z1103,Z1103⟩,⟨Z1960,(R Z5632 u112 112),Z1960,Z1960⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z6864,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u74 Z467 74),Z4542,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5239 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2207,(R (R Z5737 u63 63) u112 112),Z2207,Z2207⟩,⟨Z3519,Z7247,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4727 u63 63),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1588,(R Z5345 u112 112),Z1588,Z1588⟩,⟨(R u116 Z2598 116),(R (R Z5847 u53 53) u112 112),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3776,Z7608,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4881 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R Z5483 u45 45),Z1825,Z1825⟩,⟨Z2877,(R u61 Z6599 61),Z2877,Z2877⟩⟩,⟨⟨Z298,(R Z4342 u112 112),Z298,Z298⟩,⟨(R u7 Z1143 7),Z5010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5655 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3291 126),Z6924,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z496,(R (R Z4624 u45 45) u112 112),Z496,Z496⟩,⟨Z1381,(R Z5261 u112 112),Z1381,Z1381⟩,⟨(R u106 Z2282 106),(R (R Z5793 u45 45) u107 107),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3572,Z7273,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),Z4748,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z5365 u45 45),Z1638,Z1638⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3858,(R Z7736 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z4899 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1864 116),Z5587,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2923 116),Z6756,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4439 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R Z5039 u112 112),Z1197,Z1197⟩,⟨Z2042,(R (R Z5689 u53 53) u112 112),Z2042,Z2042⟩,⟨Z3351,(R Z6996 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z553,(R (R Z4659 u53 53) u112 112),Z553,Z553⟩,⟨Z1430,(R Z5290 u45 45),Z1430,Z1430⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z5811 u53 53) u107 107),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3635,(R Z7401 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z775,(R Z4790 u107 107),Z775,Z775⟩,⟨(R u65 Z1692 65),(R Z5391 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R u61 Z6043 61),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨(R Z3939 u107 107),Z7778,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4278 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1046 u53 53),Z4941,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1921,(R Z5607 u63 63),Z1921,Z1921⟩,⟨(R Z3069 u107 107),Z6811,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4482 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5199 u107 107),Z1224,Z1224⟩,⟨(R Z2080 u112 112),(R Z5719 u107 107),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3433,Z7199,Z3433,Z3433⟩⟩,⟨⟨(R u74 Z587 74),(R Z4691 u63 63),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5312 u63 63),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z5827 u45 45) u63 63),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7470,Z3689,Z3689⟩⟩,⟨⟨(R Z808 u112 112),(R Z4830 u45 45),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u106 Z1746 106),(R Z5407 u63 63),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2806 126),(R u61 (R Z6255 u28 28) 61),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4021 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4093 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R Z4868 u45 45) u107 107),Z884,Z884⟩,⟨Z1794,(R Z5442 u63 63),Z1794,Z1794⟩,⟨Z2862,(R u61 (R Z6495 u28 28) 61),Z2862,Z2862⟩⟩,⟨⟨Z286,Z4304,Z286,Z286⟩,⟨Z1109,Z4986,Z1109,Z1109⟩,⟨(R Z1972 u110 110),(R (R Z5637 u63 63) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3245,Z6878,Z3245,Z3245⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4551 u63 63),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u74 Z1317 74),Z5245,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2214 u59 59),(R Z5742 u63 63),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3531,(R Z7252 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u74 Z683 74),(R Z4732 u63 63),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u93 Z1592 93),Z5349,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2613,(R (R Z5851 u63 63) u112 112),Z2613,Z2613⟩,⟨Z3783,Z7627,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4207,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z4885 u53 53) u112 112),Z917,Z917⟩,⟨Z1833,(R Z5488 u112 112),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 Z6651 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4353 u53 53),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5025 u53 53) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R (R Z5672 u45 45) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3303 126),Z6929,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z509,(R Z4639 u45 45),Z509,Z509⟩,⟨Z1390,(R Z5267 u63 63),Z1390,Z1390⟩,⟨Z2334,(R (R (R Z5798 u53 53) u107 107) u112 112),Z2334,Z2334⟩,⟨Z3609,Z7278,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),Z4771,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,Z5370,Z1651,Z1651⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5870 u53 53) u63 63),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3862,(R Z7743 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4250 u63 63),Z88,Z88⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4921,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1898,Z5592,Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z6763,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4447,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5045,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2049,Z5696,Z2049,Z2049⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4668 u112 112),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u84 Z1434 84),(R Z5295 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5815 u63 63) u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3649,Z7420,Z3649,Z3649⟩⟩,⟨⟨Z779,Z4794,Z779,Z779⟩,⟨(R u65 Z1700 65),(R Z5395 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2749,(R u61 (R Z6063 u28 28) 61),Z2749,Z2749⟩,⟨(R Z3971 u63 63),Z7808,(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩⟩,⟨⟨⟨Z189,(R Z4283 u45 45),Z189,Z189⟩,⟨Z1056,Z4946,Z1056,Z1056⟩,⟨Z1925,(R Z5620 u107 107),Z1925,Z1925⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6835,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z386,Z4490,Z386,Z386⟩,⟨Z1228,(R Z5204 u53 53),Z1228,Z1228⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5724 u63 63) u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3454,Z7214,Z3454,Z3454⟩⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5319 u45 45),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2544 121),(R (R Z5832 u45 45) u53 53),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3719,Z7506,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),Z4835,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),(R Z5411 u63 63),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),(R u61 Z6307 61),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z4873 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u107 107),(R Z5456 u45 45),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2866,(R u61 (R Z6539 u28 28) 61),Z2866,Z2866⟩⟩,⟨⟨Z290,(R Z4310 u63 63),Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z4990 u63 63),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,(R Z5642 u63 63),Z1977,Z1977⟩,⟨Z3255,Z6905,Z3255,Z3255⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4602 u107 107),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1341,(R Z5250 u45 45),Z1341,Z1341⟩,⟨Z2249,(R (R Z5749 u53 53) u63 63),Z2249,Z2249⟩,⟨Z3546,Z7258,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4739,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,(R Z5354 u107 107),Z1598,Z1598⟩,⟨(R u116 Z2640 116),(R Z5857 u53 53),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3825,(R Z7692 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4218 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4889,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1849,Z5496,Z1849,Z1849⟩,⟨Z2908,(R Z6721 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z5029 u45 45) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R (R Z5679 u63 63) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,Z6942,Z3318,Z3318⟩⟩,⟨⟨Z525,(R Z4644 u45 45),Z525,Z525⟩,⟨Z1421,(R Z5282 u107 107),Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5802 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3615,Z7286,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R Z4777 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u94 94),(R (R Z5383 u107 107) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z5971 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3868,(R Z7750 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4256,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4930 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1903,(R Z5597 u63 63),Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z6788,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5052 u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R Z5702 u53 53),Z2057,Z2057⟩,⟨Z3386,Z7184,Z3386,Z3386⟩⟩,⟨⟨(R u74 Z574 74),Z4674,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1438 84),Z5301,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,(R (R (R Z5819 u45 45) u53 53) u112 112),Z2459,Z2459⟩,⟨Z3658,(R Z7446 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z790,(R Z4798 u63 63),Z790,Z790⟩,⟨Z1706,(R (R Z5399 u53 53) u112 112),Z1706,Z1706⟩,⟨Z2764,(R u61 Z6087 61),Z2764,Z2764⟩,⟨Z3986,Z7827,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z4951 u63 63),Z1072,Z1072⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5624 u63 63) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z3105 116),(R Z6843 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4506,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1270 121),Z5210,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),(R (R Z5728 u45 45) u53 53),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3469,Z7222,Z3469,Z3469⟩⟩,⟨⟨(R u93 Z635 93),(R Z4714 u53 53),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5323 u53 53),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 Z2551 121),(R (R Z5836 u45 45) u63 63),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,Z7547,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z847 65),(R Z4840 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5415,Z1757,Z1757⟩,⟨Z2821,(R u61 Z6331 61),Z2821,Z2821⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4877 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,(R (R Z5473 u45 45) u107 107),Z1819,Z1819⟩,⟨Z2873,(R u61 (R Z6559 u28 28) 61),Z2873,Z2873⟩⟩,⟨⟨Z294,Z4322,Z294,Z294⟩,⟨(R u7 Z1135 7),Z4999,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5649 u53 53) u63 63),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3259 u125 125),Z6912,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4616 u107 107),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5255,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2259,(R (R (R Z5789 u45 45) u107 107) u112 112),Z2259,Z2259⟩,⟨Z3566,Z7267,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R Z4744 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5360,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z5861 u63 63),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3830,Z7723,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4231,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z947 84),(R Z4893 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1860 116),(R Z5503 u53 53),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2913,Z6750,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z328 71),Z4422,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5035 u45 45) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5684 u45 45),Z2030,Z2030⟩,⟨Z3333,Z6979,Z3333,Z3333⟩⟩,⟨⟨(R Z544 u107 107),(R Z4649 u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1426,(R Z5286 u45 45),Z1426,Z1426⟩,⟨Z2401,(R (R Z5806 u63 63) u107 107),Z2401,Z2401⟩,⟨Z3619,Z7308,Z3619,Z3619⟩⟩,⟨⟨Z765,(R Z4783 u63 63),Z765,Z765⟩,⟨(R u1 Z1663 1),(R Z5387 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R u61 Z6011 61),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3911,(R Z7759 u28 28),Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4266,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4936 u63 63),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1911,Z5602,Z1911,Z1911⟩,⟨(R u121 Z3048 121),Z6801,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4467 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),(R Z5056 u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2072,(R Z5706 u63 63),Z2072,Z2072⟩,⟨Z3422,Z7193,Z3422,Z3422⟩⟩,⟨⟨Z581,Z4686,Z581,Z581⟩,⟨(R u93 Z1484 93),(R Z5308 u53 53),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5823 u45 45),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3674,(R Z7452 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z801,(R Z4809 u53 53),Z801,Z801⟩,⟨(R Z1734 u42 42),Z5403,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2770 u125 125),(R u61 Z6203 61),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4960,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5628 u45 45) u53 53),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3116,Z6852,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z427 65),(R Z4512 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5221 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5732 u112 112),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3498,Z7234,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z4719 u53 53) u63 63),Z647,Z647⟩,⟨(R u93 Z1582 93),Z5340,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z5842 u63 63) u112 112),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3761,(R Z7592 u28 28),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z854 65),Z4846,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5432,Z1771,Z1771⟩,⟨(R Z2848 u53 53),(R u61 Z6375 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4070,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R Z4855 u53 53),Z873,Z873⟩,⟨Z1788,(R Z5439 u53 53),Z1788,Z1788⟩,⟨Z2856,(R u61 Z6423 61),Z2856,Z2856⟩⟩,⟨⟨Z269,Z4301,Z269,Z269⟩,⟨Z1105,(R Z4983 u45 45),Z1105,Z1105⟩,⟨Z1962,(R (R Z5634 u53 53) u112 112),Z1962,Z1962⟩,⟨Z3242,Z6865,Z3242,Z3242⟩⟩,⟨⟨(R u74 Z469 74),Z4546,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R Z5240 u112 112),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z5739 u53 53),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3522,(R Z7248 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4728 u63 63),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1589,Z5346,Z1589,Z1589⟩,⟨(R u116 Z2599 116),(R (R Z5848 u53 53) u112 112),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3778,Z7613,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z4882 u45 45) u63 63),Z908,Z908⟩,⟨Z1827,(R Z5485 u45 45),Z1827,Z1827⟩,⟨Z2878,(R u61 Z6603 61),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),Z4346,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5011 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5656 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3292 126),Z6925,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z497,(R Z4627 u45 45),Z497,Z497⟩,⟨Z1387,Z5262,Z1387,Z1387⟩,⟨(R u106 Z2283 106),(R (R Z5794 u45 45) u107 107),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3575,Z7274,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),Z4749,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5366 u112 112),Z1640,Z1640⟩,⟨Z2665,(R Z5867 u63 63),Z2665,Z2665⟩,⟨Z3859,(R Z7737 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4247,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z998 84),Z4901,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1866,(R Z5589 u107 107),Z1866,Z1866⟩,⟨Z2924,Z6757,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z333 71),(R Z4440 u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,(R Z5040 u112 112),Z1198,Z1198⟩,⟨Z2044,(R Z5690 u112 112),Z2044,Z2044⟩,⟨Z3352,(R Z6997 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4662 u112 112),Z555,Z555⟩,⟨(R u84 Z1431 84),(R (R Z5291 u45 45) u63 63),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2441,(R (R Z5812 u53 53) u107 107),Z2441,Z2441⟩,⟨Z3642,Z7407,Z3642,Z3642⟩⟩,⟨⟨Z776,(R Z4791 u45 45),Z776,Z776⟩,⟨(R u65 Z1694 65),(R Z5392 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2713 116),(R u61 Z6047 61),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z3947 u112 112),Z7787,(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4279 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1051 93),(R Z4943 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1922,(R (R Z5617 u45 45) u107 107),Z1922,Z1922⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4483 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z5200 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2081 u112 112),(R (R Z5721 u53 53) u107 107),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3437,(R Z7205 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z588 74),(R Z4692 u63 63),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5314,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z5829 u45 45),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,Z7471,Z3696,Z3696⟩⟩,⟨⟨(R Z809 u112 112),(R Z4831 u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u106 Z1749 106),(R Z5408 u53 53),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u126 Z2807 126),(R u61 Z6271 61),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4094 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R (R Z4869 u107 107) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,(R Z5447 u112 112),Z1803,Z1803⟩,⟨Z2863,(R u61 Z6507 61),Z2863,Z2863⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨Z1112,(R Z4987 u53 53),Z1112,Z1112⟩,⟨(R Z1974 u110 110),(R Z5639 u53 53),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3246,Z6880,Z3246,Z3246⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4590 u45 45) u107 107),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u74 Z1322 74),(R Z5246 u63 63),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨Z3533,(R Z7253 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u74 Z689 74),Z4734,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u93 Z1594 93),Z5350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,(R (R Z5852 u63 63) u112 112),Z2632,Z2632⟩,⟨Z3789,Z7673,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R Z4886 u112 112),Z932,Z932⟩,⟨Z1836,(R Z5489 u112 112),Z1836,Z1836⟩,⟨(R (R Z2902 u54 54) u64 64),(R u61 Z6675 61),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4354 u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5026 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R (R Z5673 u107 107) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3305 126),Z6934,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z514,(R Z4640 u45 45),Z514,Z514⟩,⟨Z1391,(R (R Z5277 u45 45) u107 107),Z1391,Z1391⟩,⟨Z2336,(R (R Z5799 u107 107) u112 112),Z2336,Z2336⟩,⟨Z3610,Z7282,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),Z4772,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,Z5371,Z1652,Z1652⟩,⟨(R u116 Z2697 116),(R (R Z5871 u53 53) u63 63),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3863,(R Z7744 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4251 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4924,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1899,(R Z5594 u53 53),Z1899,Z1899⟩,⟨(R u121 Z2957 121),(R Z6783 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4450,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R Z5046 u63 63),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2050,(R Z5697 u63 63),Z2050,Z2050⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4670 u63 63) u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1435 84),(R Z5296 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5816 u63 63) u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3651,Z7440,Z3651,Z3651⟩⟩,⟨⟨Z780,(R Z4795 u53 53),Z780,Z780⟩,⟨(R u65 Z1701 65),(R (R Z5396 u45 45) u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2755,(R u61 Z6075 61),Z2755,Z2755⟩,⟨Z3974,Z7814,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z194,(R Z4285 u112 112),Z194,Z194⟩,⟨(R u93 Z1058 93),(R Z4948 u53 53),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1928,(R (R Z5621 u53 53) u107 107),Z1928,Z1928⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6839 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4494,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5205,Z1232,Z1232⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5725 u45 45) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3455,(R Z7217 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z628 93),(R Z4706 u63 63),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1553,(R Z5320 u112 112),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R (R Z5833 u45 45) u53 53),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,Z7509,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),Z4836,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),(R Z5412 u53 53),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2815 126),(R u61 (R Z6311 u28 28) 61),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z4874 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u107 107),Z5458,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,(R u61 (R Z6543 u28 28) 61),Z2868,Z2868⟩⟩,⟨⟨Z291,(R Z4311 u63 63),Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z4994 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3256,(R Z6907 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4604 u107 107),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨Z2250,Z5750,Z2250,Z2250⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),Z4740,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,(R Z5355 u45 45),Z1604,Z1604⟩,⟨(R u116 Z2642 116),(R Z5858 u53 53),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3827,(R Z7693 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4223 u45 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z4890 u53 53),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 Z1852 116),Z5497,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2910 116),Z6727,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4363,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5030 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R (R Z5680 u45 45) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z540,(R (R Z4646 u45 45) u63 63),Z540,Z540⟩,⟨(R u84 Z1422 84),(R Z5283 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5803 u53 53) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3616,Z7287,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),Z4779,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),(R Z5384 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R u61 (R Z5991 u28 28) 61),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3875,(R Z7751 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4262,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4931,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1905,(R Z5599 u107 107),Z1905,Z1905⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6789,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),(R (R Z5053 u53 53) u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,(R Z5703 u53 53),Z2059,Z2059⟩,⟨Z3388,Z7187,Z3388,Z3388⟩⟩,⟨⟨(R u74 Z575 74),(R Z4679 u53 53),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1439,(R Z5302 u63 63),Z1439,Z1439⟩,⟨Z2461,(R (R Z5820 u45 45) u112 112),Z2461,Z2461⟩,⟨Z3665,(R Z7448 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z795,Z4800,Z795,Z795⟩,⟨Z1712,(R Z5400 u112 112),Z1712,Z1712⟩,⟨(R Z2766 u125 125),(R u61 Z6175 61),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3988,Z7829,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4290,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4953,Z1076,Z1076⟩,⟨(R Z1947 u54 54),(R (R Z5625 u45 45) u112 112),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u116 Z3106 116),(R Z6844 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4507,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1271 121),(R Z5214 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5729 u45 45),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z3471,Z7223,Z3471,Z3471⟩⟩,⟨⟨(R u93 Z637 93),(R Z4715 u53 53),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5324,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2556,(R (R Z5837 u45 45) u63 63),Z2556,Z2556⟩,⟨Z3757,Z7548,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1758 106),(R Z5416 u63 63),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2825,(R u61 Z6335 61),Z2825,Z2825⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z4878 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,(R (R Z5477 u53 53) u107 107),Z1820,Z1820⟩,⟨Z2874,(R u61 (R Z6567 u28 28) 61),Z2874,Z2874⟩⟩,⟨⟨Z295,Z4326,Z295,Z295⟩,⟨(R u7 Z1137 7),Z5000,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3260 u125 125),Z6913,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R (R Z4618 u63 63) u107 107),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5256,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2260,(R (R Z5790 u45 45) u107 107),Z2260,Z2260⟩,⟨Z3568,Z7268,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),Z4745,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z5862 u63 63),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3831,Z7729,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4237 u53 53),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z4895,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1861 116),(R Z5504 u53 53),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2916 116),Z6751,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4426,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5036 u112 112),Z1182,Z1182⟩,⟨Z2035,(R Z5685 u45 45),Z2035,Z2035⟩,⟨Z3335,(R Z6993 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),(R Z4650 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,(R Z5287 u45 45),Z1427,Z1427⟩,⟨Z2406,(R (R Z5807 u53 53) u107 107),Z2406,Z2406⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩,⟨⟨Z770,Z4786,Z770,Z770⟩,⟨(R u1 Z1666 1),(R Z5388 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 Z6015 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3915,(R Z7762 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z141,Z4267,Z141,Z141⟩,⟨(R u84 Z1017 84),Z4937,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R Z5604 u53 53),Z1914,Z1914⟩,⟨(R u121 Z3055 121),Z6802,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4470,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),Z5193,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2077 u112 112),(R Z5707 u63 63),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3425,Z7194,Z3425,Z3425⟩⟩,⟨⟨(R u74 Z583 74),Z4687,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u93 Z1485 93),(R (R Z5309 u53 53) u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5824 u45 45) u53 53),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3675,Z7461,Z3675,Z3675⟩⟩,⟨⟨Z805,Z4826,Z805,Z805⟩,⟨(R u106 Z1740 106),(R Z5404 u53 53),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2771 u125 125),(R u61 Z6215 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4297 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4962 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,(R Z5629 u45 45),Z1951,Z1951⟩,⟨(R u116 Z3117 116),Z6856,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4530,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5235,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2194,(R Z5733 u112 112),Z2194,Z2194⟩,⟨Z3500,(R Z7238 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4722,Z652,Z652⟩,⟨(R u93 Z1583 93),Z5341,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5844 u112 112),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3762,(R Z7593 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5435 u45 45),Z1773,Z1773⟩,⟨(R (R Z2851 u53 53) u63 63),(R u61 Z6379 61),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30941 ok30941)
