import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560226086891635212320) (lf 90117)) (node (lf 14966841503) (lf 8043645190834743672856) (lf 14966841503) (lf 14966841503)) (node (lf 12953559217) (lf 918839889582620730) (lf 12953559217) (lf 12953559217)) (node (lf 1153045214564843680) (lf 134705744511046) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13490004101) (lf 123151744991243) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 954863182198259740) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 136352327729216) (lf 114912455598217) (lf 114912455598217)) (node (lf 663601) (lf 7453223270889304653832) (lf 663601) (lf 663601))) (node (node (lf 14026940557) (lf 981886979388424203) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1116998272247857216) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 14362329174) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 7674566187574735667212) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (node (lf 2039991) (lf 117659824472116) (lf 2039991) (lf 2039991)) (node (lf 12691900401952093700120) (lf 1103469879971020826) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3211569) (lf 792716002487304214) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3383707) (lf 1044926379994955814) (lf 1204359)) (node (lf 123705863905425) (lf 1008918476918358040) (lf 123705863905425) (lf 123705863905425)) (node (lf 1017928978064244931) (lf 1117004870257147962) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798886) (lf 7231754255613330292744) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887580933094851559428) (lf 117659288002646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450121) (lf 900825483422728220) (lf 1450121) (lf 1450121)) (node (lf 13758980291) (lf 119860189937736) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 12885426187) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1117015864433901664) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 136354877866086) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 675621312663830548) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 954846689523630104) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 7822257256844736544822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 990912328639266970) (lf 1103492970118201376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522875) (lf 7010483408616565243930) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 864774700399067160) (lf 936853181466984510) (lf 2483134469)) (node (lf 15235063971) (lf 119856968712216) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965060) (lf 136351925076026) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274569) (lf 8191020976244990836744) (lf 7047274569) (lf 7047274569))) (node (node (lf 385055) (lf 981883680853491723) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 981901273039798300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 15034056800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986667575) (lf 1044909887320539144) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235091) (lf 123158993305611) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 7084387492795500675124) (lf 12148170901) (lf 12148170901)) (node (lf 52232641372183) (lf 1103496267042521096) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 7010510426915794632724) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 6862999526919656341528) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559213) (lf 864791192469504054) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 1103486373450989606) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227975) (lf 7453223284083444187168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 11543830556) (lf 999913472794427462) (lf 1105927)) (node (lf 810742502000967812) (lf 136350985551900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 8043735284817523802176) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857051963562) (lf 7231817306008113594376) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 954863182198259723) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 16643981340) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 7453151215494289850380) (lf 2105533) (lf 2105533))) (node (node (lf 84023517438318590189256710) (lf 1008923973335646294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292327) (lf 864790092957876276) (lf 12819292327) (lf 12819292327)) (node (lf 8120885321) (lf 1103469879568367636) (lf 8120885321) (lf 8120885321)) (node (lf 3293473) (lf 8781587009179482718228) (lf 3293473) (lf 3293473))) (node (node (lf 6375612447) (lf 8264961083723387158552) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 8265105215404137693238) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1004422578034032798) (lf 1103496269726875696) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359067) (lf 8781442900588476366880) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 747687702794911780) (lf 155659)) (node (lf 18143888220177) (lf 9150449835259330035736) (lf 18143888220177) (lf 18143888220177)) (node (lf 17248559281) (lf 105565599039546) (lf 17248559281) (lf 17248559281)) (node (lf 1892579) (lf 1103509465611436106) (lf 1892579) (lf 1892579))) (node (node (lf 7379382255801213173892) (lf 126452897726492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450151) (lf 12214255644) (lf 1450151) (lf 1450151)) (node (lf 114362699776136) (lf 13691846728) (lf 114362699776136) (lf 114362699776136)) (node (lf 974899) (lf 7010510420318724866056) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 102263642112058) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 1035937877001551944) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 747674508655378444) (lf 3260675) (lf 3260675))) (node (node (lf 2214797335) (lf 16644137080) (lf 2214797335) (lf 2214797335)) (node (lf 2039989) (lf 9150566944242804670516) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275530) (lf 1103489671180615706) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3539327) (lf 8560145027595900534826) (lf 1335435)) (node (lf 1008894837821472912) (lf 8043735262827291246616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1459205866317692932) (lf 116560715481146) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777063) (lf 8559919828922833928200) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95117487743109) (lf 136350985674872) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044931881714614408) (lf 12885426204) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698504387) (lf 126457259802696) (lf 14698504387) (lf 14698504387)) (node (lf 2007253) (lf 7674701293364533772296) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 105561572507659) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 126455380951142) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1103458883646619656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 10200776728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399583387) (lf 8486340043499488362550) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1103475378200330276) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 8560009910810986151962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 112160386777099) (lf 8560199081786545356862) (lf 4630814725)) (node (lf 12013887651) (lf 123155503644696) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 7822320312737077985344) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 6051207670890045292552) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 1035926879402246196) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1117009263874179100) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 16644669560) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 8560226073697495678984) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 13691314302) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 8264979113515059462196) (lf 1499191) (lf 1499191)) (node (lf 122060220809366) (lf 1103463281961631756) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195163) (lf 792714902975676436) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8043591147639215128600) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 900819989488533558) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 1103496269055787046) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 6494001599448057430048) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 98959536390155) (lf 8781695136252470034526) (lf 581639)) (node (lf 10847144907794593103878) (lf 954862082686615580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 954868682575216704) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 6051252706886319079432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 12081004596) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 136353669906516) (lf 5436465225) (lf 5436465225)) (node (lf 140753864720572) (lf 8781316788803793485836) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 118207768879251) (lf 117656804900950) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577388695) (lf 109963242962996) (lf 16577388695) (lf 16577388695)) (node (lf 8120967253) (lf 1103486372243030036) (lf 8120967253) (lf 8120967253)) (node (lf 3227941) (lf 6272613643467817746454) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 819738703521300504) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 119858981978166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 134702925660222) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539291) (lf 8560145022098342395936) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 1044925280483328036) (lf 548883)) (node (lf 53330676293661) (lf 8043681219631762702360) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 7822320309438543102010) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1103512765488545886) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 98967590330420) (lf 352267) (lf 352267)) (node (lf 1908903) (lf 900822184887795740) (lf 1908903) (lf 1908903)) (node (lf 1044949476249731208) (lf 116561655005256) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 112163071459339) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 963886880033259604) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 8560145011103226118156) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 1117019160485757030) (lf 1677893641) (lf 1677893641)) (node (lf 16711688345) (lf 1008905281033994292) (lf 16711688345) (lf 16711688345)) (node (lf 12765570287405265141786) (lf 1103509462390210586) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359031) (lf 909809593067552790) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 8560145030894435418160) (lf 1597603)) (node (lf 1008911880453030032) (lf 9150539907251877609496) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342661) (lf 9150548933142830039098) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996386) (lf 6051198663690790535176) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 918813498284261508) (lf 819754091852234763) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218878664867) (lf 963880277192015900) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 1117002667207360584) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7453367386077380771848) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (node (lf 6863008549520194945170) (lf 918834391621746740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 1103469878763061256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293455) (lf 8559982885914686996500) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 864785696656195608) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844221082) (lf 918839889314185270) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 134701180829732) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 7231979445490303877146) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 1008889888475185176) (lf 8781695118660283990078) (lf 13221568645)) (node (lf 1315079680977813508) (lf 136349643374616) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 98531217821735768226848774) (lf 900825487046672448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878283) (lf 675614715594063880) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695889) (lf 98964502642699) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 1117010363385823260) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 117661971955796) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 5903624713299868942348) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 1008922873824018516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1103478675124649996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391773) (lf 8191210134026410508308) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 9150395792063801491480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 7896161326730020814902) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162911) (lf 1103478677137915946) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178833) (lf 8560036935707285307424) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 102258473926667) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 12080021532) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 8265123235300205346880) (lf 7047028805) (lf 7047028805)) (node (lf 909417) (lf 720650711867850760) (lf 909417) (lf 909417))) (node (node (lf 3288473609) (lf 100064618856502) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 963870387358842934) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 119861129461846) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563509310) (lf 7231817308207136849932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 119855828156506) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1117004869854494772) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120868889) (lf 1103509461987557396) (lf 8120868889) (lf 8120868889)) (node (lf 3227943) (lf 8191075027137100775446) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 7822257240352062128152) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1103512763341062206) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342687) (lf 8191237162221244547104) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8781505954281794551846) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 9150485864056349065240) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 9150485882748046737466) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 5682227753418909384712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 105564660097088) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 1008908577555300380) (lf 15637815461) (lf 15637815461)) (node (lf 12175256455500754599946) (lf 117661166649416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 7010555456314998652936) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 963875879145439243) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 14362706006) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 136354475212896) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 1044912086343794700) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 819738698689249304) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 1116991672091082804) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1103478676466827296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 1071939182068809750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 94568200732683) (lf 1044931877553094704) (lf 1409359877)) (node (lf 2886000675) (lf 8486466127796380549144) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 123157785346106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996326) (lf 7231790284410349322248) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 253969) (lf 954862086109429812) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 109959619084316) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1008923977966157910) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800663) (lf 8781532959386884407304) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509573) (lf 109959619084299) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 100067638165556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054855) (lf 1103486371437723656) (lf 6376054855) (lf 6376054855)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 1008900884732313624) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559227) (lf 8265006136212335362102) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 1103509463061299236) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195205) (lf 936833390257684506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 1035911486239457304) (lf 8560226106682844512324) (lf 11074183301)) (node (lf 99517413499043) (lf 1116976278928293912) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 13691781184) (lf 4899528773) (lf 4899528773)) (node (lf 15973761226) (lf 8559964864919107715080) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302663) (lf 900819990092513334) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 15033171996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 17249018089) (lf 6493920523659648335884) (lf 17249018089) (lf 17249018089))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 8265006135112823734324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167513) (lf 1103492968776024076) (lf 5839167513) (lf 5839167513)) (node (lf 3178785) (lf 936830091722801172) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 7379517368183718068248) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (node (lf 8265145767599913156766) (lf 1103486374122078256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490133) (lf 792721500045443104) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 116553869918219) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 837769590141796380) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 123158187999296) (lf 5436416009) (lf 5436416009)) (node (lf 7449944113) (lf 8560009900915381501960) (lf 7449944113) (lf 7449944113))) (node (node (lf 5436219409) (lf 954865384644313146) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 12483657786) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 9150593984532266614870) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248821441) (lf 8559982881516640485388) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026202252887867526) (lf 1035951068658057312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581239) (lf 8486457135990288580660) (lf 1581239) (lf 1581239)) (node (lf 8120770585) (lf 1103486372377247766) (lf 8120770585) (lf 8120770585)) (node (lf 3162411) (lf 7010510428015306260502) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 9150422813661565763608) (lf 12819095707) (lf 12819095707)) (node (lf 12953575613) (lf 12214845494) (lf 12953575613) (lf 12953575613)) (node (lf 141302345375905) (lf 1103512763743715396) (lf 141302345375905) (lf 141302345375905)) (node (lf 3514795) (lf 999887084515278880) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8781587015776552484896) (lf 155653)) (node (lf 8191210140627843104918) (lf 8265006119719660945432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559201) (lf 7822284280641524072506) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214430625952) (lf 134706147213382) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10268844169) (lf 1105948) (lf 10268844169) (lf 10268844169)) (node (lf 1368229) (lf 963870381587218460) (lf 1368229) (lf 1368229)) (node (lf 128106595131529) (lf 12885934144) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047094321) (lf 8560027915313891016712) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 105564660023360) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 9150621006130030886998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3219847) (lf 8191075021639542636556) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 15435874315) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711606425) (lf 8265123228703135580212) (lf 16711606425) (lf 16711606425)) (node (lf 1794139) (lf 1103472078994309146) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 8191147084731138834454) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3408255) (lf 8560289140584953397286) (lf 1335431)) (node (lf 123708011454617) (lf 13691453464) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 112162669314106) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 630578719320277000) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1206973497100812292) (lf 1409159) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1908913) (lf 954868679756480540) (lf 1908913) (lf 1908913)) (node (lf 14698520779) (lf 8486484168583169130568) (lf 14698520779) (lf 14698520779)) (node (lf 1728691) (lf 8560081958509419560968) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 12886040640) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 15436447846) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 15436071014) (lf 5704818709) (lf 5704818709)) (node (lf 3195149) (lf 8191029990041315360788) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 963853888912588824) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 7896044233139708969014) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999919527894007962) (lf 1103509462792863776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162431) (lf 7231844337501482516506) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 864774695634010123) (lf 999903577189695550) (lf 4630618117)) (node (lf 11476983971) (lf 8486484142194890063896) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 12483280954) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 8559955857719852957704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647199) (lf 1008905281637974068) (lf 647199) (lf 647199)) (node (lf 103915728511147) (lf 1008922871206674460) (lf 103915728511147) (lf 103915728511147)) (node (lf 990904631520952460) (lf 1117015866581385312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 7674755336560062316552) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283283) (lf 1671303) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 7379535397975390371892) (lf 12685058197) (lf 12685058197)) (node (lf 122609976631447) (lf 1103503963624030216) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293463) (lf 747678906701889556) (lf 3293463) (lf 3293463))) (node (node (lf 981886983952621706) (lf 7084360455804573614104) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685058221) (lf 8043681236124437119030) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260743) (lf 7674584212968361459744) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 11542953995) (lf 1044949469739221062) (lf 73735)) (node (lf 1368103) (lf 819754091852234780) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8265096213702441074752) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 693629114103578632) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 963870384875814966) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1032220) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 7674512144379207122956) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279848181766) (lf 14362402902) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292311) (lf 7822320306140008218676) (lf 12819292311) (lf 12819292311)) (node (lf 5839069209) (lf 1103472078591655956) (lf 5839069209) (lf 5839069209)) (node (lf 3326241) (lf 7010456384819777716246) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 117659958689846) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1103503966308384816) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 855771894828744736) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 855774093852000292) (lf 286731)) (node (lf 35736342732825) (lf 864774699795087384) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559265) (lf 8486367067296275890234) (lf 17248559265) (lf 17248559265)) (node (lf 15504007363) (lf 1103509466014089296) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 136348502523932) (lf 1138699) (lf 1138699)) (node (lf 11879637129) (lf 1116992771199516700) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249731208) (lf 1117004871196672072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 102263037575179) (lf 14027071633) (lf 14027071633)) (node (lf 4362477585) (lf 1117002670294368328) (lf 4362477585) (lf 4362477585)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 765688907164893196) (lf 3293443) (lf 3293443))) (node (node (lf 1677910025) (lf 1106046) (lf 1677910025) (lf 1677910025)) (node (lf 16711590041) (lf 981883683269722164) (lf 16711590041) (lf 16711590041)) (node (lf 1558297154224275482) (lf 134700509741082) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 8560145016600784257046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 11543830539) (lf 936842186350706730) (lf 1597579)) (node (lf 1008911880453079192) (lf 8265096191712208519192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853827) (lf 9150539925943575281722) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 5534689829625983565832) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 11543830654) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 1116998268757737500) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 136352864600136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 8191210127429340741640) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 954873081225707592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 6863008549512073887796) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1103463281693196296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 693635711173345300) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1035911484024258584) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9150422830154240180278) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 1103478676735262756) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 738675005982015514) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 954846692946640920) (lf 8191291221909447508030) (lf 9463472261)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 8043681241621995257920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 6493929528659879837704) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187975) (lf 1116991671687872519) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 116556688949276) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1671294) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 8560289124092278980616) (lf 16577781943) (lf 16577781943))) (node (node (lf 810731505810817156) (lf 13691240459) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 102266661453876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1103466580496564236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 7674638249566820237332) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 8264952076524132401176) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 963882482657837110) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 1103503965637296166) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 7010510433512864399392) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 100059182235655) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 963869282075574300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416069) (lf 117660629778496) (lf 5436416069) (lf 5436416069)) (node (lf 16040911055) (lf 6493974564656153624584) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 12214255627) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1116991675178090548) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 14228111444) (lf 6510223433) (lf 6510223433)) (node (lf 69826438225983) (lf 5903633720499123699724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985504407) (lf 117656200593419) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 9150485879449511854132) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510256153) (lf 1103489670777962516) (lf 6510256153) (lf 6510256153)) (node (lf 3309861) (lf 6493974572352735019030) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 7084387477402337886232) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 9150566945342316298294) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510223393) (lf 1103492972131467326) (lf 6510223393) (lf 6510223393)) (node (lf 3162463) (lf 8781505950983259668512) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 855775193363628070) (lf 548899)) (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 8043681238323460374586) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1103512766159634536) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 98967589650443) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 112162668757020) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 8560036922513145774088) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 14228488276) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 14630764634) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 909804095509413900) (lf 3383707) (lf 3383707))) (node (node (lf 2214797321) (lf 136348502573176) (lf 2214797321) (lf 2214797321)) (node (lf 2039961) (lf 126455917625396) (lf 2039961) (lf 2039961)) (node (lf 122610379350219) (lf 1103512760925143066) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408183) (lf 936831191234428950) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 83571943637016) (lf 882802288686039088) (lf 7158066364012550996100)) (node (lf 1335331) (lf 954846692342661144) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 963872583295090746) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 6124985639985762959368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046280383705464964) (lf 837768490630152203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 1008916274136809500) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 1008922878454530132) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147479) (lf 7674728314962298044424) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 13422911560) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 7010483405318030360596) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 900814493675225112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 7822284278442500816950) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 1103492970386636836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 8191210137324945391642) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 936856480001867844) (lf 10000375941)) (node (lf 160531180961796) (lf 10201579544) (lf 160531180961796) (lf 160531180961796)) (node (lf 98531217821735768159698950) (lf 954875284074168384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878251) (lf 7453160220494521352200) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302667) (lf 837769595309211702) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 14630469660) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 8486466160781729382484) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 6051198665889813790732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087049461892) (lf 14228185172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437260579116744491030) (lf 918839889179967540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510272597) (lf 1103486371706159116) (lf 6510272597) (lf 6510272597)) (node (lf 3440925) (lf 8560145015501272629268) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 810731504266543128) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 8043735279319965663286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099727) (lf 134701583482922) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244369) (lf 765699902281170976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852209157) (lf 105557411463179) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282290339) (lf 1035926877187244060) (lf 12282290339) (lf 12282290339)) (node (lf 4899512329) (lf 119859653066816) (lf 4899512329) (lf 4899512329)) (node (lf 909393) (lf 7453205256490795139080) (lf 909393) (lf 909393))) (node (node (lf 5435957257) (lf 100064014286859) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 12215222326) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 8486484176279750525014) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884026638398) (lf 693631313126834188) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782210711) (lf 119855223881739) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8043735278220454035508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967241) (lf 1103512760522489876) (lf 8120967241) (lf 8120967241)) (node (lf 3260711) (lf 8560009908611962896406) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 7896044216647034552344) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 1008906380545622070) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 134703328313412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 8560172043696106668064) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 882796791127900198) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 900803496814116888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 900822188511789114) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 5903588682303826657288) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 105564659515403) (lf 1663115) (lf 1663115)) (node (lf 1351817) (lf 12482723868) (lf 1351817) (lf 1351817)) (node (lf 120410416455883) (lf 9150548940839411433544) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 981890277923356683) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 1117010366875762774) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 15033417824) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 5682272796012252938260) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 837753097467166744) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 7084387493895012302902) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 1103486373048336416) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391803) (lf 8191291199919214952470) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 810731504870522904) (lf 882809985267433534) (lf 2483101701)) (node (lf 11208532131) (lf 9150548914451132366872) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 9150593969139103825978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365720846502) (lf 666607516339306504) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 954862082686615563) (lf 385041) (lf 385041)) (node (lf 12550774955) (lf 123158993305628) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 14362968150) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800631) (lf 909801896486158344) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 116561923440651) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347742228) (lf 8486322028001467220020) (lf 169328347742228) (lf 169328347742228)) (node (lf 7986733143) (lf 1103489669972656136) (lf 7986733143) (lf 7986733143)) (node (lf 3162391) (lf 8560009907512451268628) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 11543969816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 105565330604086) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 1103512761596231716) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227973) (lf 1044919782925189146) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 1116976279532273688) (lf 999910174259494982) (lf 13221666949)) (node (lf 12148121765) (lf 105564659515420) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 1117004870659801152) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973761194) (lf 5903651732698609958920) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433735) (lf 112162400952374) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 1117015860944044060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 119860995244116) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315284712) (lf 7010429357724455305228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 47832447000599) (lf 116557293273172) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 105565196386356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510272585) (lf 1103496267310956556) (lf 6510272585) (lf 6510272585)) (node (lf 3211553) (lf 999880487445512212) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 7822239225953552613400) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 9150539923744552026166) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708973726) (lf 1103489672657010736) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178841) (lf 7674638256163890004000) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143286557491204) (lf 117656804573212) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 864791188308672540) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 9150593972437638709312) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449747505) (lf 7010501413119470108680) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 954865381221548043) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 102266125140026) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1008923972731666518) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303889002688) (lf 7010483400919983849484) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7896026205551489900678) (lf 1117015861950873696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953510041) (lf 9150539922645040398388) (lf 12953510041) (lf 12953510041)) (node (lf 12691900407449786155080) (lf 134700241305622) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3195179) (lf 747680006213517334) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 837753102030815256) (lf 14966579355) (lf 14966579355)) (node (lf 12953575601) (lf 1035927978309894198) (lf 12953575601) (lf 12953575601)) (node (lf 1153045214564942032) (lf 134703730999366) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539297) (lf 1044923081460072480) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8560289137286418513952) (lf 286725)) (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 7896071256936496496698) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 1103496271471706186) (lf 1859683) (lf 1859683))) (node (node (lf 13490069641) (lf 229387) (lf 13490069641) (lf 13490069641)) (node (lf 11208532105) (lf 981884780365135900) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 1035933475868033088) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 6272640657369000624136) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 12482723851) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 954873083708735560) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1035945570495938646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 8560009903114404757516) (lf 3227907) (lf 3227907))) (node (node (lf 1677910037) (lf 16644104312) (lf 1677910037) (lf 1677910037)) (node (lf 1581237) (lf 119858847760436) (lf 1581237) (lf 1581237)) (node (lf 52232909905947) (lf 1103473178505953306) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 8560081966206000955414) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3441023) (lf 8781650069469870669862) (lf 1597575)) (node (lf 123708011454609) (lf 1117004867975446552) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692867) (lf 8043735281518988918842) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 7453115184498247565320) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1206980094371930122) (lf 1409035) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15637815433) (lf 963875879145439260) (lf 15637815433) (lf 15637815433)) (node (lf 13893198019) (lf 123158724870216) (lf 13893198019) (lf 13893198019)) (node (lf 1108019663920054450) (lf 7231979435594699227144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 1116998269764829248) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 16644407416) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 16644030584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 5903651739295679725588) (lf 3244301) (lf 3244301))) (node (node (lf 10268876937) (lf 981868287690506264) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559979) (lf 8264979114614571089974) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305051) (lf 1103512761327796256) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 720660607472500762) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 900803497418096664) (lf 1044939574134489150) (lf 2483200005)) (node (lf 12013854883) (lf 9150566928849641881624) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1035930177333149754) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 5682272789415183171592) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 12080701492) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 14227767324) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 123158993551456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130775) (lf 8560199052099731406856) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235077) (lf 1671179) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148056213) (lf 918836590645035060) (lf 12148056213) (lf 12148056213)) (node (lf 135804653068439) (lf 1103509461182251016) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326231) (lf 7674593213570546450452) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 7379508360984463310872) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 864795044787683500) (lf 109963377180726) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105785658228184424395685918) (lf 134701315047462) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293511) (lf 8191093047033168429088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 11543863324) (lf 1044957166320730182) (lf 188423)) (node (lf 56628540203047) (lf 864790088797028380) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 116561118134336) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 7674539163777948139528) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1117019159478976540) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1008922873220038740) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 8191020978444014092300) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279781031942) (lf 14362001419) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282290327) (lf 7896107282434980642868) (lf 12282290327) (lf 12282290327)) (node (lf 8120885273) (lf 1103473178103300116) (lf 8120885273) (lf 8120885273)) (node (lf 3178789) (lf 693636810684973078) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 8486322012608304431128) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 9150548930943806783542) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338129) (lf 1103509463866605616) (lf 6510338129) (lf 6510338129)) (node (lf 3440987) (lf 7674701306558673305632) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 8560145024297365651492) (lf 548875)) (node (lf 53328528777241) (lf 7822320290746845429784) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 9150449853951027707962) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 1103512764549021776) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 9060728860) (lf 106507) (lf 106507)) (node (lf 15637815463) (lf 100064014286876) (lf 15637815463) (lf 15637815463)) (node (lf 127556839309448) (lf 7896161336625625464904) (lf 127556839309448) (lf 127556839309448)) (node (lf 679987) (lf 747672309632122888) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 900825487650652224) (lf 14027202705) (lf 14027202705)) (node (lf 1369129474381430800) (lf 109962706534472) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 792710504929165324) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1032203) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581209) (lf 123157382692916) (lf 1581209) (lf 1581209)) (node (lf 1558297154224209946) (lf 1103492969715548186) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506485) (lf 8781505945485701529622) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 105562176487435) (lf 1044928579018211370) (lf 1335443)) (node (lf 1008911880453079184) (lf 116558433779736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 954865384040333370) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 5682263782215928414216) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 11543756811) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 105561572507676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 13422805064) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 8560145008904202862600) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 963880280480464968) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 7084369478396991160372) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364932) (lf 1103464381204840456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1116976278524887064) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 837769594705231926) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1103486373316771876) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 747682205236772890) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 954846689523597323) (lf 8560226103384309628990) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1008889887871205400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 109964048269376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 7010438362724686807048) (lf 16712016073) (lf 16712016073))) (node (node (lf 1302673) (lf 1116991672695062580) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1008923970718318620) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 136353133084792) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 5534689831825006821388) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 963886877550231636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 9150422829054728552500) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254360342678) (lf 1103469879031496716) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326235) (lf 8781442893991406600212) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 98966247473176) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 13691699254) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 1103509463195516966) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244363) (lf 747685503771656224) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 100064618266652) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 981883680853491740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 9150548936441364922432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 7010483398720960593928) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 837769597792239670) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 9150621005030519259220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640414) (lf 675616914617319436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118208171548823) (lf 14630469643) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 963882482523619380) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120868937) (lf 134700107087892) (lf 8120868937) (lf 8120868937)) (node (lf 3162407) (lf 7010483406417541988374) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 7379535382582227583000) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 981884782781349942) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 1103503967247908926) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277151) (lf 882793492593016864) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8191210143922015158310) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 109961363914776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8265042167208377647162) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482279) (lf 5460866824533992112136) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1155211) (lf 100067101958198) (lf 1155211) (lf 1155211)) (node (lf 1450149) (lf 954865381221548060) (lf 1450149) (lf 1450149)) (node (lf 12175256455500754599946) (lf 954873080621727816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 6494019600652427411464) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1117009267364134996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1117012562812010586) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 936825693676290060) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 94568200765464) (lf 88520954929301) (lf 88520954929301)) (node (lf 1116998272919437464) (lf 136351522422836) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610379350171) (lf 1103472079396962336) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424567) (lf 999881586957139990) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 83564762955787) (lf 936845484885590064) (lf 1089541)) (node (lf 2617548835) (lf 8265105198911463276568) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 119859250413626) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 6493920521460625080328) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918828891648401546) (lf 864790088797028363) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745468587) (lf 13422362652) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 14228750420) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 8191237149027105013768) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 1117002667811340360) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 8043600170231632674868) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653250196) (lf 1103473177297993736) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178773) (lf 7231844334202947633172) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 954857689203769368) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 7896071254737473241142) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034767) (lf 1103496268921569316) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 882790194058133530) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 10200743947) (lf 999906875724578884) (lf 11074117765)) (node (lf 11611185315) (lf 9150620972045170425880) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 981896881838440512) (lf 1646665) (lf 1646665)) (node (lf 16040681643) (lf 7674521149379438624776) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433739) (lf 837769590141796363) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 1035947767908483100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 6124985642184786214924) (lf 17249018103) (lf 17249018103))) (node (node (lf 954862087250813060) (lf 14227767307) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503578662) (lf 7822284277342989189172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167561) (lf 1103489670241091596) (lf 5839167561) (lf 5839167561)) (node (lf 3490077) (lf 8781505944386189901844) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 6863008534118911098904) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251527134608856825886) (lf 8265096208204882935862) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245099679) (lf 1103503965905731626) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342673) (lf 8191120068630932701216) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 13690437643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 1116991671687872540) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 909361) (lf 7674566185375712411656) (lf 909361) (lf 909361))) (node (node (lf 3288604689) (lf 100064887291958) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 100067101884470) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 9150566962934502342742) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715326495144419672198) (lf 15033491552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510069) (lf 8265096207105371308084) (lf 12953510069) (lf 12953510069)) (node (lf 6510157849) (lf 1103469879702585366) (lf 6510157849) (lf 6510157849)) (node (lf 3309863) (lf 738672806958759958) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 8264979098121896673304) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 126456051843126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490593) (lf 1103492972534120516) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440993) (lf 909815090625691680) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 936839987327451174) (lf 1335429)) (node (lf 87046201075363972785569808) (lf 954875281389813784) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 954875283671515194) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 6493884492663606050824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 116559776374868) (lf 1155085) (lf 1155085)) (node (lf 1908901) (lf 1116994970222805020) (lf 1908901) (lf 1908901)) (node (lf 13893214411) (lf 963880279876485192) (lf 13893214411) (lf 13893214411)) (node (lf 2023603) (lf 792708305905909768) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 14631141466) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1035951068054077536) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 5903633724897170210836) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 864774695634042904) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 7379535399074901999670) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 1103489671583268896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440955) (lf 8560226081394077073430) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 819738704125280280) (lf 8191237178713918963774) (lf 4630585349)) (node (lf 11476967587) (lf 963853891597418520) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 1008908579568877626) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 7453151213295266594824) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 963869285364187188) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 1671196) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 117661435412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 936823494653034504) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 117661435486294) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058227) (lf 9150404814656219037748) (lf 12685058227) (lf 12685058227)) (node (lf 6376054807) (lf 134699301781512) (lf 6376054807) (lf 6376054807)) (node (lf 3211543) (lf 7010501419716539875348) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 1116987275789402136) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 8486367065097252634678) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 1103475378334548006) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162439) (lf 8560226083593100328986) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 83571944439832) (lf 1044946171204288582) (lf 13221798021)) (node (lf 11611185285) (lf 123156845821980) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 112163071967296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 6493947543058389352456) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695879) (lf 112162400288779) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 123153758814236) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 2105589) (lf 7231790286609372577804) (lf 2105589) (lf 2105589))) (node (node (lf 47832446984211) (lf 116556688949259) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388647) (lf 8486367063997741006900) (lf 12282388647) (lf 12282388647)) (node (lf 8120967255) (lf 1103509461450686476) (lf 8120967255) (lf 8120967255)) (node (lf 3244321) (lf 1044916484390305812) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 7896026202248525037592) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 954863185017077814) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 134701986136112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277145) (lf 8191147090228696973344) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205143287027277830) (lf 117653515763723) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875298467) (lf 900819985864507420) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028745) (lf 1008911878103760960) (lf 7047028745) (lf 7047028745)) (node (lf 860241) (lf 7231862342004387381256) (lf 860241) (lf 860241))) (node (node (lf 10805715085) (lf 963872583899070522) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1008911881190768704) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 126458199326806) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 7231844329804901122060) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 123154363039840) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688375) (lf 954862085505450036) (lf 16711688375) (lf 16711688375)) (node (lf 12691792315561036808216) (lf 1103503964563554326) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 7822284261949826400280) (lf 12819095703) (lf 12819095703)) (node (lf 12953575585) (lf 1116992771602710582) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976714698912) (lf 134704133701702) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359079) (lf 7674755349754201849888) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 8781695102167609573408) (lf 548869)) (node (lf 35736342749213) (lf 8486367048604578218008) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953460897) (lf 8265006138411358617658) (lf 12953460897) (lf 12953460897)) (node (lf 6913024067) (lf 1103503968053215306) (lf 6913024067) (lf 6913024067))) (node (node (lf 13490135177) (lf 1138716) (lf 13490135177) (lf 13490135177)) (node (lf 15637733541) (lf 1008906378532012060) (lf 15637733541) (lf 15637733541)) (node (lf 127557309112516) (lf 1116998269160849472) (lf 127557309112516) (lf 127557309112516)) (node (lf 974931) (lf 6494001586253917896712) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 1116994971229945914) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 13423181896) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1117010363788755030) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3252619) (lf 6272640659568023879692) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768329) (lf 16643981323) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482905) (lf 8486484157588052852788) (lf 1482905) (lf 1482905)) (node (lf 52232909840411) (lf 1103486372645683226) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 855766397270605846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3506559) (lf 792726997603581994) (lf 1204363)) (node (lf 864779649745617040) (lf 7896161310237346398232) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11953868501719538221060) (lf 8265096210403906191418) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726957799) (lf 7674476113383164837896) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1206980094170578948) (lf 1409163) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1908873) (lf 1008911876090232860) (lf 1908873) (lf 1908873)) (node (lf 14698537163) (lf 9150593976835685220424) (lf 14698537163) (lf 14698537163)) (node (lf 2040053) (lf 855758700689211400) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 105562176995392) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1409150) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 1117019159881777254) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260685) (lf 7010456383720266088468) (lf 3260685) (lf 3260685))) (node (node (lf 10805780617) (lf 1008889885857382424) (lf 10805780617) (lf 10805780617)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853205) (lf 1103473179177041956) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 7674566195271317061658) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 112160387686424) (lf 1071961172301365310) (lf 4630683653)) (node (lf 15235080355) (lf 981868290106933272) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1116994970625966138) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835915977) (lf 5903633718300100444168) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 12080021515) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 1035944469373550620) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 15436709990) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 8191291192222633558024) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136316053) (lf 136353133158520) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 7822257255745224917044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254830145746) (lf 1103512759717183496) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162395) (lf 7010555462912068419604) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 7822230218754297856024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 1103492970520854566) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 8560027928508030550048) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 98965106622492) (lf 1071978764487606342) (lf 319495)) (node (lf 10846928735012479320070) (lf 900818886352863260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 9150539929242110165056) (lf 4899528713) (lf 4899528713)) (node (lf 8523735087) (lf 8559982879317617229832) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 136347898544156) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 8559955859918876213260) (lf 1810621) (lf 1810621))) (node (node (lf 100615582834835) (lf 1117010364392734806) (lf 100615582834835) (lf 100615582834835)) (node (lf 16577388711) (lf 8265042163909842763828) (lf 16577388711) (lf 16577388711)) (node (lf 6510256201) (lf 1103478675661520916) (lf 6510256201) (lf 6510256201)) (node (lf 3195173) (lf 8191048005539336503318) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 9150404799263056248856) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 963870384271835190) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338081) (lf 1103489673596534846) (lf 6510338081) (lf 6510338081)) (node (lf 3490139) (lf 8191210140623480274976) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 936838887815823396) (lf 286739)) (node (lf 53328528777233) (lf 7896107267041817853976) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 864793391492759610) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1103509466953613406) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 8455946251) (lf 221195) (lf 221195)) (node (lf 1368201) (lf 864793387331960860) (lf 1368201) (lf 1368201)) (node (lf 127557309112456) (lf 8265096218100487585864) (lf 127557309112456) (lf 127557309112456)) (node (lf 1666396739890462770) (lf 7674593206973476683784) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7674638256168252833928) (lf 112163072041024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1671340) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 126458467762266) (lf 14430150867) (lf 14430150867)) (node (lf 3449251) (lf 855760899712466956) (lf 3449251) (lf 3449251))) (node (node (lf 2214797333) (lf 1138814) (lf 2214797333) (lf 2214797333)) (node (lf 2040001) (lf 9150593965840568942644) (lf 2040001) (lf 2040001)) (node (lf 1558295504352788506) (lf 1103503964831989786) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 882787995034877974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 13691314187) (lf 855780690921766960) (lf 1597587)) (node (lf 8265006124671624741008) (lf 8486457120597125791768) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747322053) (lf 117660227125306) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 5903624711100845686792) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774698310208405636) (lf 819754097288069172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1342097980609806346) (lf 954873077803057180) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510062301387) (lf 9150620998433449492552) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523817079) (lf 882780298453483528) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 1008916276754251848) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 7379517383576880857140) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 1103466580228128776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260687) (lf 8191048004439824875540) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 83571339657240) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221098) (lf 7379562420672666271798) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832804045) (lf 1103489671851704356) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 765696603746287642) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 963853892201398296) (lf 8560289153779092930622) (lf 11074084997)) (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9150485886046581620800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 7231799291609604079624) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433745) (lf 98965107228724) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 14362001436) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214727) (lf 8265105231896812109908) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 5682263784414951669772) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 954862087250813074) (lf 981901276059746388) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65425170161703) (lf 837768495193604148) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830145686) (lf 1103472078054785036) (lf 135254830145686) (lf 135254830145686)) (node (lf 3375389) (lf 855765297758978068) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 8486313005409049673752) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 112162400878646) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162959) (lf 1103512761730449446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342667) (lf 7674593220167616217120) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 100059182235659) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1008905279020367900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 963875881829974080) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 7231844327605877866504) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 864791195556511798) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1117009264277127252) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563640382) (lf 7010456379322219577356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 1117012563415990362) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 13691682868) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704851481) (lf 1103496267847827476) (lf 5704851481) (lf 5704851481)) (node (lf 3211559) (lf 720658408449245206) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 918836588765986840) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 123157516910646) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 1103509464806129726) (lf 123710025212113) (lf 123710025212113)) (node (lf 3318163) (lf 7674728328156437577760) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 8560145025396877279270) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 8486403077401597247512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644392003) (lf 109963645616186) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 5534653800828964536328) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 100067101294603) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 981886979388424220) (lf 11879620745) (lf 11879620745)) (node (lf 1486230763019452426) (lf 8265105225299742343240) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007219) (lf 765686708141637640) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 116559776301140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 999876089399001100) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 810731499300290584) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 12080627764) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1103473178908606496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522871) (lf 1044917583901933590) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 94568201642008) (lf 999895880608301104) (lf 872488965)) (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (node (lf 954875284611965122) (lf 9150566947541339553850) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1108013067185963174) (lf 7010429355525432049672) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 918828891447050372) (lf 112162266054667) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102815948431523) (lf 1117002666804314140) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 1117009269511618644) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 8560172030501967134728) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 109960223506504) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 8264961099116549947444) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 1103478674856214536) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 720657308937617428) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 963864888458526744) (lf 102815008776339) (lf 102815008776339)) (node (lf 855786745484361882) (lf 8043645207327418089526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 1103503965503078436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 909811792090808346) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 10201686040) (lf 1044942872669372484) (lf 13221601413)) (node (lf 12148056227) (lf 1035911485635477528) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1008918479602712640) (lf 44535120453701) (lf 44535120453701)) (node (lf 15235375275) (lf 8191029983444245594120) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695883) (lf 864791188308672523) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 1117012562409111580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 963886876946251860) (lf 7449731143) (lf 7449731143)) (node (lf 16712130793) (lf 6272559594774731063308) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 14228217940) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 8043645206227906461748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885333) (lf 134699570216972) (lf 8120885333) (lf 8120885333)) (node (lf 3522845) (lf 882786895523250196) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 7084369463003828371480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 116560447045686) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973774) (lf 1103509463463952426) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424597) (lf 7010555469509138186272) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929052) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 98964502642716) (lf 12282355879) (lf 12282355879)) (node (lf 7047094345) (lf 981890280339488832) (lf 7047094345) (lf 7047094345)) (node (lf 7449944145) (lf 8191075019440519381000) (lf 7449944145) (lf 7449944145))) (node (node (lf 5436088337) (lf 864793387331960843) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 864793394579767354) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 123159664394326) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018049) (lf 7674539165976971395084) (lf 17249018049) (lf 17249018049))) (node (node (lf 7895918115861830975622) (lf 15033171979) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499317) (lf 116560312827956) (lf 1499317) (lf 1499317)) (node (lf 8120967193) (lf 1103478675795738646) (lf 8120967193) (lf 8120967193)) (node (lf 3326247) (lf 8560027923010472411158) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 136351656640566) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 1103509465208782916) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490145) (lf 936836688792567840) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 999890383050162214) (lf 1597573)) (node (lf 123705863954585) (lf 963882480644571160) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 13691732026) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7010393326728413020168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887580933094851559428) (lf 116559775957003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637717129) (lf 102263037575196) (lf 15637717129) (lf 15637717129)) (node (lf 120410282221763) (lf 8265123239698251857992) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 12886007872) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 15033794656) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1117015861346893920) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7010438369321756573716) (lf 3326217) (lf 3326217))) (node (node (lf 10268893321) (lf 900803493189877784) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814563866) (lf 918836590779252790) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253801626) (lf 134700912394272) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506491) (lf 6051252716781923729434) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 837753097467133963) (lf 8560172060188781084734) (lf 1409392645)) (node (lf 12013838499) (lf 8265123213309972791320) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 126456320278586) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032807) (lf 7674512142180183867400) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 963869282075574283) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 136353133035548) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 14631403610) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798647) (lf 999873890375745544) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 119860458373131) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170917) (lf 819754096684089396) (lf 12148170917) (lf 12148170917)) (node (lf 5839052823) (lf 1103492968507588616) (lf 5839052823) (lf 5839052823)) (node (lf 3227927) (lf 7674584206371291693076) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 6715425574329711493144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559221) (lf 9150449851752004452406) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 1103478676869480486) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211591) (lf 738678304516898848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 83571339624459) (lf 1071967769371164742) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1409052) (lf 12148056197) (lf 12148056197)) (node (lf 5436416071) (lf 7896161332227578953792) (lf 5436416071) (lf 5436416071)) (node (lf 15168258218) (lf 7010456377123196321800) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433759) (lf 954863185621057590) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 15435874332) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 981901275455766612) (lf 16040730831) (lf 16040730831)) (node (lf 2105565) (lf 666609715362562060) (lf 2105565) (lf 2105565))) (node (node (lf 84022336846697872777953286) (lf 981902375571374166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388631) (lf 9150449850652492824628) (lf 12282388631) (lf 12282388631)) (node (lf 6510272537) (lf 1103464382010146836) (lf 6510272537) (lf 6510272537)) (node (lf 3277089) (lf 8560226080294565445652) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 8043600154838469885976) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 8043744286519220420662) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926440472734) (lf 1103492971191943216) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342681) (lf 8560081971703559094304) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10268778629) (lf 119852807454731) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 112162400288796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 126456722931776) (lf 128107132035269) (lf 128107132035269)) (node (lf 860209) (lf 738665110377365512) (lf 860209) (lf 860209))) (node (node (lf 11879456909) (lf 963872580610506763) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 12886310976) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 136353804124246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 720652910891106316) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 123153758814219) (lf 1253401) (lf 1253401)) (node (lf 1499289) (lf 8043744285419708792884) (lf 1499289) (lf 1499289)) (node (lf 12691900407449786155032) (lf 1103509462121775126) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3178801) (lf 7453250300183650320406) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 7896071238244798824472) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 7379562422871689527354) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 134705073340486) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424615) (lf 8191291205416773091360) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p34559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e68dc877c8f030b8c07a91be8ef71e043bd516383ca019c1a69162a37f0fbc18651bd83ea17823d2c73f0f4946ee2ee85df22e3145c2d050f3821614023d3c7ef0f4d1dc6176806703ca45c48798771101a1e923e7c7a90f9d1d1e40c8746813f02340768041013d46e6406876904a546de017843ea36b025c0fd91a6a36717fc28251b1823600ca8d7c06f03e20d940ba51ad83e203928d5c031087d421e0289086a35344ac134c06704d145b6033916ca34f04348d2c4dd01c91db63b680a2a34729e41e78a8ea343024489f519f8f7a1c528cec19d06e51efe3a487bea33706741135199844e17fa88bc5370bc1125620a8494818f445c063519785ce43ca8cac10d0f8144663df87cb90361f2a3e0c09905e603922e3c6eb0b8d1cb6063911902c11ca606387290e5a206440687150f8201dc003844aa323031c394872d1032203438a87c12322112a8c9c06f05ea039203ec07d2286086a8c6c1e5011e46328c8c00700f1463e1a68774a31b045c8c5c34d227d462601b80a2855b023c1565187a2821df28c2c0f1099e45ea8c0c4c900c610548c0518380c64606231844ca1f343e406347338e66031a1ebc6eb07ad45fe063872910321c5403c517d80c6061c0b0517b88d21c1e0318706a2f31ca40635177a1ea09a28bac1a30299201e40e88070d1d45ce170830ca24b018c892517187320f4a8b7c06300f9449601d8074a207061c07782e10eeb018c89287ef0eea099c007800522054496031871d0e86449288bd11704d945b608b81e301220e641a681b322c645ae39f874a8f7720343dd5169847a0b5a8a3c119228d1f1e3d487c68edb1db4063472b8e56031a8b3d143042945968a08724a2c7045c0af42ad87320ab28b0c50d0b66162a8afc091055945761e583f0a20f208c3cdc81d0f350b3604a80ff059a441a8adc8130f5d456635786d2a1af208c3f1c81d0fc51e6686b87989027205440947318e62031a8abc31d066d437e1f890df0f31455635c85b90de1454e18e8334a2a307e41f5514f863e0f441ce514d81fa41ea40fc821103e43b239bc73710361c5a8a5c4df01c9452627285dc8e1b03ec386514780da07f41b18174a27b0c7489e477990321de28a2c80d0ee1450e3ae9141901a1c6289ac067226944fe03280c72232059289ec335048e0e7289dc8210f3144e60678226a26f43a436941a1809a068289ac03900e943ae87586d28e47206c39147038122019c381513390361dea88bd1170ee144a60339128a263025408080ae8e0708e43819128a22b076c0e580c701421db639488190e411c3604a804b015d1bfe3b687750dfe1c3438a87c5222944be39680c68e0f031c394872d0dfe1c1c38a87c1222b445403c512d901a1f02895c7750fde1f12894c23904d1449e20a854108a51c0e3b787030ef60aba892c0750006057a891c09f22430c34391878190361e0288fc09b223b136c072511ba232031a397c72f018d1cfe406873ea2331cfc88bc80d0e591cbe39790a302bd1e163868784a22b001c226507b812a41ea39dc8190e75444e032803b01de061c865c075018e432c38a511186c20faa87fd0ff0ed9443e0f1815ea21b20643b6510b87f60f9a3a4c81b0e911ef640c87bca1f343e43985109818e432c3ac510780aa02ba882c11902e91d063a088010ee5440e0af807522031cec87fc8190e2943f63ad90fb90361cda87cc26721ef1c343ba50f58eea031c38687308387025c0e150f38472099a86ac30d018e1dfc865c8190e5141ee02980ae838f025c0e343e58d5e41ea1f1c3e501be0f8a3cbc6a9085e16bc29647118e221e5a123d0cb0f31091612282470d491f8635386470db51c4e86a87130f321f84878c39d0d1a162a877c1ad03a543b635786f0a18343043cc50eb866e43a64088789903a1e22387c8130e1e439e3d783f0a1cb0c1c1f850e384020f9c07185dea1c31a3419b50df8e261eaa86ec50b0b15436e35d86f0a1b3084c1f950d78e2643563d583f2a1a70fcc1ab87ab0f2320843c850d184220fca867c50d0b151e2e3c583f30e1e1eba866c81f219720843c350c986360cda863c087091d2026404868e8faf20543eb50c58fc220843a750c390421f82860c821101d42fe387879506ad42f63a990bb902a1e2a85cc2fd058142de34c86930dea1b6a3fac5a9094612fa283c813102a1fd227ec4fd01a2141a85ac23f047a0ed2859c23d058e0b02858ccc90c7e331a857d0a71d92119475e50ad877a0ed2855c0cd01a217723d1c8190f4542a61e086e8a14f11dc22f8ec0834301ac08181a1011142963e190a390021d02850c1f50bb9427e06b80dd0065090611f82410d49427627280e4a13716b4260509983ea176284bc5b70bd91fae40c87eaa12b16b4262423181960364116422b846203341154b0196020ef460650938be6424626e8504a11f037c1164405880a042418b47d189da1ef440c87d0a11b0be4337454f8a9e1a6c2a4508b8bf217dc37450858be217bc37445db8136106484245d78bb603842eb508983ea17cc26e85dca10f01ac08384810111421625684db0955420e12182c0a1031a5483fc5ad0dd141f627984fb01c941ee36986ef101e41e6410881ea0ef04a40e050758a26145401950738d120cd2838c31f07920e6a837c24305f609fa836c5b30a1a1622835c4eb1985) (ReplayFast.packedGroup 6 0x16ac29652c18a2e16720aac11b037d053e0aa801b029d4afe2888796a57b0bf41f452bb8a2214b2220c1010a0510de21b801f088102ce08080b2a573015c25a841908714ade2d385110a5d4ad62519260a5670c841da45918b7a1642958c5110a654abe1e5839ea55b1b342a852ab8a1e14c2954c31b079e0d5a953c50f0a5d4a961df86e8a547184401952a18f3a42ec8ab529f857642b294ec5a90946166a94dc6cd02de152a94cc5b70b194a5e17e83e6a52b0ef43745293a2b60fca948c13b03ad4a3e89d874ea51b0aec32d528b85760eba1d0c31d07414a26047808d250f08440ea43a3863e0f441d152858a16163a8a8c2fd075a4542941c0670f8a44b487b912f001609a2940c5a90b4149fe02b80b09ecf3d9c0f1927e9ecf3d9c7b181eb1f653d9e0f481e503da3d9a8f0c10b23c149fe0f381e51f1149f620a846924f7113493cd19f00f149de0fa810b234942960328541103242940b243d385c60fbc1e952758c121962939c2e307de1cc43d383d2a4e3467c03b503388ce11cc819526f809602c28e0c1212381174e2e985170b3549b60fb8121037d49ae2cb9076a4d3034430491e28c03180436f85fca4cf06640ba516787de077c8b3526586fe05f2931c1e9069a057a930c5170b4a17242cd525f823607bc0df525d837e070c094859aa4b71c5403c50f9811e019c17681e521f149660f883ff045d495e0f9822ea4ab00ec03c51c78c22471a928c23905ce0e648af877d228a4942929c109044d49461a69196a49f037c113524da2520e64925d2470edd49263e3844aa48f44cc8af5245a1fe09a28b1c34d22c61d041335243869a044c8cb874102bd4906287852ca47f14f40b0523d8ffa1f942c4523b846a449487f8266a4731c5c91bc76704a5133626687c8a46b03fc83d523380da07f407252318be608ba917c4010dd148b60cc814aa45307c4914522b83fe05d2914c4072335489e17c8316a44b0fec1f051ad80da46b28bbc0e9006e45da911c0e9244300dc03a521f8b5e1ba290ec3e9064e0ed21edc3db01c9486e17b8201234d4276100909c8e13085c3af8708a43319bc90bc6090cbd48562878796a42704640be51cd83fa01b48e65211a31a10f2907c4e523c548361a4826ca13b0c1484e520b8e721c92904c6090c6d481e23c85eb22de48168a18216a2ef45dc03a5203863a0e6a900c5af0a5d47fe84d8438a3fb0cd43c487ad07e147ee2f58216a3f31e7c3f38588a3ef08140d451f5806210ea39ac1610e761cd28f9c54102c947c60168260a3df0c84197814aa3db08048c251eb847244343bc826722be0d248f4c39707c1479e8a08078a3cb1aac3538394a3c70c1433751e18be608b28efc11902e9477608f8796a3b7015407e82d1015d476639d910ea3af0e5c1f683e0a3ab450403a51d3820212e405951b9846e01148dc51d1808246fe11b91b9a3720aba8d7c7b307e5463620e841b0d49462603a9101221d461618283e8a30707cc113517d8f221e1a881c0ed0082440a8bcc23504a545de38b8723014144ae0c3910e8eff44343bf8780a24f422c282512384da4456895844ca22744cc157407d80c601f2881c08d22451db6046876ca15f019c8bb40c780ce031a853c0eb2229208604991848dff01a437f481d83ba444a24ac0930929171e26c85c690370bb48c6481989a2449a40ac63d215d20360ee917c9017077488148098996460a402c08d23111c0e1738702900711e4853407980c601e203ac06300e901ee031807a80ef018c03b41b3811e06ca133c06704cd028e04680a2814f023405342af81220aba0dac08f0369113e034844e889b01a422644978126125a225c0690895114e034845288a301a4228426b80ce09aa137c06704dd09b6033826c82cb01940b2416180ca05820b1c06502c5057e032815e8143023405040a5811a029224cc0930931200635391be8fff06748d747fd902a20223fcc8150ffd1e5640a87948ea320743a84705901a1c123b4c80d0ed11ce640687388f9320648bc46fd90321bf23dac8190f911ece3da87b28f431ed43d0478f8f6a1e3a3abc7b50ead1fde3fc87f68fcf1fe43f347d98ff21f623aac7f90ea91c2e410870a8fe320843fe47a98f521fc23efc7a90fbd1f563d487d48fdf1fbc401476b8fde1daa3f6c8010fd91f7640087dc8ebf20043af470190361c023dcc81b0f711d9e40d87668d1f202c347470b900a1a3a00ac70b00291c2638480148e0b1c1400a47018e02005237ec6fd0029459e077806322cd465e0339196a21f045c032910ea393076c8e451cf8d861f8285cc099217142ce04c90b2a127042c84944ab813612aa05bc095016d02ce04a80b2868f1aac1a3427f80de09fa160c0990581420e04c90828db71a9c36d452f8d5214ba0bac06d02e905ee036817a82fb01b40be408980d60222058c095016102be04a80ae816b025405a417980da05e20bbc06d02ed14d635485348a631aa4298452d8d5214b2299c6a90a6541de04b90768383025c0e041bf812e06fa0e2c0970389451e0cc9146a0df01bc83751cd860a452a8e5c06d03e206740ba5167a2ce01d2882c1f100da065488251c9811e04540e481b280fb17ac23c807ca38f183c01951c5897214028e1c6fb0dd11c6638c880d0f060c3289ac0f12269470603681f1033605d28dfc6c50db5)) (q (ReplayFast.packedGroup 6 0x15329eac88b042224929e9c2ed231d4f2e9e593cf907a4f3c2b985670aea156c4c8895910b6259c0a38f9b119a264c35686cd11de43243c3907927a3199437653cf907a15cc2b3855b12ce25649e6c6c91f3518e63c4833a8c6b18e434c8634a79713ac22a80dd0196119c2828f58a79316bc95353c788aa4e429e2c025002e10f29e1c00d08a5482e0e7920a9de73bcc7d281cd1dfd3bce0e781c91de54f0639d815ea77f01b47b781831e6d4ef635786eca777128c32c511b869a0bb488d53b98c9e0a8c14e86131d3639f49dbc23527114ed61e590eca767078c98353b181b200840e053af81b603641fc83e8a75b38647178e15039638b270cce191c36073472d4e19839e072470c520b8142482c09f53ab8f16455a93dc013000a49ea9d4c7b90e2d3df638a87bd089520f641e84e707264ea47be86c520494ea603593a78c9a123a8fec31b23f94e963628f9aa73f01bc035845f08f23a32497c92f0aa6159c496492f925e15544b0483da74220f27bed39f204a3e6c7be539f90a240944228f9b0ace212a9aec0dd01b201b42ef939f0bb94096812935d12c215d4496535d8abe158c497502590a221142ad884e9f3701b49884f7d9efa15bc2b5892e9efb25442ba892a907b3df4036883d1f360e3c1c9901500da3e5423380d9019608bc7b8819326ba21442a9884b01ba032c035864d091a10bc281483d871e3df429f901503160e4c1c080d900de407c06d883d069a0fa4821501580da01ac72b853f1d7d3df6036854f01b603644b08f7d202a4e8c48b93a5109e0e0c1f4902511c54e9606c80cb00d605fc109822f1ced4e8e036806b1cae0e441be884f11c6062481283fd1ced40561c7806d0a9e25a44b080db01b2245c80a93a3109e0e0c1f488e3079e3e229d1c0d9019601b40bf8213045e3dc280ac06d0a9e0e4c0c5884e9efb01b42a7896901b60364037806b1d223df40c5884f07220e0c48b83e911c60f3c80a53a181ba036403685df0bba1b149cfc5170a994e760108017029941a6137874102c94096036806b1cae0d347555023a0d2408c80f8617204941a683490650c32419a834c61b0c3a41a29cdc06f0d8648229ccc3cf21b64e5e1f893958f6620a29c9c30705514d7649788450426243241dd35d10754e4606e80cb0a094e3e38d87c308c64e36225800700ed4e2e32a86570c610f4e0ef83d2a7130b8485746ff8dfe09a2869c1e303ca434a9c3c3bd07614e16208845908954e0e11a938185de09a29bfc44d018a09a23e9c4ed23ce1f4a9bec04b01f602229bdc01f004a00ac01890750a611eee3dd87cca6f319ac3048630a6ef12d49bac4190955165e2cb81c687af161c0da42f183da0bc41eb537383c6045c0b253718196032420c805b006506560ca8176a6df0b9c137536d80b6123c21d536b8b060e5c0d681c31cc94da60f48164893716a424d85d2a6cf17ec979907ca6cb042c2ff51f98c121a2434392750cb6124c15591f907354d669ac879ea6c34d849b189a9026e2b129b1c131027628b29b0c9cd14e204cc5bb535f80da01ac11181a8907720cc425813b10754d769ae8867026e21da9aec133026222e29adc06d02ee009c07253598fce162a862d0c503a94d5e1dc86e8a6ab143c36686a4a1531be485453538a2217cc2ce925f256d4d460f992e0a69f128c261534d8d9a151a9a5c32502860d1a9a4c5b70b1146de00d91b6a68f0f3c1f940b780ae02da9a2c09b0132485a922d24500f14c9e06b80c901360254993534389ea180a99dc09b012a00ac00c933aa683198c377533f8c96123299ec20503a54cee26184c109ea10f299cc31b02620cda99bc6c90a994cd62d592a6a6670f441f2533190221e248a9532b8136025c2d3932aa65f3c6c76681cb1e394cb604a809905ad4cae28885a0a653025404c82d8a62f025404c829505ad188e31186a49f430f0c7d04feb84223faa93ec4cf24f93e8612d82d89df73e8498b8f33039a3bea98cd0bf10493e8698c8fa0a54b1aac95253278a0a1302992c5b70b154c8e01b807726434594402517d8d6a0c7c19b917d06ad4c7e35a831f0792434a77bc1cf03923bda98ec0d701aa026c04c931ba432197298ccf27039e3bba98bc1c903963b6a98ad10102bd4c4e0b793118a1e1532125c6dd0493092412586a4a61f177c0668502a61b133c20a84532233446424c46fd80ce08d437e530b89a6105430e8452a61318742285307822e1cb2982c09309a21f22981c2ed03da44ba980c0ed01ea386a97fc5e70bd63b1a97ec23504a14bee0fc83ad037d4be635b86eea5ef042497ac1f501c9013e0278088903f207c40752f380da153a978d06f05514bbe938844aa5db062c76652eba1ae162a974c7df0e3d4b9e08580fd1dc54b967cb8f990c323dea1adc4cb08c649e4228435386a61a241ad4f0785be0b8478352e38dea1ba289cc3fd03e644e41f441b383c6045c0d952e181320bf4072473788e6148c39b8076a5bf044c08b8ecea5bb0bdc1f447378e6e04fa396c0650e594b6e08981cd03c606cc8b58160a30f461c8af52d98472457a96bc05d00654b5618a83c101560b5a3bdc2df061a1dec8af52d385be08dc15752d189ae185c22652cf83ee04840be511b83ba446c0b152cd83f20eb417e83e0a5970eb485c52c9a1761eba963c4e521194b1637b86e8a587) (ReplayFast.packedGroup 6 0x8400b837f1cfa1ba2749c6cd26252246200847d08e6230c7ad85f10be617bc27488911fda3a4c15190329d2701b47c78df300de406c4058349069a40ec74983f90dd13a4e6f980db01b20f843748021002e0d0c9f648918196115406e850111863d6c20085f10bde13a475a84ad11221ba2748c5610aaa2562448c4551eb60d0c200847d0042005c0a9814b0a524fa444880dd01b20ef40aa92810bc13a3e078806f20123c24420d321224917c627484551bfe11cc23c905520c24e8c74985fe89d313a4233882d0be240dc23e82a320c920b68fb82a308f240d2274c46700de13a480f85f1273d13a6170882d01e211f40c5847909d207a48c744e98dea1be406d80d909d20fa4420881f06fe216a420c37f10b920b60368f9508f217c47c944e9a08217c4821440191863d6c22a806d00d63a4420088151d1e4e7c75e8e511d8211ac757829d1cfe08d475086f90dea17d41518e711d3a062407b8841214e13a441650a780d6036c06c8f079d4e0dfc1f44ea180d639a469e8e9e905b0b840ee8061069a0fbc133882d21e93a3e03588151d22115406d80d900de01b422f84591d1e39547648eb30a7e3c1c37c86f50bea0a8c73a8ea10312210488d90a72212249288dc0db01b201ac493910987de0dfc1f48ea8a14f03d403086af22b2203c83c86ed0de2135c1f7882d22352106420885d10b60fbc40fc81f22b13c1e734806b1a823a7e3018e938dd23a060d18021002e39f61a1814a9cd3009400b852b115716b421c440188aa037406584010a01226603588959d82116475b482b85c208d43b680a308861c948a2826888033d6c4618e91080238a441585f30be217bc036806b112a39447388eaf031211c4374806b1d820a8c74e806f1d1a0b8473f82350686226401080171d3d22661a1806f00d63a340368e5101b60364010801721520ef40aa814b1cc60dfc8b183e11d4d22562f985ef01b60364037806d00d6008400b845908ca3a2c7278e6f1cfa3adc11a818905463a6c17090850686225485483bd02aa052c730837f22c60f84752489580d620dc1c6837f275e22ac44c8895079e3a92714c06b1c3b34f422c8d3a905701ac14e882b1a8a386e2328d3c905717cc8428e69053a0d1406d80d900d6008400b802302a6052c961817f06fe49ac13082c7077a0b441f08e8108b2119475b440191863d6c74885f32796115406c8017004612b425c8eb527d642141a184011c3a0a5470d8e2904c20b1c1de8155105538a60108017029520ae035930101b603640bf837f07c220ac7404e1da7963d6c4618e91095a12e422a8eb527d6100484283430be6036c06c80cb0042005c7838e1d02aa386c18b82c30296036c06c817f06fe0f847148e8180de01b40358e511d1a39c47118e631d2e3a9c0e5916c9c5301bc035806108ca3a4c73c8ec51c523a0c7338ead05da3a0270dc06b1c35387606d80cb0042005c1de814b062e05fc70e4f07a7d601bc03593929d03024c26790a6905701bc036806b08ca39647498e791d8a399c29f82e103ba024c2679306880317cc2f885ef26ae10044158e69868a008400b8e25871a052a200c06b210a100470dcea308ca3a72415c3ed060e20ac1e082da905701ac98080db00da018401182c11056386c7128f071cfe39247348e8103ba3a1426791089e0f010489080a29d0b06240ee821a9c4b01bc03582e105be3a1270dc06b260201bc03680611c46386c7128e171e0e077426790d4a7d73d6c31e84551d6a230c7488021002e42141a193eb27db0ef474fc14b112322441c9837f11522254743c6b51cd744dc8644e1d80de01b403580611d3a3a1c7358e4b1d3e38740ee853f0126133c075911b1d320e9c1d28e5d1d2a0b9c98353eb9eb6115475a88c31d2212b4842834301b2055406e90150a524a042f093e9a79a4e9432750158042005c0a94eb5804a005c354843c9d23115406e80cb00d63afc979901508be119422c8ec71d963ad414e93a31d221b84151850127cf12e416d88a0a747009400b84b70a5610e2748c06b202a4bcc0378e9101b2032c2ff81a3109e15e44b393a3044d25e601080170d561aa40a848e79fda118c7f748c391ce4f2c41e897b27ce25e432188c2a7cf20f44bd93cd0ac22582473d3cb11cd4f9606c80cb034608a2473c83d12f615b44a848c3a79620f44bd8f5b0af215844288961028e3e6c461897d0d9a4564473881127c71e24864539f80de4e7c80e53dd88f2403a8fbc47908fa418a7add1f700d638ec7ad939188f23d627adc06b23ee38ec7ad806d1e42115406e80cb278e17cc0d4818b08e63d5c9ee884f0aaa212c95b93b1238a3cac9c88f36a7bb01ac71d806d1e42062c2f981a91e6e009400b93350b9210e49d884b91e564e469c88edea3ef119c8fb5391839620ca8fbc06b23ee4e4441e845927c638e29c8d3cb00d639048fb93e527ba11549c893cea7bb01b403593dd03514f9603584591c724f8c428857912f54f8e22a93e1a66a4f128fbc06b1c8211548fb902500d601b471593dd1c5e4f7e0c4853f109d4f762f993cf88be38fa8fbc06b1c8201b471593cb23ee38bc22f853f1c7e17cc4b051f780d601b48fb53cb88aa0374065806b0bc613ac9e593cf0a0a38fa9edc7c3225a428c897800902c14f3e2f193cea7b3116c75950a78082429a9ebc69f0d32))) (q (q (ReplayFast.packedGroup 6 0x213c4288e630a9e17240e040a780d634f405386e9081608c42fa86f525e6259a053c06b00da3944089806f1d1a03640108e9502c21cf489980a71cc606fc748839707523a9c74b82ed25b1029e035806d1ca2044c0b0873d0e46009400b843900de3a34065808f014e388c95c84b9015e3aec75e82cb059e132474e88c301f24c1a053c03f039a029a25dc06b025a03640108e390976070473144bb80d601b47288185025a38e439a8e23022634f406e80cb002e078c0b0873d0e9202c40578e4310ee12ec25e894d12be14d40d6937711fa3aec1de83d70dd23afc2fa9098897b01b42a793c9129e06b447c83bd0dd2102c2fa8230897701ac25d84bd1d7a11ac757487790f64f2443b4e4380d601b47288185025a39c40d481c910651cd6035806d1ca2044c9d88e6303c61cd474f4e3980da4adc4a6854f0b62172441e82ad92a215cc4ac41b3861601ac0368e51025a115406c80cb004a008400b8e391c863af40c288030a7a15842aa846b1d7e3abc4558e810c0639f40d98ea7055a398c9d881bf256e16641de80af23fd0ab6035806d1ca2044c0378e8d24c61cf487d913305da032c00b8e9f1c46476c05782cb1cfe3a5c11a82ac9d3f00fc0e6813e8367100c03580db01b23a4473183e700d601b472881130196005c1cb83bd015e388c01f81cd03663a6e09f87390e953a4606c80211d213a56035806d1ca2036401081e903c63a9c7318e91874e06fa73ec8ab00d639f2740c06d00d61b642fa81a910b522ae01280170b5622aa73ecd3d0dd1390e185806b00da394471c8e431ce20604089812d08aa037406585010b5a06a42aa884b0a6a12e4711803f01d6482a721c06b00da39442f9853d1d7d38e6035806d1ca238d629e855b0ac220f44bd4e338c360b8407a928308a6003400993889c6301bc714c6c90c6d230e17088c2925f11849ec48c385ce3a5244cc34d101521060c3882da40a01d23d4c71500e9170e2e187a90e8917f61a480c6881310249174401846a099a1a8c665079e4be21a5d3350a090c2e18584010b624bcc22a8025002e0d2c2d685ab0872008400b835102a605341c58e91129a15b44b3435180d60d4471d84731ead0d4623384591c710d2e1a5830b080216c4979845501ba032c036806b09fe16bc2fe902506a206a41c882308bfb0c2c22a834b01ba032c27f85af080216c49798021002e4e740a9838b06a311544978e9112990d2e18584010b624bcc750834b27ca0d44416845500da24bc239847920a63e4c295853d12990d462d8834b25e61154035892f08ce117c29c8459129a14ac759434b8042005c30085ab22e90c2e200830b1d420d2c2fe88c30b624bcc22a806b08be14e41a8902512c2068c78c4351a5e60d422fec06b102a16c4979806d1d7a394476085e50a7a25841a8c5fb0bfa1b640d189670af2213a1a5c5b125e601b423384791f26062c29e884f0726068c4b386010ae62582185c30b08ce1004420830b278e16c4979845501ba032c037806d06963d0c7bd847308fa14f4719901b06a240821a5c40110820c2c9e385b108aa0374065806d00c20d2c6bd8f211f0211cc23e8e3301e20b847c78f97053a422c2808f751ede12b401d819303c23e4403a93050e290d2e200884106164f1c2d892f308aa0374065834b1e9240cc719847d0a7a40e41a8ce350a010d2e185818b05c20c2c078840103d616c4979877506a20d2c23e853d109e0e4c1c3896721d622f2418c0f105c21f243968715000601d2185d3c7080216c47188e3310824bcc22a830b10623ad444c86e921161bd474f489988aa20c475a806d00d6394476086e90a7a1bd473e483180d622642fcc46508e23aba185c5b11c664bcc036806b061634f474e8e510a7a1ba406d80d900d61b6437c85f912ce245c738857907de3c1c427430b8196115406e85010b6238cc979806f00da01ac26a853908b220c471a8e291d361ba436c86f90bf2245c737830b1c9e3a2c0ee93b89c6b0a749f34e338dc23a042ff4e31908210042d892f308aa0374065806f00da01ac0308e351c7634ac7158e3309aa07ac2a082e108ca11647218e391eb6245c28084b9061638543b6829d008238c27adc0dd0196141437c86e9080617fa420c06b10823d6c71d84650546390a7adc84108ce11f41518f5c9d433a8423393909d4301ac9e78e3a908310044208ea109d13c662f38e749d431b842d8845501ba032c74091b29083210427448c380d6119c40a845f1d91210620088c308aa037406582a30a0a0a5437a85f91082119c20085b125e63a7e200806d00d614e4232896712d239e472c915927be20441c3837f0f1222f486488e29083032c22a80dd0a0216c4979806d00d621047288ec10a7a39f63228966908325e425c847d00da3fec8088f971e3203bc0c3884092f311cc23e9056918716c422a80dd01961ba44bc8eb5034638a42ff8505118539a62398df29187119c6fe846f1be520b62d892f300da01ac73892ff1ca214f44b044e9860e01ac151880309d220b475e44e988ca119c76444018802119c27445ef847242ba274cf5b1186100427484550bde11cc23c90531bfa39a474f48918c324e0a2f8c2e7225117be200847d11863d6c2f885f30bde13a44488ffb1c0239f43748ea1275e4112750c06d1f2e07740c380ef00de4f4c8104e7d9c02) (ReplayFast.packedGroup 6 0x10144a8855d129910162b4855712c10c2e428806d0aa615a4427885b2742153a156c61d270101861858061055a119c036806b025a115406c80cb1a5a117c22c8e551c9e21dc2028e531c2e4f1c45584e925e63d6c72b8539105e259c37a85ff0726089a417c06d00d60364010856d1c72257c2c381c11c8913a6036806b025a17cc0d48e47031e13a2416c5af0a651dae2c185d88e0316640e045f783ba03d439645f586924b32156c06108ce0ab2221c397037d10e6036854f01ba036438042ad80c20c2c096806b08be116429f84431d6617d415689610ae617da156c45501ba03640368025002e153c15684390e034adc2ee45f788aa1dac81245f580c2116422f806b08863acc18581850a7e04b422a85f70bea4f841c9884e8beb22ac0358d41025a0364036885b12ce06a42a793350b9217d4445895912de1ba49b5813b120e0eec46645f788aa018422c845f00d6110c75988ab0616061429f812d0ada38e49f0812d01ba0364065806d00d6008400b884f129a257c0d4852f10f607049b58e6511fa4b6c7139377015e02c476183bd0b0e42042fa8ec688870c2c0c2806108ca14fc096806f00da110c1028701105a17dc2f9935f25e6245c1c989670ada2534297869b0d4620bc1f983c706e6238c1e78968905f1ebc409915912d120b622a80dd019613fc15689610ae61dae1c98966855b01b42a793c90b6220f415685670ada25ea380c06d109e153c2d885f31059110e0c2853f08b2044c096845500da01ac0d4884f0a9e16c441685c90ed639bc0ee81610e7a1d1439f87230f8e1d7422187008ed710149d8876a905b214441e857310b51dae0358e1910651c0622c845501ba036c037806b1d161c0442c861d0cde3ae2380c0dd019601ac30984530a02001c20a84bb1d6212c4710444380da153c22c845501b201ac0128017017a110c42c93cd0d92212c2a68567042e0724935843d1cc113a60e78832897b1a6c3518372880b037406591c483671dac129418383d6029e2a0816080c306cc053830b080a12f4030819108f240d43808f0d01d200e40c1871700e9060e07480390e46028a030c4bd03660c2c0538039105a060c03084e90e024e7c89a87170ece0a748bc93dc89d3032c00b84e9016101864168113030603c4096845501b201bc030884123ee21dc23e902120ba0b8489a87150e76498c82283fd23c220bc8324877804a005c25685db256e10e2420c82d030603c401c845510824e7c89a87170e46028c23c8f14908303740658501095a060c078803900ea1c5438b8723053a3a3c17080a32126018478b8f13105f07ac982482d81e200e4036847903223e4c03a87170e461c040518eec8e03032c00b84b9016112f60d980a706161c0420290331cd2115406e80cb00de01b40c884731f1e406c08991350e2a1cec282806d1f1e01bc80d92632076422c2f98e9120aa3ed40f3923e880b101415184bc8e6b1cd4237847520c51cd6829847b20ad1c0623c847320a51016151840708aa036c06c80cb00de01b401091f70e02089c8f0817f080a0b0c1de837f037e0f847b3847d20423e5c816924320891c0606e80cb224d13a68fb84b912f112f622a8eb51c020b3623a8df28367029c0d982cd1fb211f41518ffa884b07a49e942cd861601b40d98f6f022601bc7e6812d014e4efc06c8021226a0b8438a87790e76498c7f182cd084a3bcc97d81bf1fa60e5c96c44258616029c0d9812d277e01bc7e691350e2e1d9c01c80cb002e02c42128ffb08f611d47fb84b91fd910960378fcd22f20a747df42cd80da3dbc089812d277e01bc7e691350e2a1c5c87d872301e200e422a813f0a420b347fb84bd1fda11d42128ffb01423bfc14e8fbf0dfa024c41784b11fe912f60128017087212e40508efe859b1154273846f278a239a0d9c0a700da06cc16684bd09d2077423c8f9289d3029c185818d01de00e4037806d09d240747c99035022644d438a88410e76178c71a880c89d3029c185818d01de00e4275882c897b06cc27442cd8366029c185818d01de0364065806f00da008400b81cf039212f480e8f931e2a3ee40ee80af037e0e5c38082cd058a403c8159125046a0b9c8c34701804203640df839700da3e4c037901d206a1c0489a918f0e2a41043bc92fb25b240aa380c02105c20bb4173902f25f6409a25ec479014d0e9e0ee80ef108106ce06d80d900da06cc0ee81db03be3d947c384bd07f20e9c1f344bd8366077403681e11f2a35ec84293c68367115406e80cb0a0a029c185818d01de00e40d982d1a3aa1d720d9c5e3014e0c2c0c680ef01b201bc0368021042e073c0d98f091de63bb40df82d1074e0ea478792431e150b4618580a70366073c0c6812d00da3bb46ab806b210a3c5c0d492f3097906ce0e4818d00d604b406c80cb00da008400b80b1097212c40d982d1038249842398df31f1e421482a81a9097b14f442742d188e63ed20d9c0cb002e02bc0e4818d01de00e406c806f00da018401082cb05a20ef40df8fb71f563ebc7da8fad1eca104c8928113097a1c5a053c30b0366029a25dc1cf097512f604882390e0112ee07580a0859f1b341b940a780d601b4728845501b2032c0128017030a12ec29085670a4615b47578439059e029c2d6822d04520e444bd42cf80d601b47288185025a036401081a91c86)) (q (ReplayFast.packedGroup 6 0x3c1aa14c3cf07e1509e35c86bb17c950969ca86ee8fc31b0c37a87e0a5d71ae42de850d25d61bb2a11c6f52685508606885e0a83f13e427880e499ef29242b28cf6a83b15742bb8a36a837157466853eb8d921a944b0c60b12c1183630693eaa833155c67d5417885a14ca5a9cb53242a2d42a0ac25704be00caa09c6cb04f6182c31b5411a1864372a07c5710aae28d29f8d3f10f0d503635c850d0b7a4bac3784cc5997216f4662540b8c8e2002a04cf07219a4b12a03d0d9280b4b2419b44f789de13daa01c64d100150060298150a7ff03442ef53fd8aea324a9fdc0e109fd2d9e2b78b66a7f304940bc53f7821608bc9fac0e10a054fce28c86a4a7e3430c2c553ef8b72415295ec3b5257a0ec29f6c3c71f994fae13a8636a7d31b2c31b42cf82de0b3a992c50b26494f969f293d8a7cf15a42b6857114254f962b5856f194d4f8667285771465214635d8850a7bb0c6c35a8354a20b44142a44f8f9f1e2dac5c7856716f53e3e9ee8f8f0ae62d8a9eecb670ada2dd29ecca4b1432159c518502780c221127d5d3dd1f56409c9ec53dfa7720eba15ec023049a0af407253dda7c24f7c9ee53e1999e338c2b08c8ea7bf155c2b68c96a7bb329c2aa8cf8a7b333542ad8c92a7a31abc35a86b117f54f3e1d883b301324ee29e5c09701320eca9e3c5770aba15cc50753c5a78a15942bc8c96a78b284c2b08a34a77f03442ec45e58bca412c2f58fe68bcb179c2f28fe4a7730cb41978032a75f038c2ec50e1a1c2162a9d1c69b0db54e5e9cb86eea74344d41e7939692f700cc196897aa577169c95d50398a1e40e29cfc20d03a5461e2db9186a73b0f3c8aa53938262082c8415391851618d29c7c5bd0b6e33e280ec211203911de23b847108ca414a9c4c5bd19ed4e0635083aea6df169c288852d256e4dae20c935580b610ea9a9c6c90d494d3e1089346a69b169c288805d00b214ca387c70f0da54cf61f483aea677084484153218ad22fba989c6c50d494c3e09989d2a6131a443498630a43b070490e83b28c7320440988638a60f16e437647f18fe2203a981c31b0d7e1c2a980c6b1167543961e390e4a5ff1b2c93552fd822617da971c75526794b6e3319134a5b3088c2ff52c586360cd2943c5570ad233da93dc055016149be18382d2a4d709ec31b5083879e420a933c6c90c61498e8d78828a43b070490e52598d5e1adc6905243875e07e40e0523f813a4a1a74ace950a9d48a626d8504a417455c19b831b174d481e1089205841629228ffc6c90c75403e1e0900ea3ef06b455a51e18cea0fc27dacfb51551476e8ea8ca50af229228eac5730aee28528e2c0e107d146ce34386f0a363026c296852f083246c28c3c5b919e145e61e0901aa2eb046c0a5516da4be17fa415c0ed105545ae0308934a2cf00bc00f815089ef13dc0725163840a0fca8a8c6a725c544d635d83cf0ddd44a63648546a24f091c90150c1879645648609202a1d3455c8749158a24318fc82a88139026209288dc69f0d32151a884d0c921f7433437750f583ee429e09081c0a14b042c28250998cfe0fc2841c78b2191415635b93d0a0731b142a350358d8618c2819c29b205b0a8416d4f618d0219d47b0502b827604dc4d750278aba15cc646502580660cbc40ac51b0d49200e40a8802a04304ec09b899ca03f16dc40f501d87ee456c369501b8d4e4b12808c3cb1881403e18882daa01313d42fd4fd38ce21bba409c81322b13f3633292f89f7f07bc0724fb9a17643227dbc1370276269a7dac20d140924ae030892a9f5f08440e94fad810e06a27d5c5670ad2154c64d4f978aba289a7cac1ef04593e4e1e8914f1f23441c3774f8f8ace15a45b54f7b8ad215ac4e847d381e61f4a7bac0f3240d01f6079807c9ecf03cc9c74f5d80ce4c0a7adc4dd261d0d6e079835a9eaf07ac8524f4985da458a721c4e71c853d0e08492589d3f045474f4f218082028a497c469125d25e6233897887af079c1eb4f198b524d3a78bc5ab26a53c5635493549e2700ec97e4f0d89ae4c222c8c50d0b213c2e26784948b8f07b42e3481980d22062473c1fb11cd1c060fd870088734cd421c44bb807e12ea784c5ad267506560f881949e0f0f3c86d4eed820202c2761c1f523c13aee0849228900b03a44024e9186423a422cbc1fb0b2d3ae60fd926a9d6b0bec8414eb19d3a2412750c61d0dfd3a76047809107413a5e27282ff01c924fe49f92b712753a569a691049d230eec1d747298e52000400692ee9d1f046400d802f087a4f2421d4e8da4f609aa745c6a10c6d3a060c393d29cff03c437f4e7d831a00e48b34e698822113a05ac10101691bfe93d86fe9ccb1394730c2010bb9395e11c936e9cab16ac2974d278d7a1acc35c8d269ca719043228d209c87118c39a48159c862052401ce4310063b22727cb69192204ec55a4e4388ce47da71cccab0c7e32a22cbc1290b2d38d63a081629c4f08d417682669c4703ec9374197809a04640cb814c9c43169470cc5110b39385e0fd815492f71a948c689618c1a00ca4a8c3eb07d20ee41da494f820e121404448f986c64542473c4e10b321772461c60f09421962455c11906be499a43bc23b04fd216615d82d290a3199437788250f2a1fe41aa868b0c4121068b581b49067015c057482f8ab2157c2b28ce289d308a48548226880b) (q (ReplayFast.packedGroup 6 0x264a42ed4b312d11c2e4b489750abe2172205c40b12d225d4036855d0abe264c42e883d034614f429c85e71edd102e010801702a608c44ba840b12be20f438588bd12ce21ec47188fd025a43b4486d3e3104523f643d94c50aee0e34427487b80de01b443d83c706e60c9c47e83cb0aee245c1bd884e90f70184496806b21da207c2bb88270c7a213c3fb848f06f6139c43d8917042217b2385c40b12be20f448694b312de20f44ba870b0abe216a385c50d12ea1ae441e812d121e23bc18d90c90f0e41e4861870b0dda41b430289138cc63e32487c83d12ea068c1bd93d51ee1243641e891312e9102e205890f1219244e2ae88cc921f14444ba855d107a45ac3cb8946921b1444a5d440b881625d2433d0bd03a5102e2dc851100c224f4a5744038eaa3eba118c40b01b6036420186c707d21b1441e895f12ea179c036806b0462219c0d492b729622c4441d855f298a3cca433c40b0042005c1c9814a8817100c4ba840b0aba15a42b98867122e244c4869215121d219e4ba840b0aba52e4201823112ea102c2bb85730ad2008400b86cd10ce052c21c884a90cf4bcc2d8806d00d6008400b81a902a6252443388d9242a236a4a4c937242a2522433c06f00d60f3c7839399103e20a4183863d0f660aa4433824f2811102e201897527aa102a492d0cd22ad102e4668403124a222c118840b1ee3259c4ba80dd01b201b497c85df1ee214fc7fc440b8d9a23bc4c99083081604ec4ac4927a72a515a492c975124a20f436289170b72249aa65c3c9296d5326036806b0351531e036854f11c5219e8688866a98b245c1e788e2a97f135c11a91149f1b124c32c4403880652fc7c654c38f3652daa60c1ad22c152fe4ba855d297152f609d90c8a977018449e892ca9730184496869b080a24f63cb893ca96f0c741ce54b5885e24f2a59c55d12e9450e0778215228601da4bec45d20b1257e4ba897d0b7216dc4af54b190ba16e44274f8d871e3e32a57c92d0b7224da7c6c403071a52bc42d4f7980de01b47c68f790c3a3e1aa57c9670abe25d297cc9930b72259a205c6c522d648544a344038816100a45cc5af0a59102e20580611261102e90a894288071b144ba8403119a15a445c440392ea100c205838d0ad2212a80ac38d1095102e4ba85770807037406c92f30bba1b144ba8959202a100c2b5885a88071b1436686c913224bcc348869d00da01ac0d483fd0806102c445813b25f20ec42ca86e8a95b000c0b052f991de264c06d80d900de241c1f5915707a21e1c7a08f4f20f2187497c54ab80da1532a54c18107e5496e11881a88dfb00ec37e925aa94f192c31b54a58b4e1ba2a51c31f07920d52945c3bd2515528694682bb270140262d69008a93f0604a4f54238b5a508aa09c64b282521661de88589e4303b479050fd8b4a43f20cac119032920ae034882a8e5f019439750d383b6434a939c1df24e547ae17391eaa7b701949ed51158c3a4454156549f83ba5082977c7730e3601d400282689ecf061c7b3846321462034008800325dd52762d58602a937013404454998c921b6aa4bc13b22ad52561e186e8a927042c8a55491a1de523e85e9156a5274a4c369548d85f24bdaa02d40528ad522e2db90daa913025404d84c2a90f025c04d85a0a90b05c42a6548385060dca24ac587092952068e99452a8ff1a6c34e812a8ba7174c072547d85120dcaa3dc273049951e631786a4a8ef16c42ff5459879627529f2c4db09fd4e3e9c793e51a194fcea2c8c869a4f1b349f94d059a4e341287dc3cb21f6454a659c577196543f62e492c0827f43f409f54758b9217faa39c6890de120563648814a8b7026ca2d54718bba239ca37c20107612bb61e783cb15d951b61e5839ca8d713742ef546987922cfaa33c69b0c6d51968dd859ea8c70bcc17c865aa7f703349fd5461878e0f92a2fc1f702ed51760fb812102e9516e20c8032a843044c0b0441f883e12aa3c5c78b0669201e06694208b0b1e6c403858507394aa635d92a8a76715049d95459988e0f245fe545787960fcaa21c1170bed4f1e36591d30d493036a218c0c973b0f2c5ce53c5a78e4f12a2ac1250d49514e3668814a8a30c8c1928032a3a70ca4a284b2180ae474a585cb0b1642159c58a5451865600caa27c4dd09fd4ff69fe8a0d0aee323a9fec5710ad2284a418c0671061303660683d1177d4f962dc8cf4a7b34f949ec93fd19c50e7e1e586f1220e0e7a4bec97d12e216cc4b44b1192b6154c4b449b5962226d2a26c6cd0a360cac3524f9187963e441cf544b87960f3c5d15441a26a5104377544987960e6a4fdc3c913f5511e2d98a3c8e5301a439454458d9e1a92a21c3cf28830f2c5d5543f82e64ab2a1ecc750b6e31eaa1dc11d023e1a92a13c6af284d08be06880e1045d50e60f983e6a86f0c7418d8ba4a6634cc48ac543587963f32682c6b11a09204e59683d116810f6e40993bc87b30f641ed49b5936a319a588cb110aae2c442b889fe98bf005c012806b087e1232588cc5f0aca27f2582d437286a15bc2ac8c9a936b31b42ac8a08936726d42b68571136526d658285791369289e2b68579144d26de58885570ae226da588cb110aca26d2a1bccd51462158c64954359432155451d5433962a2c6c2ac89bca86315349158546a85f1a6c296542d819e03341f4542b8b62) (ReplayFast.packedGroup 6 0x4a04910ce170b3547d600e91f4a3cf03c48925143825a4a9a891d48100654456272948ca2070aa40438394a1bf07eca374fa98a2e107a7d1c0f101ea03e473a4f6387de0b8c8814f3b8e32449279bc16f0a993cd635494a49e6316dc9de47bb8b4a0702214c413092e1eec2144f2f8a1e4a9c296805b0ec13cae287929a9e534cd42d58f2380b614b278dc3d1063e0e6a77ed2370edd340e08d811f0b3933b604c82ff292529566818a550ab233b2642c2ed04d9302e30d82ed22452ef66428c0b07a22ef2750c4d71d413bc607480789d3f41c41e490de9d0b16bc29a4e4ba72a4d1a724d3650bf539167228d81039e352a722c1cd03923532720ce41039a072477e4e419de2073c7d1475b8eb63b7a432d2090cdd218679481cb1e691d6e79b81cb1e550efe26b83be8e4f135c11a83bf8822116488a43758472135c88a421d9e763b9c0e58f308433073c0e68fa8831b00ec03b40a58b561aa485494b106ea029410c818d043908663ad80a506ea16ac37c82050bfe180c1df94b10bc60fb402080eb10c22194050921b0e4e1d7c10c81df03ba064c726475b814a0dd41df94b107da178c720875b031b0634052817f00b60d140a5802d23e539060c981891c951d6e3ad821d832608723adc0eb013e440c39380c10ebe086210ec1891c91029607583bf07da178c10e875b0e46029271ec02d029538ee08b8160934750ec0a543758b561be4102818d0bfe046402d819924560dd40a54739a54a052a204c249058106364d1818f03190b460fc83ad24b9063607594b1077e268c29085e307da53140c6820529ae1be410e875d0e723a7c2d585ff08123d94722418d8bc60fb407589a3007e0efc0c682d10439268e10286f90b56268c3014e2189c24dd24d1c2052962535c99a83bf0df238844d180371c7638f40ed81e11d0a517c7974e3d8df203aca5883bf040a535c71089a3006e0fb42f1821923ce1d7271dc3ed1c76081437c8f6508123c6c0c981db228538ee0ee81872285268e99a82051c4a3d944d18e3a9c4b16ac2ff4e21840a1be420480eb29620efc1f685e31c4a076c10c875b0e4638847918e3a9c430fb407583bf0bc652c499a820529ae38940ed82190eb61f2c7b18e211eca268a710ce211c82176c26a84951c793d8e1f680eb077e178ca588f631c49268e71581890a7e268a7b2d3350b5607fc297851502ed3d8e0ed82190eb61c8c791c03701413a160f081dd1e45398e2c181c0877f0efc1fc85ab0df21aa437444098b5617fc75c852e877f16ac37c82050bfe10240e781cb296216ac1df852f1d72389679584671c590efe37c82050d5216ac917840d0772385c02d86f9040a1aa42d584092962072c917840d077e0fb471285e302220464742818901d63a140ee821b0eba450439f81610a7e48847314e859c8a119c7b24e5f85da1f22204c5ab0df2081474285ff00b652c435493571c2e4a9420481cb02fe052c08c94d888131be42d580eb0396081474285ff0d524d5c70b92a50dd2016c1f685e30812536c38d875f0436077c0ee83f91ec61d8608c922c88131be42d580eb2962072c1028e850bfe1aa49ab8e170dd20fb42f18e5f03be086c3b087850811397620a84cf0899102620487811cb9397e1fc8e5ea9b700dc03b54d9832606247224e859d0a3952997c0cd01c21402742c20501d652c4a6b9335039e072c04e86f907da16ac2f185150bfe3ae47168037032601dc38d875f1d0a086c99781d902ed535e99a86f90b5617fc0d4852f06f607fca6ac12502f9533600d94cca9a70c7c1ce54d183f606faa67c1ff02f51dee11b877aa98b044ca6254cd805e10ea928cedb1d9a3b3c76a92511dad530e018802f298553160ee8181039e00fc09f821aa9870cc48c654b1840a1be42d5838d296152ee26e8500a97312b428054b3882a133c24b54b1a10e180aa57c6f50c0547ee07b91faa8bf0484a2f4151809a0542a19cd1719ce15a46905409a50611349f1c00d154b004c85749ff93fe084c10889a293ff27fc1068aa495bb2b7463e8a0b041a2ab256ed3e315ba082c52653e3842608444d7466989b219a29eac4a325014c660cc92f9823205e28f9c05d04c1469637a8800a2ff19fc9cc516187760d1a88ec12d1ca942f60a38530a12f1a8c34e854a936f26dca19506d862221627eec4a90b353e3628d854c9ee30174a2d4441896211027b5c6f50db539fe1708e7e9c331aec98c90da962307bc04b810b223925be031917e92d307ac29e942092bf13549c24959899614fc9c24949820e01ac10091a4928f026417d80e4927b133c20a844a922f0484380490f896202d4058805510b11cde01c8736920f07ac8f948fd882211642918426917b040426d84b10162007c255487b9fba3f642a08f6a90bb530c3d647f38b4e3862385c0f100f1102e2178846880b1824946430b8e160c2c357897500c2102c036806b0aba10142bb892d256e213c4af81a9040a52d4283c48d091218f427386d30a0e17b2185c9750e16102c036806b061616e42af8553107a216c4ac916b03524adc102896f117a0f1c43d85ed0fe61f8c8b081ab10ba14c429a888b0d461b9c0d683b1120d21ee2a9895900d621ea45ec06b22aa209c3fb909710f7139c244885d885e251a185c9750816259c41e895f256e25342b5839306151c2e385885d0726))))) (q (q (q (ReplayFast.packedGroup 6 0x4bf205ac03f28de02d415380b79bee116470040b5807e51bc05a82a71bed02d605086a90a46324201fc0a1016a02dc01f817f0d4e085403d87150e2e1ef488687b90566193c148829d0546184c1a78dc51b6237741dfc23505c209a21a7ce6908a2113c6e180c5002609a2159d46f1bee23f47004215a9ba25e205bc03f02fe108c10a82b3033a424c05b834f0e2a119c39d8d7b12d237fa159c6a9086e12e4211817f0566119c05b8d9f1aae1c5c39184ba85671aa421b84b9095a05fc03d87150e2e1ef43918d81097645da10ac6a9086e05fc10a8479069e0acc95c87d329e10ace37182b309810d3e34886a90d561a540ce854d191a2d9409d8ab0856704b437186910dba1a9c35486ab0d2a06a43018f8f1f562dac15985470ad2245c7228aae842b05fc01f8423016e1c5c39187150d5210dca378dfd1c16119c14e82a3042a36d46f087d1057b3c846ad42b3991e04ec55940b78d5201ec03a847908ce03a46fe8df3016e355a10ad10d0f7a1a9c327861306b624f4228844f018a135426b801304d2085470686291b9108563548437095a424c70340b58142085405a8d330d4e51bc6a2864f0c260a441518d351a6e0b8411a82690eee1f1c69d8d3d29ba39a205ac2151a660284353946f1a8a193c3098291054634d469b82e1046a09a43b787770e461f1c7908d2900ae02d469e4215a8de0a746a240b58d5202d422c845f1a76350405bc4b9086d02d63548e69089e34ec207843c807f51bc35386a9000a00e401f8047008a351469d8d291a66193c21b92b9050e0a6430984b91a7a34fc69a8d371a82133c170845f23521142050c08701423dd414e80b50072011469940b5810e05fca40812d03524c740508f7505220a7415180b5016e1224354805708aa1f4421f94f1042a17ac6fe8d4129de467c03d4215810e05fca40812d03524c740508f7505220a7415180b5016e122422a87d10dc61b743018cc0816f1154080847f042a011c05b42159a7636746e18ddb1be603bc1708ea11cfa37e48e68de6816f148c05b8d3d1b3e01ec07787170e6e1ee40088426816f148c0808411016e12c4213890f0f6e01ec3de893d1a7d02de05b807b1a6234d46998d37046a0efc07a8d47239a137c69c850303be0fbc2f182150afa1f7c3b140b78e2a1c6c3de87dd270a15f426385e30a0502d6043812d290202847ba82a3053a0a441bf81a9263a11540bf80b7020211fc05a8d9f1b3a36646cb8d311b2a148c02380f105c208d41df923b00f6369438a871b239a1ef43ee8d9b12be15f42c0834f0a0d02d6080931d00da115434986970d2a072405a84ef0962108415981f724da048415e8033006a243c03d8d3b1a7e34f42e9893d0f7a1eda487c7150e2e1ef43dc85d31be624f46fa45d38a4623f421384131bf50ace6c48d2f1b16011c47e93a900f502d6080931d0dc61b9405a80b105a600d41598d891b0a360c11a85d300f634ba2e9c7150e3a1ef43c294f3127a363432a83bf1b250ace080806d03ee4b3c93690a7121e0acc2e940b7810e52041bf80a11eea192c14e82a3052211540bf86e50d52122402b94f103921f4493f80b7087e033c06882d3081e3e8c01c807b0e2a1c743de878529de53ce6ee8d8b0f024b346f44fa39a6a34cc69e94bf0cde351a3e8d4f1096a1f4c69b8d411a7e34f47d185eb09961f4449e47d3807201ec38a87bd29e624f46fe85eb09921f4aa79cdfb1c0a17ac26587d2a9e3015c3548d9f1a6200e403d87150f7a24f4a778da1254b12d421f4f75810e3556246848f254a352e25c927e814305fc22a946f010e52046aa803900f61c5c39187150f7a352c0508f75039e45de6cf893d1b41028601c8f7501d202827bac4551b03356449e8d569aab1b946a28d311a520a7415181cf05b6297a6a5d481025a021c1bf81a90d221a546a592cf122e151a6a5d4811c8a05fc22a803900f61c5ca3787231a9653c429191771aba35546a6847f03b63dd46ad4d4b9b0212ec6a554f18d522b12a77c93d081e106422584cb1c0953b60438488a9031aa4a76948119a153b63488695033a1532a75c6e30dba324e10f85d10bfd2dae35386a90d56324c5b5813b156d53a637186dd043e539e10085fea9bb53746f98467054e34eaa6ec45908e60a9c69e54b18d6a4a4a585c6a70d522c2aa37d46f294a537432294b0a9bb1aa4355856d1c9d53662b88a14a9631aa4648546fa8de18f435386ab29625364a7094dd29cb1a9c3548ce8a9c7173c9b354e1a98a15c431f8a4ea9bb53745ca54df959204dc53a54dd8d4e04dc52854d9a91a1a4c34886a90d2a18c431b854d0a8e09ec18181ff09ca05d498e801b005e0394042848f091a13dc21f54b18c7a1a4c34894b129b209e431b54d9a9b253743538d20a9bb1aaca628b9302762b7aa6cc63f294952c6a3794b1294950ce31f9432a98b1aa431f8ce6a96318f4043948d0d221a542a68547091e05bc0b6931d20fa0e342d886a9296253145eb8c6522fe33aaa62c6ab0ad204ec5c654b18d522b142b48ad8a9571a4434a854709ba123aa52c6a70d521aac6748b9502762b82a46c6910d2a52aaa37d46f29031aac5c0813b159d51be3548cd0a6cb15c451b52a5820203ec247529b8dc61b7427d82210c0549be3658372a46f182432d501b8b5e406a917c3c920e20fc4155926ea45b) (ReplayFast.packedGroup 6 0x4470a8107280a0d6e9878ee280233b7c3148ee701ce00ec23480790e2a1de400892d31db100460868ee302d60424768810d1dc6039c06880cd0e761ef401d86130122352476f846306b620249a9853700221c6c3af90ff01820ba41758edb1dd218b431793f31d9a061c2a0815f1dca0d248f685df07da178c10d53f386da05f40919454a1ff018c40e87c91d9a076c0ef8ecf1db60db4967418da1fe01e2082c10d1dc605ac76f81091da2041470a818703ba0244031810d1dc6039c2318f670a820634772871522821f249f982eb1db6483c77454f587f647b2a79c17f030e05d476651d785be3cec8eb915ea1f314dc2a090f8a7cf4f9c70a545386023524016812729e61a94a2986c904fd53ce01683010c5a0d8413f54f18f7a0d848378edf0c2618a422894ef88d23b9aa71c19322dd53761008655155e1782808c2831da5045e035876f0ee644cc3b390a302c605841a68003022e4b7c76d829b03f24b8476990111dad534614d8ed2a903004400981610e8209a2a37c7c30f8a428c87b8161001e09a2a32c4631d1a5166309866ea80b01ac08280e4a7fb3b9429c8ee51b1a1ef40b3817f01ce112c006800700ee0d941b191411daa3d7476d53f381220ba48974167833a059a8cac2e105ce3b648ca8ed682cf059c6c0cee302d7132c76f416782de059c0b593f3020e36029f9c16b00da05fc1a4819f1c2a0d9476a8edf017a03142638467099e135c7708ee90136039417f8ed70472099c87f916ea7b30d9476a52d7a31a4b5a8e0c36d1da9066e0ff817681f308d417084cb00d203e427284e31dca3b84049819b1da20784897912d08be4f620cdc093099601a422f819b0f8a44b487b912f04ce07ac0f383491d9a4704767419b882a066c226861b1dcd4f9e22f8ed901f200ec03c87150f7a46ac77484e509c63b9477093d98a7224f29d4c10325ce385422f938d80764d4a9adc03b24f943e60be8ecc929313544a48ee483371054267893d089a066c774861d05263b520cdc537271a14fc76681f10206066c0bb945f02f64d6c00d8ecf06920be418282ff0606253c76c8edb1dae3b5477180f9047243e29c6c4e5270b14e4772535381e601e2991c67b25994c3e3418ed8a5fb1a0c966c2a11db14ae630d8268a567019c39990af0f9e004c24c45ef812217ba952ced7259a3b3a922d269248949c630e84d7225a4514226926b80260ab2934c0f905de118c750526584021374035810725c20c1484e809b2431252626784cb1dc23b8c04d8948a48b0a6c70a51cd8002002c922518f9d9a4bb48c74917a41e3b6c0f281e91d9e245c76651ab9db246ac33b8ee6a3570b9407c84631d4246a61488ed4a27307f46c681750036117c23384651dc638544a78ee69b1b067c47cc4671c290eae1828d8c86eb0dd476891cb033a048476781e522723b6a1bac1d903b607840ef8ecf1dca3b6ca2e92cf02fe067c29b8e151dbe119c1ba912d22824e321bac8f91dae51743be83751daa0c04141838d1da60f8411b839722bd0dd696788f91dae3b7ca2e819f1c2a119c29b817f0a86151404b806d1a920dd47748305213a0fac1d592690d490dd61ba8f0d000e49c28bbc2ad1dbd44de30e841109ae114a808c23704a2457c313d2a1296d188e3138622988b4f649fe93e70af215cc5154bfb9342269c2b489ac977b15c42bb8ce0975340446404b0398ca0f2c6144afb977a31141e48bfa95ef2fe464183c918852bd65778bbb07a23022577c3cf07962e9a576cbbd079e0f2c5d44a0b93f62bbc57b83d1160527ee5768af507922bea4f4c9d713f6282a4ebc9d713d142b660693f297732ee41e88c069e3b062c0c881931e3929ce1de8a72a14f34dc1f78d38a05715a45ac856902762a9a7d1cc67155604ec5af4fa19b2628ca7bac0f103164622779c1dd0a7e058a75bce131d17380430e8dcc9cfb03a49914e4b80a6054a710c0570d523882722c05b02a5388620c92a49bf31aa400e91aa9beb37d430c861b1c0537d66e786171b89369639693db0022112a539d0ad03f20eba4d5c9ab158e04dc539459583f616540e149d7a8b2275a6c9d02b261e29da6c6c6a10ca625425d2c3cb079e2e926adc5dd1ab603926c5c10729352e761e78b9c98df2f7461683c918d130ce6198be7079231ba2c9c46308ae3ada259c4b30b2638826c4c01d006210f26c2c21121dd360e28793529b0349940d44957812a02647d0485790ae15c44ab4d7b9c963c1a6adc0d701a6026c04b94649a5f1a743508630991f0c74a0247358c7a11a439a4b6b8132025c5b2c32721591d6e779875a95631a747454aaf8bbe16942d049bf8136026432f490f8dbe200247ec099012e0eec95947bf90321efc1eb485d805e147494094d10b3520161de82c505ee0ed40fc80e48fbf0aec1de88590fbb0b6407f80b08fa70f0c12d82d28fa30f2ca1294568f6f0f2c42e94568a0f35142838e0a8ec745944024737937e276c09d89988ba718ec327457d8d261a44935450788c6380225dc63f1725103e07980f11bc109ae11a826a869f1384272865885671ad489b92c4842b467c49e403f807e02d635486ab26c1028634886950baa05cc2a5407f8dc61b74a7180e4807f0e34a37803f014201fc05a86a9087a10640bf82a70542069c147819f1c0238246f28da31b9a35fc04984cf05c2)) (q (ReplayFast.packedGroup 6 0x537428f85e08e9b3b541738ed705de3ba432a8ee105da3b6c18a83ad1d9e0e5c06281110b0e0f5c3a687cf0932105476f43159daa0b8476c804f004e0b7488582ed1db6008407282e71dae00b485c8315252d442e76a82e11db20bb476d82dd009e442c1778ee909c63b8476f841509ca3b941738ed705da3b6c0628111072e0eb4767858707ae1d343e78498a32b0bbc774804f09be46529edc0c103da0dd49c8c3631db54706032806723823b329c2c4d71dbd4c8e0f4806501e61c5400487c905da0b8ca818ed4a4cb00ec834c2811da53bce3418ee69d03186c64bc2a71dcd2c2676a82351dbe0ab43bb91450f8e2c249c2817f050a4c8c7714b0989ae0bbc30e817f00ce114c228800d16123b94142845f1dc52c266058ed103c244bc07a8ed9054a11947734a1385f2452a40dc0ef032601da3eac663054618d23b8c777221a1f1c38a844d000e01ea3acc2a527210a1608384dd1dbe302c768806b009e0a9c773931d08ca03941508ed901ea0a14932830305fe3b6c76a8ed703be0fbc30d85f10ee61d7c10d85e30a090a167738edf1dd2185c0358107009e4c7407282dd0eb2251c142827905aa2c223accee71dbe3ba430b84d718163b4476c80f51daa18d4a048a1703ba067c76645e9a7b6112a2ddd0f71cad13b660581891da10c3633e8ee681e703cc07b85ba809f013c76f41f78caa3b82053c077000e1132027c1f7009e3b8c0538ecd03e23b440ff8ee50bd21804276845f0a72284c0b68c9683ef013c77184cb014e3b340fb8ecf011e07641868ed500ce07c476880f703fa3b6c176912f225a07fc77280e101be115429c84511e1a184c3378ee889db029c76681fd1db6013c77184cb2a19029e0278ee309960c3476a853f014e3b443b881ef03e638547678edb01e6206a053c04f1dc6117c26580f70bd6029c3a287d509d9029e0c4830d1daa3bcc05394fe809f013c76c875904db0a8470a404f9d023b9c3ac8e1518163b441868ed503b20b8407a804f08aa120476f8edd0c361044a04826d09aa1ddc77287c703fe113c08bc53f1d99013e3ac8e151d023b9c07080cd0a0a178c02786791dd2045c834510f869a389a834c30d1daa0b841868ed501c2037c14d8ed3046a5164134411782fe302c76880f5061a3b5417081d901c203343b9875f04360fbc76d819f04023b34772853d022d013e066830d1daa0b847408ee70eb23854044804f006a3b4c11a8f491dfa09a27a4c61b1dbd3a063ac82a71c291d6676f87591db607e4767808f03e63b4407782011dca07f476692df2a263a04773830d1daa076426a8541030620c48518ed90e364494a8b47599d023b9c834950b1e923b340f88ed101de07fc77281d907de1d642f3821a8eb33d2476681f11da203bc0fb8ecf011e07fc772830d1daa0bb403381d90eb2543c3e44f49aa160c3476a834d05da3a047739515221e3b44077889924763d22a8bc2991da554563a190f7061a3b541a68e811dce07649e98e2701e23d2676982991db13a061868ed51d0203bc76881f103de07cc7668ecf1db60d34a85910f1e92428c002871b2a293a06740830d1daa076476f861b08d250241768edb2a26029c880916eaa2707cc0fe8ed1030e3b32740c0bd1d023b94a87c4d51dbd3a061868ed503b207fc10081f51d9a3a0476d426d818a0c3476a861b09aa09b477281ff04023b34a7fc34d1db53a067408ed0a7f74bb470a430daa0e542c18651e7895a4fea186d503061a1d1e07a80f10b773b446058e14879b1e04768430d851e16ec76d82e31c2a479c38e87852a1e3b948a080632a261d1c39d94ff1da20f3418645bbaa261cec0538ede879b07640f881ef03e6443c7668ecf25be3b6c1e683c902c2023c0da85bb225d029e0ec81fd03f2080476692df014e3b92a89c7152a0e479ea898ee7051a0a1c76c91e71da5544ea8180f12a2645baa8ac07b2a2711a476f510f83e207bc766910f1d9d54461b08edaaa1f08040fa94ff1da15436a858e1503b2302c76881891d9a07dc14782a11d9e3b5476c808f00ce0bb41f780f521a91fb63f687c2aa174bb40c981f11da154262a08450aa0f0a3c70a55058cf23b9aa81c2891db154061488ee6a9ff0a2476c94fd9c2a3b6c1f782e301de53ee1418f3b1da504161758ee905be3b640088104a9ef11a406280bb05ba01bc98e841529ee184c837827f10ee3b5c0168ed305be00ec76c80790e2a1ef4225853729f23b342a08105213a3b92a7cc1fd02f953de05d927d00764042746c4690c363a32a2ac10923594bf61468ed8a4a30a2c33d8ed898170a3c3b8d4551daa0a9c773931d020601aca7b8edd08e24bf477184df1dbe10443b88ed726a20bfc76d9277235a3b9476684d5069a302a3b8ced5054e3b9c76f861b28aa4bf477194f71dba11c498e810300d6494406f83051db6069ca7c85f11d9a1ddc3e38e690a6e14e40bd945f1dca0d24767923107da1dc2a7cc34d232e1ddc3e3853f1cd1494615584df24a2524a97ec2a725fa3b9a928d1ad03e607bc92854f7834e0a9c773908725fa3b8aa2acee9054e3b9c33c92cca0d30a8c76c426f8cf63ba2007c1e900ca0d34834912f227e4514007826ea0d300240059068a6e70b7417a82f71daa3b6c11c834d04de1d049b950ffa9e6086a404cecd06da3b6a008c6291dce034406680cf0192) (q (ReplayFast.packedGroup 6 0x135c26a8ee91dca0c0c13f80e5065604ac28f835b8a36201a0b0c1ab014e058414886ea82c30d6c77181ab0e0e0c043bd80a71d9a078c76f81110042009c027862909be524c77380e51da24a5c08387151c2a1cec0c3816086b70a2476c81ab0e0e0c043bd80a71d9a078c0478edf05ba0d6c77486291de51dee05387470b8e3b6414686ea8e0f1c1ca8047599dbe029c766808f03c6044416e874b8a7e44fa383c1ab1dbe029c7668021004e013c31e86eb06061c1c26384cb01ca3b8c973810d020e3b4476c8e15030e53f2383c0a7035618f437583030b8e184c0538ecd03c6023c76f82dd051e45ec70a46eba8fe34bc318869f025517be17b82fd1db23b5c3a385ee8cd3029c7668021004e013c90d810d1db6464c1a68ed48b470eb476b454585ba41bc76b809112dd125624a8ecc89db13b403c44f38e1613b60028266892b13b49fd4371a39a031a1b1c7411cad0c561448ed4854b4bb48b742098e96451411c81db869a099a053cedf014e076c77483031daa082417f8ed704720b7417c8ed904d2186c77383051db6465c1a481211d9e0e643a38123076e0a7476982d513f61dea104c0a703b63ba41818ed502423b3c1828edb05fe3b5c1cc823905ba492a0edc2090ede029c0ed8ed905ea3b541798ed7047245da104c1211d9e029c0ed8ed905ee3b6c1798ed707320bd476a823905ba491a0edc1db1daa048476780a706023b6c17d8ed70732033c027820907da0fbc8cd8ed084131d1c3bd86792215079e3a3861d276e53420edd38504c61d1c00d81db1c2a19e433d8ee71dc60a7c242894f16123b4a0edc1db00ce0484767808f05ba44bc76f846724e1076e05380cf02423b3c16e8021004e02e40f381db03ca3b947688edb213a302c1808ee91c2a3b5476f812588ce3a82053cedf024a3ba40138021009e082407280e7014e3b6c18a8ed502423b3c16e861d09ae0d8c76881db05490d8e0738c0b25ce083e22f8ea11c290496104866f1a92013c0908123024a029c76d820f1dc2184c1b18ede841f194432a820f0d490d8e0138021009e082407280e7014e3b6c18a8ed502423b3c16e84cf054a076c7688c0b25ce117c37f8e14854b023c0639409069244e2107c37112a108261b180a71db60c5476a81211d9e049407985c71dc63ba426e84db1dbe3b942d18ee10c3a161c1048e1501e203bc76c8ed10a72119c3ea8cf3194605a42798f4284133b3c0798ee309b63b8426e8ee50b0e3ba46058ed101ea3b6410482a50c6908266058ed101ea3b6476a80f31dc63b7c30e8ad5041e082414b8d0b14863b4c2798b0886c7131c0538edb05ba12541b18374892b131c18a8ed500ce0484767808f05ba1cc4897873321ee44b43e784951dd2151426d8edf1dc6187493584c708be11322a2c1211d9e0c5476a8ee1098e023c16e80670e661f3c76f8415092d125626384e509c63b7c77284951dc1029e18a8ed500ce0484767808f05ba079405385c70a8a131c27284e30e663b7c7728ee10f9e12522a2c0a70b8e048476781e5062a3b54047812502460b740278d490cd2184c76f86eb1dae151432a8ee51dc213542c392b28dd70b7411c924c8a8b194c32a86a50d922abc2a285e08cd319bc05345c78042009c02780e701e6039426f8ee2814f048476783151daa0084013804f1dd2029c07380f301ca3b8c26e84db1dbe3b9477085870a724c2c3f685c6814f3ba40908ecf03ca0c5476a8067011e0b749c2912f225a029c29b8edf0c3a17f65528452814f0484767808f05ba079418a8ed500ce4e1439887ef014e3b942fe861d1dbd17f637582dd0cd1029e9c28edf062a3b5430e806702423b3c04782dd03ca44bc8a0912d0bfa533c0bf819f1b1a029c70a45fd862a3b5430e81211d9e023c16e81e50bf90c561b2831486b7135c9288e152356118c14687070c2e3b9a18acedf1a920494091802d04fe18b4774861302423b3c16e835b051e385488c831503ce3b9427084dd1dc23b8c3ac91aaa233135c07980f11dc63b6426d84dd051a3b847728ee7082a161c234911908990c566a4862d051e385477484d700d2184c047831526b50d6e6a48125024600b413f862d1dd20084013804f01ca0d6c70a9251020e3b8a1adc0270042013c07280e71a920494091802d04fe18b477484d700d2184c0908ecf011e0b7418a835b26b71c1c86584690076442e773874d850e3b4a1adc0270042013c07281e703b63b9476892e725ee46aa18acd490c5a3ba426b8613011e013c0bf817b0d921a943128ee708d20dd438342dd805a352416e83150e9a3ba4885827f06b63b3409181250c590d6e01382dd0042013c3a68ee9005a0c54885827f0cd603943148ee70c263b7c06280c102224d6ca2c835b1c2a11a40b0815b030e114476887c705061c7c9d48ed282c314fc0b0435b8516041c1ad54598a7e05929adc02705ba0084027874d1dd200b418a910b04fe19ac07286291dce184c76f80c501761d1485187c70e364a5c230853f08a14a5e77192e7020e3b4470a818708d245ba885c31505123b6417195108eb33b7c13f82810c261d641468ed31c2a4d6c773474d862a0b94a8143d787ae3b82316c62d28f10c5676a82e71dae0bb476d8315075a00bc013802100364ee488582ef1dd200b40278d490ca61d3477290b90a3640942a2812aa173) (ReplayFast.packedGroup 6 0x3b3c1048ee50b323b842c18117024e3b5476f861d26190896071811704123b940538ecd022202e407987471dc63b6433481650e7a1f2c11241e7853e3852093c2091dca049c17d8ed701220b7417a8ed90e8e029c766806506023b6c0f487330f9e0894897873f01c6044402781e71da2445c4069506844b05847678edf0b0616647858ee083cf029c7668edf0a7e302c70a812705ea3b643a380a71d9a0c0476d81e905f63b5c04882dd03cd049e1048ee502c23b3c0948127014e3b3416e81110042009c016804f1a9209b408b82f11dd218b41ad84e504fe03941a4913f03ba07a47688edb28a6201c2ef81bd044a0f9a178c2f124a2385476f82892355045e76f80a7022d0bc61048ee504da3b7c0538ecd0042009c0278ee324ee137476880e503ba041c70a81870a7e082477281611d9e3b7c0538ecd05ba04443968729012611747708edd0b32176a136c021004e013c07380f301ca1374771420985e23b7c08880a71d9a241c3a287c704123b540f5854105ba0a241368ed908961d1c006913e85e3082476a80a71d9a07ac76f854105ba0d241448ed90e8e0a3c141826d1c2a3b4c01d80790e3e15144b787c70c264f0a136c291051e3b9c2348e1484130bc476882091db23b7c1d58ee90c3a029c76682dd065603bc136432b83d615040da42f184123b6476f83ab1dd218741b180a71d9a013c17883d706560d241a692251db50d8e76f80a71d9a044417982f71dae3b6c1a68363120d0bc61d58ee904123b6476f80a71d9a04441cb83f905ee3b6c1a682f10f4a241a1fcc2091db2042476f83ab1dd218740538ecd03d615040b08ecf05ba008402783d701e60cac771834d16223b6c77083fb1032089c0bf946e87af3b7c1d58ee90c3a029c76681eb0a820b740da43ab84123b640538ecd03d63b7c2a082dd0222013c17c85c706b61cb489f83ab02fe0d347688edb07fe494a1d5c2091db20be42e380a71d9a07ac76f854105ba0444396818704d908260538ecd03d63b7c2a082091c2a302c7688e33192d0e6630e81b484131d1c0538ecd03d63b7c2a082dd036a1874774820906b7024404981f71dad08260538ecd05ba07ac76f854103cf0444976872c836b4a0c9f1845282c33b7c0538ecd00ca0b7404781e302c23b541fc8ed907561d1c30981b51dca150426a87330f8e17f20dac3991db6009c1fc8ed904120084027874707ae03940f38ee902c23b5405381ab1dbe3b34017801b036a133c26589491dc24b9c70a8ed110160d2438341b587323b6c01383f91db20824010804f0e8e0f5c07280a71d9a078c04781ab00ca0b74088802f00361cac3a4862906920fac1cb93b9036a04ac2c1835a8c53023c0b08ed5014e3b340f183f91db21d1c1d5861305ba031a1ccc3f91db2058476a80a71d9a0d341cc43f983ce3ba40b08ed5014e3b340f1808f1dbe0b740888021004e013c17c85c707ae0394a028109021a38547688ee3030e132c9d9872f1dca0d241a694f51db50f5e0f38ee9014e3b340f1808f1dbe019416e84c709c6139426f87331dc23b9477187c707ad0eae0f38ee9014e3b340f1808f1dbe019416e8ed90e8e1d2c39987c70756138c27284df1dc23b9477183d7882a150422f844a87573b640538ecd02c23b54314834d1db60d2410481ab005e006c0108027009e1bac0538ecd1a92013c0d5947f03ce3ba476c82090c520d240b08ed5069a3b6c1d58ee50e8e078c16e808f00ca1d2c39587490222013c1f58655072e0f5a1d5c027004200bc00d802d23da0eac1f583f92772409485c83b48e97029c76681611daa18a41a68edb06923b6410481e71dd206ac76f802f00360084013804f099e3b84383c6550dd70fac9dc89508c533b6410481611daa3b7c0538ecd0042009c02783991db618a426384cb129203949738e1510163b42314ced907323b6c3a381e71dd2029c76681e3011e3b7c16e8111227e15042f7d20f1dc90e66104874702c23b543ac8edf014e3b340108027009e131c26580e51dc6041c9738e1511323b42104c74703ce3ba40b08ed5014e06aca3f8ecd03c63b7c16e8111009e038c18282ff1db63b5c1a6839904121d640da84d50b063b947c685e083cf058476a80a71d9a078c76f82dd0c3a135c0f386291db21d1c375834d0bde3b6a314c1e71dbe058476a861d014e3b341798ed70a7e4dca0f3cedf02c23b5430e80a71d9a04440108027009e18a40f380e701e61d1c19580e51dc63b641a684dd09b63b6c7728ee107f647a43df41e79dbe135c0b08ed50c3a029c76681e3011e019416e87310e6643dc3e386eb0e0e3b640f382ad1c2a004c002845302b6432a383c0a71d9a058476a8edf09ae078c16e808f00ca1cc487b861d052a4e0c76946eb9dbe135c0538ecd03c60b7404781611daa187406346299dbe135c0b08ed50c3a029c76681e3011e0b741a480c706573b7c0538ecd02220084013804f01ce03cc0728ee309ba136c7728f571dc1058676f80a71d9a04440108027005a013c0b0832b01ce03cc3a38ee31db20bd48c98a13234e09fc26d8ee91dca0d241468ee11dce185c7ab432b8356058419580a71d9a078c0478edf05ba18a47748291051e3b9c70a861722f518a604780a71d9a078c16e81ab02c20cac76f8111005a0c0c13f83490e950cae76f80a70042009c016804f098e)))) (q (q (ReplayFast.packedGroup 6 0x3b8c07280f308f6131c27184e51dbe3b84772918101261f1489687c721ee1c7c93e803b1da60a0476a81e71c2a003c0278f5d1d1a45bc76d834929e60fa41ff8ed083cf079c966416582ca06fa0f3c1e71dc6041c98e8c0b1da201ac0278edf03ee08cc77484df01ca0c0c17f83051daa3b5c76d877f0be108ce153950483ef041c1538ee7263a01ac027861b0c2e3b5477483032295079e1538ef2801b132c0ee818908be14fc0f3800d1b49079e0c4845f03ba14fc2f440f99dbe3b540f38ed301f209ba0f3c2e100d203cc263800f009e491477484e309ca3b847728093082a117c0fb94090e621f24897861b21ee1c548968ee7089643e41a484ed03cd07de007804f03c207ac7688ecd181614e470a893d0f8a1f1c87b871f22de13b40bf81f681f30c1c07c93e682d707ac0f6880882cb0e5c1e941638e3a1e1438a8779001e08cc76d81631d9a0d943ff816503be3b420b1c7150ef208cc76d871d0f0a1cec0f481650692058c29f8ede82cb039c067816502d64b9c1e64233819e0a0c76980e7009e0d8413f906f0466475c76b426d8076039c03c422f801e013c29b853f1d9a0db40be422585c21d1c007804f228245148b784f302fe4bb40fbc34902e9060e76681e9231d049e32a80931dc102f677391a91dce02ec76c80bd1da21d1c027806705c20a9c14e8e151da608d40c9923b224a0d2438a871d0ef244343c2826903061e043098edb241e475c7728ed7024e07da0c1c3050f023b6a05ec10b0e8e137c0c1822f1dae1c543bc8225017a3b52117cc0b1c2a042c26f800f009e3524117916f00f205fc9768035007a472c0bb8edd06d20d7c23f834b242108be2338ede844b003c027910d232e0d248e58ecd069a3b6c18283fd23d5060e6058e150216137c027809905fe33b48d680611d9a3b7c976853f22de467c49e81f6817b013c0378947050e3b5c9698ed281770a8c773407181de3b440ce931d0e8e3b640798ee3009e01c41078edf08d2039c0368a131dd2185c8d380ef1da2515431e800f02ee05d4112822f0d9a151c83e869f0c62285a05ccedf1d9a14fc9768ecd263a1d1c76c80f31dc6013c038820f1dbe11a405e80b90176060c77291a700de3b5430d948128de11320c1d2ed1d9a01c41078edf08d202f40c181592a1201bc30d8ed4830711a43e187c721461c7c0c1800300f508963a38ed901de101c768420f9c2a1d1c76c80bd001e013c17c82f505e63ba476a8ed70c3217c43bb87c71dbe11a478687710a6e05fc0bb92ec82b3013c07380f31dc64c743a38ed914263ba40728edf09b6056420a8ee082cb018c83788771dae3b4c04882e90076432a0b0c77902ca058476b416589a64bf404c8093001e1d1c0b2906f06da470476687c903c6082697d8ece82cb0c0403787bd0126013c6a486130c4a18ac76f8069082a114c3e4844d0a6e4fcc766881903ba3b94768845f24ee3b8a0b0d2fd25a61d320acc46925a1049e0f09304814f043450940659da238540c380bd01860314053806f00ca3b5476c81271db653d41a48774824f02f4061806f022f4f4c76a40a7814e013c08b82f9234d029e04d80a680cb01940c380bd0186003c027806f1daa3b7c4058899099e01841a48edb1dc245bc8f6871b07da1c041f5875f25be3b3c1cb90ff0bc6049a08bced11c2a3b6408b8ed502b23b6c1f78e15030e02f406294fa82b33b4470a81171daa01940ac816111ce029a0b0c04f00ca4b7c7678127072e44420acced11c2a061c0ab84c7009e507c83e81a9241e18bc76f8467099e14fc5078ee11f52153208bc065030e02f406180c5001e013c405889906923b6c8f683eb07da0e5c08b92df1d9e049c2f190ff241e1d7c30992ee824f030c26385df1cca14dc2c188411019045e0078701014f3b842678ede80cb0c0c1828ed511323b6a007c04f004e008401780a71d9a3b7c0b08ecf001e131c26b84d5099e132c7748ee51dc23b8c2cc84ab2112239c768941f09ea0c0c17c830503123b5476c8edb050a226470a400f82c23b3c0538ecd05ba04440108027009e08247728117001e0594774835b09ca03940328ee325ce46d40838ed11db238540c385f680cb003c1048ee504da045c0938ed51dbe029c76682dd00ca3b440ee8f67036a3a0470a4065801e0594774835b04123b941368117024e3b5476f80a71d9a019416e8021004e302c88a845f1c2a3b648c8820f0f8a1f1c87b871f09e605648b7420f9dbe049c76a845f004e00840b28ee904123b9488a8ed91816385473f8613014e3b3416e8065022e003c136835b232224f448b8ee082cb003c1048ee50042058476781651db246d47718edf024e3b5430e826d022e029c76682dd036a07747688c0b041d059676f81271daa18741048ee5001e09b408b80a71d9a0b740108027036a07747688c0b24ee38549348ee2801f045c0938ed51dbe029c76682dd044a059414f8ee90c3a003c76d82f705fa3b6476b867b0be23b8c3bb87c7261644dc77085db1db905960718117024e3b541048ee51dbe029c7668111017203cc3a38ee31db219a417c82f302ca3ba476b87430c3a16ea14fc117024e3b540538ecd05ba044418282ff1db63b5c0f4834d2341089608b81271daa082477281611d9e029c76682dd022216647708093044a0a7c77483051db607a48c5429f82c2) (ReplayFast.packedGroup 6 0x57a092c12500e1057e0af910122490586093800900020d240038ecd03d201c407381e71c2a058476c810d02123b8c768846f030e4c5403b4161824e023c76780090692001c76681e900e2079c70a800f009e08cc9738ed1030e057c3a187a702c9049e1a480071d9a07a403880e703ce385403187c9225e1c5439f8159024e03e476e4159800e3b3403880e703ce3854031800f009e3b8c973810d1da23b64895927308863b3a093c0071d9a07a40f38e1500c601c407387c90e2a032c064800f1a92139c144810f06ba0d9c0618ed3024b4ea476f40c384764b5a05cc0071d9a3b6c0f4807101ce079c70a93d300271254003c07103ce385400381091da2064c0938013221a01c4003810d1dc6039c06880cf03ce38540618349024a3b5405c82ef1dd2519476f40b9824a3b54061834900e2001c07381e71c2a48ec05c412780e2001c0868d80824b0d94061c007062a3b7c00987bd00e2001c0868ee3024a14dc07381e71c2a118c2658f0d127a3ba477086551dae0b9c1ba872880271c54038800702123b440868ee301ce079c70a801188f2538a003cedf1db2004476a82e1024a14dc00387150f7a44340618159024e09a4009844e82b3049429b80070e2a1ef40618ed900223b5417081e700e244340078ee3021e132c225801304ce0d248e540c383ce23e2003c1e71c2a01c4073800f009e001c0ba817f1b1a45ba003c1e71c2a3b640088ed5024a14dc03880e7019603240078d4906921b340038ee50a86119c136807922de3b4c01e80c304824b5c76e400785c2079c70a807109aa05640f08ed125ce117c05d84f3000e49243bb415980e2039c0f38e1500c606d40938ee308c60562008c00f009e00441b2817482b3464400080ba80233b7c0bf807101ce079c70a80110e2a4494769828729de45ba008c12502fe3b6429b807101ce079c70a87bd1b1a0a0c49e8ed31dc244940b1861308a2135c77480110caa3b5a092c00f009e05f49ec81251dbe003c027817d02ee05fc03880e701a2079c70a8159024e3b8c0878463044245bc38a85df27f905660928ed905c2079c70a8edf001e013c0be817702ce01c40738d8d0dfd0496007804f02fa4e440388edf001e013c0be817702ce05fc1a480e703ce38540928ed505da48ec76981610c3605620b0c07101ce079c70a82ed02123b440ef810d1dc6118c1b8415985323b9a092c00f009e0d940be407180e23b7a07cc03d08de4d4a063c1dd1da1030e007804f02fe0d7c0ba4071801e013c03880c3018e049429b817702ce05f2038c1611daa03e4771812700e20b840f38e150e8e119c37f41278c3a049a092c0c700da056426781251dc1056607c8ee300e2058476a82e10e8e06d41cc81278c3602f4774412581f23b8c0f38e15009e447c23380f91dc601c40b08ed505c2079c70a87471d423ba405e82ff0c363b5c2f88777221a1f1c38a844f000e1c2a063c0f91dc601c40b08ed505c2079c70a8747009e3b340638613024a3ba405e84df0c7a4c74234815909aa3b9403285f30a7e049c76d909d0bbe4f5c7184127869a32143b9910d21461c549b480030e1504960f38e1500e2058476a82e10e8e0492063cecd00e2058476a82e103ce38543a38063024e3ba430e84d70732260c85780c70f9200140ad87a8824f03e4771807102c23b5417081e71c2a1d1c05e861b08d2208477086551dae17c48868715054903e603881611daa0b840f38e150e8e013c93480f908c6132c77486ff0c26083c76b809905fe03940368ecd044a049c03187c9225e25bc8c88715228a00148b7815b04cd08960f4826f1db5083e0b08ed503ce385403882e109961d1c23186ff0c2649a477480f90472083c76d830504d609bc7669233012e026c7678ee1082a08943be87cd22be06bc24c426f83d617ba135c1611daa08e404884cb03ce3854231807105c21d1c031800f009e1f2489791910e2a451429b916f04ce05fc0ad826a841f058476a82390122132c0f38e1508c601c4170874700c6003c027820f0f9244bc8c88715228a14dc8b7826702fe0d34135c1771d99083e26581e71c2a118c03881611daa0b843a3800f009e07a4766820f04ce1ddc88687150e1645bc003817f02ee14dc924420f83d23b3403881611daa0b843a3834906e905ae01d80790e2a1de4969416182c20c0c7748071052254120b0c06f009e09ac771911f1dc23b7c1358ee300de013c0b08ee509ba4c74072416183ce385423384cf012609ac771806f00e21d1c0f38e15041e3b9c05e8ee905ca05844b7803b0e9905860f38e15001e013c0b581ed03d63b6c766816102ea1c540bf916e841f133c038874703ce3854027931d01ca137c774861705ca083c410426b80e208ce1838291261e3b9a107d3db03d63b32038c0711db102ee231935280e301c405d41f78f6a125a0c6d4f31da103ce11a803b24724d4a038c3151e9201c205cc2951da501c60f38e1500e23b7c234806f1daa01b405c80f306920a54769826b00760632079c07101e6036c02783fb07d103ce0f38e1500de3b5403680b91db60bb40c14071862a03cc774931d03ce385402782ef00e203941078edf09ae0562038c2ef03ce385407184c700e23b7c0acc4690dfd01c60f38e15001e013c05c815900e21f140bf90f7241a05d2079d31d03ce385402780a705f2)) (q (ReplayFast.packedGroup 6 0x424426e80cd0bbd133633183da899708446bd44c7828a10cc29844998d720f2c8ae93950de1125ea6a92130a5d1256215852c88df19941f244538416515a228c5ad2529113e3248800889716ac2fd44458b564b62221ce490a0217ea1ffc34b20de0eba1fec13b03a50fee68a81ad15cd0fe63b783eb8e463c821ebcc6902762ab21eaccd70ae228f21e9c65f0cb20f3617f866e87570eac2b08a2687570eac2b2857119190eae5068557141d0e661bf8377029d0dd674a860086e344142ff436f8a9a0464a18436b82b60d621b1c2bf04990d6e18e833886970c0413f432b835a082c1e490ef251e534a18ac50f254e14b402d843b005e10742a3854d03fe06640ba88ab1e290c3630286852682196a17ec04f0d3e4f5217cc3cb22a9091613d862f0c5a091419842f7a9b2324217ac18f23f50bce098813715450bc687682df90461e6c3f190f085bb06fc0e281fb0b350a9602d916708790a7e067924e850f016c908428593560a14099813b139d0a16517813116f109be37c935684db0f241e88c5084d7117413440bb8176132c7be4269a4f224f2133c06305c2432a11dd22122e108ce0298eec845f03f4112c0530161083e35594510d490826a258bb483d7197c16c84e326ed079e9c78d1e836b394c71c418d80620b0417f88c283070aec1de82d882cf0f2410594b082cb4b14866913482c710d441641618dbe13120afc6e10dce324a0acc6af1a25049e16a82db0dce19542604125805e007c0a54117826604dc5374105820a2b040988b72820b04cc09b8a6c818f20bc06385710aee333a07cc09b09c24bd2063c82f018e33e2073c4f52129031e417856b19a903160628a4b1462154c51d40c5818a503c51540c58ad23e5a061ca1d144215a451240c18c12193a05fc6ab292902f62178e8481730d5c29e90da80eb08042ef40738576197a038cf19085a00cc30882bf009d01960a4934d0005013e251865e80271b7c25f91310985004608d81c0801f275c4f483cf07a227aa005c1cf1ec5002607b84cc800f19bc271865e800b127493a40018002002476a80051db60b8ca81400580123b5414480070692002476a81e71c2a001400080711db2043c17282df1dd23b5c76f80bd20de53dc31e862f27163b82003c0071d9a079c70a80051da2061c000807101ce003c0058ed9021e0b9416f82e31dd23b5c76d8edf017a11a48b792fb0e2a4764767400b80123b5400080071d9a01c40058ed7020a41a2005c00b1db6002476a80071d9a079c70a80051da2061c03880e7001e4bec76792652311002e038810d1dc6002476a80071d9a079c70a80051da2061c00080c50182039c93280750e2a4c8c9e04009800201c406591951dc60b8476c82a306190016000807102123b641718edb05be3b5c1728ee905c23b5406281e71c2a3b7c0028715045e53c2002c07102123b6476f800105c23b549d490108003000476f80071d9a01c40f384cb09ae135477192e71dd20194772400386424582000c013000e3b3400180c7000602e438a87bd0ef2001c76681e31d9e00240008ed5000a002c76c800f00220dac1b78edf009e3b4c96992fb1dad013e03892e7000e3b3406580c9001e352406189591db90046038800301721c543bc80071d9a078c767800900023b54002800b1db2039c06781e71c2a003c02792fb1dae404411b91d6800700240008ed5000a002c76c80071d9a01c407381e71c2a018c8658035000600f401d872f1dba3b4c1a48124800b003c048808f04123b5a000c00703ce3854976807101ce004476c807307da1c6403880e703ce385403a80b900020012039c0111db200240038ecd00e2033c0f38e15009e01cc00281e303d607747678ee51da24b9c05c8715221a3b7c9348ee923da0d241f391970b4502e603880071d9a077476892e701ce079c70a847922dd00160088ed9000e3b3403880e703ce385403187c9225e432c4188715228a00148b78269088a3b7a039c0071d9a01c407381e71c2a024404780bf1dae3b3c2fa8774802300240038ecd00e2039c0f38e1502123b440ee877506920fec0058091011e4a92005c0071d9a01c40848ed103ba043477180e703ce385403187c90e2a0042004c0071d9a01c407381e71c2a3b6c0f480091db204247688187022e540c004c07101ce079c70a8063000e3b3476d81e9001244bc8a2873f0f921c540058ed5069a4f4c279815900e602ec76f400b8172001c7668edb03d2079c70a806300e2039c00487c90e2a002c76e80f9006a00ec7698125847601c406780cb03ce3854007827f0c26516c77082871dbe208477340f98172001c7668edb03d2079c70a806300e2039c00487c90e2a003c02790cb29e63b4414181251da5002e0f38e15007a03e2004c0b91db6001c76680710196003c04880930002002c76b8ee100123b4c11e8f711dba03e438a910d03b60a0c76a40f980e2039c0f38e15001e013c07c807525ce0632004c0071db601c407381e71c2a00240c18ed4801301c476d80b900123b4411992e68013079c70a808f1d9e024c7708009000e3b340f4807101ce003c027818707de449438a871b037e1c043d1873b0ebe0e5c772880d21fe16e41ea40b99db602e476a812702c23b7400780911dae090c0498ee100e2032c7b88ed300120d240038ecd03d2039c0f38e1525da) (q (ReplayFast.packedGroup 6 0x22aa075c0c307860ef41e086e10b6217440e182e901d6280463085710ade31d4a018c4a81d7053c37080eb18062d5455189fd035a04c41f38c670af2241c62482050bee314a1f3c131234a241c0c982a71c5903ae37080eb133a15bc4339403154103ae37083e701d627ac2b8856f16022066a018bfe81d7142c0d6858b0fca1f9c85d8827103203ac2b8949713852066a4b89c30ade2d44a05905516b90f9e2858d93181e2d841ebc1ad10310ba61e083e705d20e0c1eb8c69190e15b462884f518b90f5e1e082e907060f9c06183d718ea31842b68c4b09ea31521ebc2e902de1b341eb85090a990f5e1eb83c305d20e0c2d883c1141a319c5aa8aa30d5e0c740d6858b0fca1fa43f387fd0f42209c30283a1277a0aac331865a941b0ba41c183e707822834507856d1901283e1e08c4c941b0f0427a8c5887af0ba41c183c1077a0f9c5808c030ada2ffc27a8c0085d3030c1de85b107860f041eb839305d127a60d6850b10334fc48ab4339835a142c50942e9877a0f0c1e08339155220645db82e9176520661e8881918ce0bc463048198d760f441748b570de204ec486433987860ef41e08a8f1736300c506878720f2253c86d42e98a1606b42c587e50fd242ec3ab87a110320e84a5b831d02764a4417491d106710f5e5e08aad181e2d8463b8c6907ae142c0d6858b1f721f921f3c5b101860f0c1de83c10dce1b84301820513d21b841e0837f0dce180c10280c307860f9c1c98a0e94274d64a694a0f96022aac5af8c7518ce2efc0d683fd251e453a506cb9b297a2d021f3c3c10d5e030c0d38a0d15520f041e185b1129e0f9a506c3c3077a0f045478b9b1682300c18d856d027643ac5ff89fb8c7a123a1f3c3e716ae0bc60d682f087cf43b4411879b296e0f9c0d68c6093d32ab46078b6118ee0f5c4ebc1ad120d273e056843101cd0f9e09d915721d21e1c83c867127790b3e0b786cd00de036c2a683e70d460b3a4d5c13b185525a65958a7902762e824afcb4f153e04ec6164959967e2a3409d8bdc92a31f2c8d1494f877a0f043bb494984aa09740194947833a153a3e5c7cb155a0f4453d493d820a28a409d89c8924b24943d3c7a7138124960988133168d22ae2ff88ab11cd245e28792c2920f074c3a9874f2176430c87048f98d9a4c42473ce49233122ae0f8854e8a93143c2a448998a1e1f1243bc38113311c261029476873703d41ce839b035e08dc384486795462aac2b8899c90bb1b9c37286e11c9217fc0f784e89083455c1058866906320c4a6f813302622dea418ca31135a04ec4e847738ee64cd2417c3cf07962caa410d469169d20665a0914f165920360988fa0901704c40874809a17603aa3ffd3b5220e1dc23f7c0eb07961fb6a39946c81d73e8c8ab8b5e814703ac05147d5a02e1c0c81447cf8792534a3e5c3cb07922a323e3caa10ace2a9a3bdd45718de0fca33bc21128ad0ac61588fdb0cf2400a158c6830cee3f82087c20b191d030e15883810f961f1c2e483bd05621b34087851707860f0479b80c30ef615c465947cd86be15323e5c3bd05621b3428b854d24da4f523bdcabf196e2dc409d877a8f8f0ac428b83bd0dce4b0493692ac8b8713642e147bfa91e0ff23d4cc2d0ad2311a3d3c7a7152a04dc4cd47a7827604c44f8449b8b62055c70c440383564f52158c10f07860ef41e086e70dc20ac42018bcd157a31645b78cb502764cec8418cc1040a51d2201c49b0946145c2cd85a124c216c40d587a716722f5c5448ba708062fba3d3cf0710461e243cd914f169630a4a5e8a9a8937145c6328aa918122eec5ad813b27aa06ac950914e8563332c641851719d62b8c6218b9717f204ec9ea920b03561e1c89d94ca821f145c37383c30f8a1efc3e3849b0dce0ef424f8517290e0f0c1e086e1072a4a9c3d3852d0ee63cbc11d81a50346008c12a84b5095a15242ea87a9021e0b5415880e48f9302b40a547bf87861efa3e3c3bd0dce4adc09686e10ee60ef460f87c70782316455e8ccb191e084466047c787862dba3e2c6c50f873cbc2a647bfa56e145c3668e930a9a04642fa477b96e22afc6108c5b19861dec66647a9861e0c4c6ad47a78a2e521c953877303b61e961188f9a8f471a742a6477f924a4ed23bec1c928ad1dee1088c8e8eef2bd457b47759f5e4a3c3b844038ee204ec201879e8ee743f42e4916c8ee30f2ca5b476f985230e42b48c408e83534c1cd81e30e8217c23acc3d122111d3616e85a08e970f448aa474987a2436a3a3c6b50d5e2f9a3a2d4270d822ff2176d38f1a29076e0a08145006503de17681da801b03dc00647438d724c1a2c9c4610b251cce3548d828afb192c2be449f893e2172398c1f524611cbe11194d68e5b1a7ca33472b88f64e32222c6f908891ca608692268e3f16bca0b4719a98a5392383c0e929b51c0601b8ef08883136c22046ff830a25a2375c53912bd17f636885fc8d0b143c79446698202352a315c5ab0a6918a627094708c4b03c493e407d832601f22fec6af1a090eae1d58b048bef16b49a145c38b8650822fac14b029e016c95d41e383c638ea2f7c1a51b1517a602b8419096a10ea2e3c4db297116ee0fc92e08b47168c233845f08b23aca2d1c5a308e611ac75e45a3a0a611e475745458b561bd42fd45438c96431a279c79506a913b62dc84ca89cf) (ReplayFast.packedGroup 6 0x3ac1e18127077a0f0406186b7059e04bc5d586e10dce2eb435782e90bfe08141cd839d1fa6275a1cec0c3077a049c1e083c301d61adc167812f15de2eb21cdc82915de46ba174c0eb0786049c1de83c101861adc167812f17562eb42d8894f103e43b409ec8290f664262097c6e10dce0ba41e5839d0b6204f4097877f15162fac0d688d30ee104be1e5813d0bc604b499a812e827b2cd453182f1167904be097813b0fda2f6c0e487fe825f0c741e58a8510de21ac5458a810d5e4ed42b8850b025e04f4411882510521ff43c4879b0fc61ecc19a858928ae457420b839a873b0f2c37086e70bfe08141ce812d266a1e9c3f68a8b13ae1abc33887d08fdb04ec5e987c5835a1eda3d3c12d266a1b8459e8b330ada2cbc8048b30873b0f2c6478b3514c62cf40d690ef0d5e1d3c83c90c322761bbc1ce92af0cc61a34155858f09261972174cbed151a2cfc47a87c5035a0c748ab87870f1a430c89d8755073a0e840e982ab040a082c2ff800f0b62162c2c6850b092631bc5e78685266a245c0a0865f085a4a8a167c12701860f0c1de83c10dce1b843d382cf175a2fb45468b3f035a1f148ab82e90f1a4b8c2ff47c5825a4cd44ac42e98b622cfc18e8a8d17da06b48ab8787218644ec2c5839d0a12142c3e28c6e859f1e9c07580c307860ef41e086e70dc21fb41c982e90b6217440e182cf15c60f2443687ad101a455c3c3913b29a6280410583f2901b04b499a880c859f274c53b8b8b065604cc09682ce90db0c7c3c4879b066e534c09681ad266a27423f6c7a7077a310a3d3c3c10dce1b843d387c38b620ba23d3c6c507861b9c3e183bd024e0f041f180eb0a6e0f0c3f683cf1e0e1aec6bd9399104620943cd87950f4e0c7ca519071229e386417082390312078c889873c8f4f3c1c41187891af60f3c8d28393054e053c436818f0f4d21b671b8193219227023f6d1a5024e03ac1de87ed07962e841c9864d13aa15bc5ce47ed877a049c07580c307861fb44368393029d1fb64b488af166a298c59981ad0a16162c3f487e70f42209c3f648af863a22bc5408bd3035a51b4469c79f0f421f9c41491b30b1522be09d813707262662436c3bd024e2e9c0758127078621b450b8a6290db0ef409383c107c6030c7a885d103863c9c07583c3035a2cd4647820b0726277a35bc12701d6030c1e183bd07821b8400b802127624bcc1f185b10d6e4e940a988d9121221b446988af11ca237c1e589469213008400b93a502a64bcc2d8806d00d60f3c6bd8205035220eca018a0d204d236648488f112b622344b883c906711ade49b86e10782049c03693d7018601ac010801707861b9c1ca86b70c0606a40a989170bb603741e946b7824e0f041e1839525e616c403580eb01860ef41028ec30346236499a848f0c7a1adc48488f113260f24a5846b79af6234ca2b86b7133524de97985b100da4f5c037806b0042005c09380eb07861b249e6863702a628840d482050c96236603088d91af624da510c3c30d9201b49eb806f0c6e0f040938649072928762e8943e859f4cd41674a0d9c6e062c78f4a01935e06b452347ef831238aa167c2cf16f91ade1e587ad0f561e243cd90790de64ed437887ef0cc61adc4f48ad723f22b924f4c1ad19ba04ec5c449d787e6456c8ac49d199be04ec5c5412786fe049a4cdc3cb191e0fcc3d687ab0ea241e4876885d971243bc53a4127824e03ac06183c307821b9c3708381142621744cd89d11402239a4e8c5b113a226bc565857115cd27464e88a47146627a44e949d1841627442b88d150f7e2e624e8cb7d13ae337a4cdc3c3124b364c7d08acb02622df242ec3c3142621741e1936090bb049c07583cb07860f0406183811426053c36683490dce1b8449285b10bfe4bcc42e88e701a605cc0f9943f212e3c9c78f83730a361464147828904e600cc71b8f47006a3dd2492c3cb143a24945068571133629a2492cb8914ea27441058924943b0f2c50bd1570f0e1e2483c87ad0de619d48ae4a138d9a1a1499a814b02324c42506c99705e227224cdc3cb041624945c4892721d924961e581ad21de1d3c83c913b0fd91946013814a859f337c1678aca87cf0aac91b42cf835a0f9a093c381263a0dfc37386cd07861f0c1de86e70dc2049c3018651185627e42b782cf183119461de86e70dc2180c32889f10af20b3c6084651877a1b9c37086030ada15c44f682cf89ea2882093ca0d077a0f0409380cb059e089a093c3c114263b0c1e183bd0dce1b9450b822101fa042450e8399133624945108a25098212840938651289a2522512cf611e9619cc7a64a21983a30842b889ee943b1b3437387c38a1e1f0a50bca0d07820dfc1134a13941a0f0437386e106fe239a506c5d1140305cc2a7499b93362a542b88a9c81d70f041de8c0907820ef406180eb266a04b437286e7078622645008a0d0d0a455c3c3913b1426285c63a8c87035a52dc606944d1d26052a50bc0eb266a04b41e083bd0186280450991570f0e44ec50b921518b1285e6268579140a31cc1bf81ad0eee52da509c3c11551283698e861101d61a647cd8917083a4cd43428a0d0065283e0ac90ea941b04649eb4a0187860f045ad49eb8bfe06740f888e681d70f0407588668f7f06b409d87be928f06b409d8f26915719b493a48678dce1b84174c5ff128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7408b80eb0186455c3c390c3227608e42b982af21d243ac34386b102b206b41d0858f0556124c90b8d1c855f191411b423981d62b642b98237820a055c08b80eb018614dc1e186e704720abc35b82cf05ce0bac92092a7242a29fc44382370aee26a211bc7a5085610cc0a0823685d7455c3c487ad14fa0bac86c8e93133d0bae1e58ab885cf455c3c487ad0f1a1d5433b8d851a250b3e082811702ae0abc8ab878d0eaa08e406182e71b0a0b3a173c2390ad22b12167c56922ae1e243d68ac10cee337a157c239078215a46268c65242a0f0462c4239820a055c08b80eb01860f0463c8ad91a1206b48ab878722761dc468d4157877a03ac61c83bd02ae03ac368876e82af0ef41e081570ae62ffc90a8c0082af0ef40ab8573152248545494157877a15dc2b98239020a045c0ab90d10f5a1e24749920a847327b490a89ee82af0ef4749815703872e7460d4157877a485460f410581d60f0c1de8105169215a45a38573168648545a2410581d60f0c5c680c307862e140e1815701d6030c1e183c1022e041410882390ad22d5211cc3c10786045c07581570386030c082823904220abc7498b2d07a22d82157c3c10786055c1788b60847308441574105a1de1d5c3aa87fb0f6215a4082823916a90abe2db8b60847315cc5a941058cee0fcc1fb83c9020a16c411c4105820a3cac59f42398d0217b20e1c15701d6030c1e183c1022e0ef40e189c11392272c4e181ad1f5e1d543d8867713a5070e1e180eb077a070c2bb8b488387055c07580c307860f0408b857716b22e0c10590ef0eaa1ec4a2b8b90824f049c7924157878629c2093c1c50252070a08bc239078603ac0ab812f024e045c2bb89c684730f0c0758157025e049c08b86d11ef5045e5ba81171395049e1bf8126820b2df41e5810505e1049e0ab8127078604bc59980eb0ad22cda0e1c1c303f650fa11bd1d30066184478a421984323c140e48ef882af055c09681270dce4a9c09d8bd702ae04b437392a706fe4d8a0afc3cb13ad055e09686e7254e049c0ab85690aee2a041bf89a082af03ac09686e7254e049c5438ac306fe3eda093c0eb07860ef409381570ad22a6409d8b4882af1b9c1de8127025a055c9538a9482af1b9c1e083bd0786049c0ab86b5025a03ac06192a7184e3094108815f0da6049c1e183bd046e16dc4af42378dce0f041de83c3024e055c33e85ed0ff61ecc33f83f682bf049c07583bd07820f0c3738157184e084440b87b3268e257a0abc12d151e2d0409d92a71805049e07583c30782049c8158127025a1b9c1e092a718c904be3739142824f0f2418f86b5025a03ac29b83c30dce4a9c09c879b20e2534c093831f0d6a0f2409c879b29a641c4368818f03922fec0ab83570e221e5440b87af025d055e1028789025a055ca4f81a90e7a1d9c0438f8f258a011411b825282730f2435a87ad102204be1f8867f0da5049e1f9931f0f5e06140f187950e7a0d5489982e704720aba082cb750b6e2dca075c0c307860ef41e080eb024e0b3c097839b05d604e40af810485d31ceca4f415f87921b9c370815f040a17fc2d8841682bf1ad41e482e90fa1041609c8ae30a6e1b84373812d266a041435a83c907c621b4406813b13a21e4c3d6881102be1dec0d693dd07e21b4c0e18205227a098c183863d0c063bec12791030cd232542388fb0820b0f2437386e1020a29dc5c58b7d035a0ce4a6985b10f3617fc3d69162820b0f242f187ed0f36534c0828a70842f138c2554105863e1ad486981ad039204143e88d7b0b864c7a09cc12d266a0f2437086e707c614dc418815f0386085c5cc8b8914ea232c5bd86bb027206b419c8523229e16c42e085bf1f621e843cd85fb0bfe19a441487ad040a3bbca2083f501da0b943b64217842e33bc09d8ae6842f20c40bf83c9063e1aec10b94570f6e35ec3d687ab13d21e6c83c8ad720e21614155830c842f0f2418f85e3040a17fc2d88f072732386441180f503ba527c3cd873f29a61d744f4821685d704bc075839b07920c7c37086e7077a049c16780c30a6e0f0c3a08709066e1e1c3c490790f2244ec3d6907129a63a741fd86bb191e510478392a922ba1364175818928851c265cc8b8914ea06b48a7879f0f421d54414885d0e123c1a3a0c12f01d60e6c06186e10dce0b3c29b83c30d6e1e9c3e18741040a266c98f85b102ae153a3a0c6b507920c7c29b85ff0b624ed44cd8e19031218fc3a047ed8dce1b843d6882307e61c249da47c3879229dc5c581ad29a61e6c3d690988f4f1ad41e494b10da60814408880f0bfe1e6c83c85b129a64ed453b81ad17151d0618f8823104a1e6c3ca83550e820d5a35bc6b507920c7c8be833721d61e1c3c4879122761eb49ee83f3031218fc3a0439b81d604bc37086e7077a0f0c16783c1024e0e6c3d387770d6d105e40f8671082d1e9e6238b4d0eff420c86482050f0e17fc83c942a8d6f1adc1e183bd073604bc35a877f0b6219c440f8e6b169d1dfe1e088668d6f0b3c1e183bd073603ac37086e7078204bc3bf87c30d6d1dfe6238b4d121a44d235bc3bd01d604bc6218417a2fe0f6a1cdc3bd01d60b3c09783c3025a4cd44af83cf0d760e741cd86ef07ca20a43d9867f28510e6e1e7839b0b624e6433c881e873b2d344d58a9c87371b9c37085ff040a0ba633894b0825f) (ReplayFast.packedGroup 6 0x1d76290806d00d6008400b839313220e1c3258c5f02a6123c27a925a899b1dd426685b1298e1dbc3ae44cd8eba1334471839311de1dbe3b784f511b51dbe03584890aae237c21788da899b23c43ba806d27ae133489088ec8ebb1d743b74775872623ba3b7c76f12ea01b403588e3298e16c40d4883d11de1dd42b488de8eeb051c3d2476f92ea068c3ae88e3298e10e42d888df107a15a4477475d92ea14dc2ae88ef07160c2a3a3c5710aca25323a0d3bb0d3e4a72266c06f1c6247fc31e84cc8e7f0afc1da473d85764a7c1d986a1064e08048c2928c8e27144483b4711a11a196a2c9c5931d9225f483147098cb2197c17f84088b27390c2c98ec0839b1c240e681cb1e711c2600081c91e011afe02182d28d6f025c7df46878dba1b8c2fd46779a2216dc68c43f7811a024c77a41c787ee071a2e2cd1919fe154c67445c3835a50322e0c3bd075d031e366854d27ae1a8c06345bf8d661d1a2dad0750a65031e6939122818b031c06245978a7e14f481b45958a7a14fc821458b9ee63e2c1f78f848b0b076c29845678a3e147401945258b4a1bd428b86c50b9227ac2a5444f8c0607d42fd442991560f4a211c07309c64a3220bc6110572196a1fed06f0cb50fee1de82bb05ad0fde0e083b6869b06f428f812a81ef07a41a68e3501ed0fd604c8e96874314f40f1439d819a0384282439b92a21f2c54f436da712346a1adc60f0c22076a1abc6a9243d0d561dc83ae85d70db41a542e785ce0bac4f3855713b90bae2ac857117c90b9e4ed8bd10aca2f6a167c537278a329c2af8a1884cb498c7e64239a78a28ec64d857519f1081e2cb8e170b2a14ba0acc5390a7a3e1a0abc69d0d4218ca09ac4c1106612fa097c2b90c2251ea093c2b90499045e2519274820b14540a540eb8a2a1f22061c2b90c220932021c043020a2b8407581050186010c1d0812f077a045c61d86e7024e338c167812d05cd049e68681ad0276525c3c3878d22761d541aa41178186010c0828d11024e06b408b4127825e049c09d85210742084408280c300860ef41fe87530e9e42ec3eb90c3026a4c943d4835706b504d6a4b8c36824f0e8410881050186010c1de812719ba30ac0d683bd020a010c1d08c2b05d604ba093c3a1020a030c021812f0dce045c0938211026a06b45f592a7079204b49d54135a54e04b43ba824717f9049e08b83a1020a030c021812f0dce3a4c0938a4522860e6a093c211026204d41ce4117877a010c0828c4080870e8409780eb01860f0c1de83c10dce22640218207022e0e4c115814f024e0e042b5813517424e4c616413582620e6a093c6e10726500c108813502ae04ec2b389ed13b206b4093415787260e044ed4135842204d415789f0826b1efc2b389ec822f010c37086e7077a0f0c08b8899074204bca018393047204d40ac89a0826b0c6c109856b158e2a5435f83c902ae4364a03878b0f361ebc09a90710f2a528c13291be847308e41c08a80847315ac43b415784261eb40ab42078742010c06186e7077a0f0c44c812f040e2a5c18e8ac10726269409b940707920e0454242078dce0ef41e18899074204bc07580c3040e30941c98381127a08e2103c12f0276010c1d086e1077a030ca018393040e304c508831d280e0f241c08bc2840f159c021c0c301d61b8437383bd078622641d0812f00863364a018c9f0ade028e1c98a3e80871b84373889900860e4c61389f5280615bc60a40438d8a1b840218ac30db60e4c4d3856f0c9a2aca021c1ad0086028c09883931455028e1238bd5070621045154043835a14dc285813b0f7e525c10387870f1a430c89d87550fb24a142c58771252214942688043014617143f58720874304bc08280eb01860f0c1de83c10dce0e846038c71154e31ec0d6889918c6525c09d850b0f0e1e3486187550fb24a1494885250926027421184c318ad0e8606183c118e60f040828c8107421b9c1e18899078231921d0c0eb078204bc1de86e10ace0e8436286db10320fd432687c687eb06b43df94970bce50443c343a18a42041407580c307860f045808aab035a0e8486e88090fc904be37383c3025e2264075839307e90abe0d682ae87eb1b8436286db0c9a0fdc1fa8b6716e90fde4e289cb0ace271a1fac5750ad62d8a11bc19d045504be1e181051729045e08280eb01860f0c11b812f171e2e2408b85b71731045e1e18105046e0ef40978b4d022e030c5c481ad07822d7c0758b8f04221c4c5a68b5f07962e621d0d43d190d04be1e08105046e04bc640439d991e34521cdd48f1b090b3e68681ad048e2fc474982ce848f432412387ce86af142c86e92850a4a159c2da8049085104be09780eb020a030c11b8117077a31048ab87870f1a1e2489d87550f5a0d540d68d0d0cee34521aac7711f5e347a097c0eb020a030c11b811707860ef4373812d02760b9c108812f073a27a4175c7b719dd0b9e9538ce2859f455c3c68755240a43ba157c3c90f321f3a11cc31d145233645e983c9280d045e0828ae10702045a0acc56b0ace267a0abca9528ae2b2a08bc6e1078603ac082815702b2045c53a8997281615d453341178dc20f041de80eb020a055c0ac86e7022e08dc54e8a8b135a0c741e4856b280e450c56442378dc2113a0acc6c929322b6a0abc10507262b8208bc44f1555041611b810502ae)) (q (ReplayFast.packedGroup 6 0x532387c70f07ce04e458381b512660ee41888c890576216420286090cbe4b5412e866b09420f643fd470f82720f9c3878b0716d221744088789178a0c6c19a824f20d91c3e656885d02722c1c407907905761c3c74893ed19511c3e15d84050cc6518474843e782722f1465683e7189a111633f867127410f9e62683cf07ca198c33282f19952101458342df87ca19d4387423b87a2522c2db81ad05bd029699a8917025a074c05281d6827304e4655420787a241e489d90db0b62534c0d587f28273305c5e28cad0eb22ad409c82f1194214442d38207194a157464c8c89254e128c11d42078b4e144437c87731076111410383e70b410bc61e886a905e216dc6528b07055f16ac8544139956a0abc5b48bc5195a305c3ac8c4d2726285409c85110b4e4adc0a0874d07cf128c9b7413990d6453c3cd813886e30f9c90142af8eb20abc1c68bc5182e32b41e88ab5142a159464c850f109616ac37c93350ee60dc465085b105e10abe3ac8c4d055e4adc0a3883b19124ad442542af870e0aba3acccab182e219c65686af178a2da472787590ce243a2436c5ad017d21ae8fb8ca090cf0e1c17b8caa90bb1b4c8ac86b5179109b6335866d01c9070e0e1826d175d0e9e01d83a684db070c1368bfe8387070c1e48b9d1791216e862858e90a74adc65042af982e2ad450a8ca1178a082c157484f8e7a14ba425ccab23aa3292423cd030be904ae095816300652116187831301c92106067908e907b03440708226907732ac50a8565193120de35482750e7a09122dac69f25fd005e00b85b487eb005c1fa46b7802e1ada063c017018d159e00b85668b0b005c2c2435b802e0d6a419c0171291076e00b81da8b77005c2dd40f9802e03e240fc01712c1206600b93ea841f005c107480d802e447a404c01725ad029e00b80a6900b005c402407f802e01fa3ffc017278d1ff600b90248ff7005c9ef47ed802e516a1ecc01707b11fae00b94508fb3005ca0f47d7802e474a27bc01709ed1f4600b94148f97005c9dc47c9802e4f3a3e3c01712f51f0e00b91b08f83005c9a847a9802e1f023d3c01725ed1e9600b92e08f47005c93b478b802e4272072c01701c91d7600b907c8067005c019473d802e41d239cc0dd25191cbe1058131275510e692e859e875b082c3df430b877a1cf2168c2bb270201ca038c01700e210d478c42cf859e0eb49ea42cf8946013c32e8609241d08e694e869f0b52128c02782d10b3d08c600b85671fba00ca06ec017238d032e167823880c307bc1134025802e0254725803320ea008e21688b8804308bc0a591dd029d005e030838f00c20e1400b80210f4a052c012802300c20c4445488370ae210e444e40258046018418880250196159445040cb8f4a008c0308311106d01be208842680d71044a5f40258046018418888a880471e94397875d0f461ce401280cb06165234035848d00de0aa406e8503004612dc118402580d61234012801709ea10fc035848d00de0aa401186a90b5608c611891f28ebb1e8c010801722d61e2c3d3814b08711cbe4c2863d0f46018439787a510761e2c1bc875d118a01841bc86d310221e2486488e88e5f1e8c39c87a50042005c0a58439061616ac397847f0a691e961c680608e731ce43d1c38500c11d7635a86b10c9623b239cc8c50e7201841bc88e88e7326143ae87388463018485482308ebb1ad43d188110f12220c99c94bd219204b43d280bd108e1d7411847a5a02a01823d1c06b13f61b4a39cc7a30f4a1ce48b5872fa66a01ac030872f0f4d1ce63d187a50b56018437c8021002e180c11187388f4f1e9c2bc8561109d1e9e422856512591e964ba916b00c20e342bb90268f471e2c8b547998d461e8a3c5c06112560e342b8902680db01b41a3477b8d4614ba3bac747068d1d769af80608e8f1a8c72a44cd8b4e4ac2205cf6b0d36395206dd10d0e2a1c2a06cc583095501b6351853280c30184498875d00da192c4c0406d8eea01bc31a84cd00c2247c06e80db01b2032c036806b10ca4e6c36586c907d2102c49a885b132623bc4b3848f079e056c726815903263e243988f6c8817036c037863501ba219436484cd00c201ac205892d109e1234a5a87468817133403585650aae409c425840b09191dd64c0875d8eba184c266891f01ba036c06c866f10a6262c1c088e907d20f3c13281891ef11d763ae89848edf414480c861b208d1d7631f861301ba036c4c5866f224219943ae85b125e6258a266c37f09991d7603683db0a7214f47cc44cd80c2133449845958b2a3e22266c9430eba01b40358387099a18f40d4806b0042005c0a9842f091913361c38393099a1dbc09689850d6a1b4c4088789219223123b7d4c90ebb133406c80cb040a068c116875d256e395435180d9004207041c9876f130a1dd431f89808eeb247ca5883c70792228c9c389028edf1a7c34d806f294d1d763ae8952846308c4036830b26ba153a3aec387099a1d7429080170042054c35a891f01b2032c036806b03520814116876f0eea18f436994b110220f3c3c490c9119d1dd603587748edf1484035876f0f1604ec3bd88c88f1701ac444877b8c961dd624784f518bd1dbe48f876f0c7e52c41e7888c8edf247c09d863f29620f3c467475d899a1d741c9888b123e0e1c466813b21921e1c83c83511325) (q (ReplayFast.packedGroup 6 0x11a481d4a8f88ea116c7534a8d829a164a543c0510111125e0f88496950b113c113860294ff05244b349cb8c22272a18bd463062d23a60a488e894f329e453f4a75a42229d421b4a7fa076119c7524a7d800e09c41264a7b87c61ddc81f8459208929e623984591d4d29de53b83d1079e300253bcb9f07962ec253ac43d0d320632467d46b119d29c611690a494df48a426149cb93960372533c3c3161d0b9e17390ac94ab038c8e245198a324c4a525c6190c2e404a523c649206906360c68a00879330f463e83c917e5290e06780d10cdd08261048c3289e71aec37784f31049082610483d12896301223bc4771486416422f9056948711ac22c90629443193c0da90508fbb1f7416949cb813203544e542c18cbe0b0432c49b5a0d6322a1eac6fb14410b9e4da82e7079e0f5250cca191a49276e106820b18f5259e39e896690bb217410186ab1106183c4ed9444947f292c1088a08947719145284a3987ce313c5e383cf196128ce2d691509463193c4014a2f836a193c7568a2b88ce4112481c0e3120528a652891d5149101c60388b0e944f070495e4a259fae1a0c7f24a2186ae2c3a19cc33919d1286631f8d22942f1a8434e94a694231a644e849cb8c1e272c84f866e9403128432f44e189c21972486c57114991246042849086db0db48c3890c85db10ac24641e7a71e079c17685b31a0d27f62d98cbc93f74f4436949f58e1e32aa4bcc6c906dd22562c38ec48bf325e42fc889493e318243b9c8150ee600ca4dec6090e6526ce4d98b150ade26f24f7c02f087927b6351851311060d1a4f5c73d0a6127a6367880893cf34442de8cfe938728ec52285bd14b1032e06593c51385277e2d784c293b709b431a49d98e1e28624eac50109be18d24e9c70f19152746003865a85ff03441e942c185fe0b024e5c65b0cba026c06e459380b610f2257c4af27c90536017801f029908a606780df045111b62368592912b25e444a49c9937a158c58d49c789ba17fa4e2ccff1a2216f469249c3938615d42ad8a3a9387292c2b18cf89383200c1ab84fc86732b846208bf7067234423f8c7f10da526ae4038600934f2c4c2b889ba934b15e42b08a368efb021c27a84888ee31dc43be9156933f4c845eb499b8a1a4c0a4adc3c90f9e0724a5842b7877a0cb415b83b514e6004212cc62b12b609643ba4999841a2bf2179d02105e627f24c2c985240e3ed463c47eb8d461faa4cbc64b25fd1d16359874489334cac24c42d1877a0b4224fc5a9093d1cc6085873087ef023c1fb471f8a261c7a05cc6b90171264e034919083d707ac32d482b8d8a0c52133c0f104cd201604a880484d7010441540bb88c602ea0f0c03d04d500260f0800880e34cac03849918b5248b2469c8d314a9262e0788f3a85df0bbc75047fba7961fea4c2caa91352084c56c497b877a25ea4c0c5e111cd25f6011888292f729cc99e4975a08a3ab422e903e92e3016c21f49698d92143ca18496792b64b0a4b1c56d0af228ca40cc6ab0a1e4cd434281431031258612b825f068a213a143c3210d564844143825f00051fae191888302c61faa4afc6030189256e219842b11061cf472a49358b5624d24acd41d19ed254e0ad92a892a3145c2e4912884471be411185f6929f4c7431e869b0c1a1cf24a6ca5313c60f3c502494983f246124a3c73d092a052c019842b002d1256297849503b5237e46f85692831250e5768afa848f04b412348a9a50e22a249ec6b5260124de675857114a50d36197834c919b2ef446649358d92143c499c36f254d24c662e83c9184524be3518325286124b610081fd0a9d236646c82d28e1f1b44387492b8e9a4ada39ac4651d4d11b639a892f1d5e11b475e491f8a1e16bc01181db254d243668985b31a01159e35786ee8373159c0dc9280833715e42b68a2c823304640cd490981be4eba481c0d1062d23d6a1d814c91e302ac26048ef86c20aa2476c51b11b523a639e852c91cb033c071850291c70cd45b648df99ca157466b48db8d9a521246cd27b05ad08b606880e1045917d62fa936519a1234e4698cd30aca28ba469c5710aae28e224cd2b709324aea467c8c90269233652485691459190e3218d2286db0db4684474d8a22169c3a6811b0b41232e34f859a919303349ff48afa7d209f445748c5911600ca457c6a90e7a1ffa454d41b19c1228e1ee83df01c9228602182d88f87222c3e148838292220a44ec5af113214bc296842d03b522662d785130e7a076c21a8534911b177c0fd85a08c1716ac34f860b111610ec961488b9e4614ba444c57919390f561ea85570aca28ca435c20101c9217608d81c4827b18fc42e837f149e04f436881b50ae221aa443c3791899031e0b880c69107050c019413d8c7e04f467e863f06fe1594527413d86f204f22fac5650aae28b209ec6cb027a2b3c6358d0104f61abc1bf8a3704160ddc5c08131191e30bc58c85f5078e0fcc33894248beb0c9c1b9945f270d126621581da827b0dfc09e8565140904f62fa837f04f61acc365856514a629042de849913ee04f4193837328be4e1c4dd45f58d960dfc1bb855711061aa495b85f50c1250ea441c565145921de8a992c922b904f61e3813d0de112662de867f093121ae67392152161219e33c83f090bb18f413d860927d120ee1de94a08ee7146440c47598236) (ReplayFast.packedGroup 6 0xccc006807126fa0a8414d828f00060f8c093804700a2282c0449045201a3c448189017148608d41fc82ad1441011e1f18a0b201a3d4c7889031202e40fc0238235019709443b487251e4101c61c28389002600344fa807104b6000c1f18777145d01c61c28389002600344fa807104f20b040ab833f04ae004c06583890d5623f41438437299a4cd44f4428791fa16b427884ad07a6258434c8286858328c44fa427993ea000c0abc3e3058901c6009838707120e140388389002609e2006c389002606d432780cb070e0e14355834506820d0c0ab937d054201340d085ef01120324066942d1486477c03882c1151a14a49a580dd0c021a9436782db0b92289c50590311fd241147c5904d14420b9400642c18c9e11da0abc34306820d141c480130c9e0e1c1c28157051241bc16080530fa601c40579131148611b42f4865c858341bc32782d700e217e4546805b2696200c16091f50a020ffc162ca0b145d0b0625689cb0cbd055e1a083450712004c0da864f070e0e141548157012a48d4162830f12f6274409c860f0c22220c5468a7a82af0e24009864f068a0aa41a18387070a055c0c182d902720ae41608a8d00b64d2c4e587ed0cb20f4c26f88028583060c09c82798c9e17e20abc64f00e217e4546805b2696272c18b810d100501c64ec870f1472313c6588caf156e082c132401380260a3c14d82a1070e0a9c0658389070a4df4038812787860b6a038c6ab00e2000c13c86a30d3a055c33684090c260f8c3bb87d5024e04e213cc0030d560d1c373827900a21cb453a42798c1209e41d594670a6509e63048e28824f19145924071a6fa1aac02681a106820d0c2f78089019203340388155024e29d429488190c02201c3a693d526dd049e23b813880e34af43ac8011023601c2036c60904ea049a009c06d0026032c16083230cd209e412d83c3268a0b6416d82b9051204343ba873313a90b060098389058217e409c42c18c12032c03685ab11fa0c8429a896111d2093613a836284630c8447e860904b6216494682bb062629cc136406d84620e1412683e3071201b43bb80cb0d561824191832b086e12dc33484ad0cbe0aac160825b07860b6c1a3908b060e1a8c19282dd1df62a745458e9f15550b063048d8905810cae1c2824d07c60e240368cab0eee004c4ba4323871201b46558013100509e61c4806d164909361c4806d0462000c12d8b2484630e241c3801300da0c8c655406d819608c41268747070a0e240658231049a0f9c19580130b5601b440185ab0c12395495b872d0d36176c14182790c624de41a383c31d6a4862036c609099a14cc34d863704ea0a0c13c806d07864d149bc8eb513d6196c90c805f08da12c420f432b819608c412685ab11fa2584001424d870a0e241c3819b07cd08c61c2860907120f9c00980cb070e1aac1a28341068609342d58149028626f40bc832b0a521a944018669067a0f8c1cf934505b20b6c842908b05720a24086823110b90e7e2df839f055116fe30482751d6a18bc3f68660867b0cac0098389070a0f9c4018669068a060c19e8289073f1ca431a433d868a0cac009824d0d560d040a485290286182435282a904ea18bc3f6865886570e141c483e7002617e2191ca8d0bf109361c2838700262a341c485f907cd004e148829d01960e241c38013000604e41918775067a0f0c5878e550a2a144c34f877507864cd42d58535000610d431e93450066093415585bf13910c8e191869d125e0eaa191c003068e0f0c4d9813880270e143848389070e032c14e829106820d0c15183230026182c4df832b049a0ae4587432b8b561aac4f6888311d2188c20c8658802704e40a4812d0c7a1aac30489bd243e4d14399824d05560ae400985290c461a949dd85bf0d5a0e7c2b18be518da30c4568832b19e90e7e52c89ad13f2282452289c3035a0e7a2dfc5bf0da620443cd85610af228f44ee8f1b13e5004e45c80130d36195431d4709870a0e241c380cb05460a74148832306860d04384473393da25f2384c149269623f440f85ab10b20d8c44188e9085a2c3a191ca8d06460f8c09c877714f10c8e191885916491406a168a550a010c8e42c89b307cd032e1c38389070a032c39982a10536274c622937d0d5628a451f834726961a8c34e86a1064614c402887ed05b61c2251fc6e7152128a64e983e30c9e31140da86fb0d560d0c2f7921f145242b44da904c94530f9c4e0c57914511cce1c480cb070a0e1c54a8a3f0e6604e43278a910b5e2702399c3430e6528fe1c48385152a032c1dd873292f328fc4d647338c9e1aac3998a8f09fa200c65547338df60f9c90f89c081970e241c38979054e0a3c62280cb0dce0d0c396c72d0a5d032e1c4838712f20a9c14d828f01962ac41a340cb988a4d2c02683410112032440f87330195274e37d83bb0642000c0268089019a4af408d80cd03823cd43ac497987122a541c389790dce2a4a4e0c4fd100525e61c289d3071225e454a81390df627024e9c3bb152a25e41c483850df62a5c4e089d2952f0eec1c483850df60d5a54ac389070e31124bcc389070a0e1c4bc8c450b5e2a3c549c34315234a9c0654a8f8b5e1bec35586e892f30e241c389791889299e42c8b0e92f3299c14e8389070e032c3648979125e0d1a4bcc50f12f125d64ba8a8f1d4a)))) (q (q (ReplayFast.packedGroup 6 0x9b427b88f0808f0afc02343d98b5a3c2485486970d260f62336c0ad08623c62330cf3112264d2211cc4a300e60b4434f823887b30aec945842325aa0f622e5c2bb080a19b40ab41f980b247c40a5415f89264d22093c00316de332c330813d024e316455e81f9198208440af8c1f064e172c5874661824e316455e81f919822f346658569196a4cec265812d0b6e4adc65f41f980062dbc665812718b22af43308bcd027a456431d81f9183d198638483cf025a04ec3308cb519764adc65f85bd281a07246bd4709888a3a1a330c12d02764cd465a4363865a0d8a321d0790f2202e231dc811102e1e243cd87b30ee118d641491348b9708441de86af22b2275c80e8811078e0c1c3a8938705b606ac91f41f9864e2c3c0c187df253e4a2c42c80ff003607e40e087bb0846172c25388ca8c5f4a2c87288588c1718243ff46018c12265a255c2ab2891049e255863d0c161b44587900f1c460e346aa812684a304f412844ab99962c3c18886010006182c5b788590955188e0018b6e8c1718041578b0e8c030e3425fc4bf144517ee297888b0a5a53340a545d98c8632b228cc6a70a310d8e30883628373006c0dc45c98a6e1d122dfc60f1401008e2898022859f000c41b412b8e3e04aa122c0030489009602980248373034c0dc402180a6008211cc2cf047103fe07f88048b0b169c42392b68a0307642ec44c58f36480a25fc571196912ae8ac88110fc61e2466084ab0aee288a255ccc1157a307c8ab812d256e32fc11d94c1179a3a4c65d438985761f7c1c482870036007c26684910d420c9494f449180e6108c255444393ee15c461442af8d520aba21cc3c70cc620ea204c9c70c050ffe287858487f33a4c509427384e60d8a1f3c3e70aca158450d43e7911228f20a1c4df02850f5628792a71116236c0a543c982de4f5a1ddc47f0bf50ed609692b6875f128c9dd85a900e60f4c27280e108710eae3b19222873f1b9c16d43898fbe015c0c1438789464eec1e98a4309be04d2156c23507f20ab21bbc56912190d364b18c950ae2286a1a3c5a50b390d0e06693f483d70ae40f54341964a2c7c2b48b12867f13dc247433d8b5e02f4993873c867303349df432b8c1218ea192ca7303810c8e3ae860286433f1c7bb81871d050bf668c8ae104223202173c7d921350326064808884bf16ac12f844a85bb2ea469242d989d62aea162ce4110c20002160cce90ad63462143c7df00a6060a13cc279100e52ec5424279888603844734271890614b212fc80715090936109824c84b714442518991256d096627283d284af44c425f42518c7e2fd20e2c7cf038a41c2001c377000509361058a5c846306241f9420387922e945dc41c5855606ac17e4167a6de24aa006c9db001a084c56d41499a322fdc6928c8115c234442db84ca8287136c32c41279382212a023c3b5029a0042006ca0913b62aaa001c047001a0e141c486ab024e000c59283c302861bec90f8cc88287255c1e1825b26960522001c003008e0e1c1c48385038a096c1e18142829309641a0814914fe037420b82b914f9050e9e88203028631fc5278bf5187e2b7c2228166838b0e14023800316464f44593863f0da6203c83c8a0b1f99049e0018047070a0e24093825b038a348469290ad07863f3441188290f361ecc6408c41245e2fda0e2c1270786096c1c48003008e0e149e881c5040728646418c430da6205c3d988110f3648bc5fc41c5808e000c1c28387038a050e31f86650eee0f92032c5b10cc61d02001c00306420e1412d82bb10b20c3c4bd4003808e00340938203070a0e1c1dd8321031a23f40328003099a0d3421587d080cb144403285a706420eec47e8389070a1aac1a2814301ba1a943679241049a0d8c15f827102ad080e0938385070e0eec190818d11fa011c00683890406000c12b825f12ce0f52101c321077623f435581430292289c06e90df029a0afc39e86a50a9e1b3a0e2ca4f0ae2339a0c6d45d257a07f41d8412787120e1c4d38b2480e3016c02980e680bf017c0c981891c99017e736818b1ed9011e02f825b001a192c0238289051e3554093404780be096c02383c3068e285c006405f801a011c02f8b0f0c960e1c1c483850d5610bc2d792150c56133429993450df608ac2eb869b0a2a487c0bc83bb07c6071410180710cda09b427b849080e3182432d8eb50c65017e5878071008e18240068387071206349a289b70c960e1c35586c9125e205430686370fa200cc14784311aaa017a0abc3af07d205361d781f9076901c61c386ab0c120c84023800304be23f412b8773071226da036c4f5091d011e006804700e20e241a28341068601b471182a102ad01b61c286ab085e16bc0a684bf098a4d14250806d0e1901c602382a1068a01c47118157824e2c3a038c6ab070e18240068047010223d434d875927aa1b241c28389136e08c417385f51a4a279c19c404786820d14304800d0c960e14355815700e2011c0a18149267e10ac29486a5073e4d14036c06d1105053627a86fb243d011e0388343001a0e1c1c483850d560534023805b04a1055e1a18341068a00341c38389070a1aac47e804700b6055c126814d00e2094621f84f5096e470a126c42b1105055e304824c80e30034325848e808f4cfc0064013830e3e2a006c389002606d43278387070a) (ReplayFast.packedGroup 6 0x1e243cd915729a604b40d68852838b071465282f1178a000c55a8b69195a132c99d8775025a4adc72741c585e21c3c65581c5160e0ef430fca3319110bc6178800312cd07166568c1707960714314861f195518a655a81c50c520e0c50a86f50d4e32b460b83cb0e5e2c1c6448b69078641fa314c2f1038b305c5e28139195a2c1c6448ab50c5232a430481c5194206b411d8961194a32640218a3285e3000c1784629995a50d441480030ee22da2178cb69195a2c1c64482f112f6305a178ccad064e0ef411c876905764a7c0a68ca10c520f1c17881ab195650343638c9921ea41dc2a8496796d22c1c644897d182e259c1de8a33195525f6656897b8796187c55a8cab0e5e0e0c50a4967864e259c178ccad027a1abc369880f20f20f1c1f28fcd0cc60bc24b3d28b160d0dc63cd837085330fec14c818292c7228c3b44157877a055a4b0c3d1281905868648b96820b10bc90a84f5258604140b0851120f645344d549578b4a454249ec64115bd24be6a289139c0211746fb44bb827a12ec4898d21026e0b22489c13d19d11a8e1798a6483b73fec7f9845d1cf1011e29685350d46144c02381da8e6b0de46404607a9864d52269cf190a22133430393d4842b41247c58ead1e22085482244d189a6134426c905e89a7416c26990668a833c0c77f85411dd517362e6847d1455173639a8eac8b3f17342cf48c580462312466c6c91f1a25a2136c26d0809041695f810490af04cc0988b328c0f014c8ba45cb82762a222d6c55717c512fe1bf8af28887000c17b89cd0ae22dda17bc2f70886269c19984bf0da224dc0cd88cd0bea16b429b85cb0c0e42a401f90e9027a19f409c84f50fe3053c6b745cb926e0bdc22183330da20fb41e5861f07290bde4d384bf126e066c466885707b2181c2e589cf05ed172e15d85bf077a1f2c3fd83c70c3e19b42e5824f125d188635887f10c41187e09e89128c0f31942b88a04888f111c303861e925f4f4449782b30da62fd440790791f9a2fe2497c63f0cfe09448fe8c7e897712ec5ca416b81e205aa009cead00263fa2493c3cb0fa5244e3e99159102e1ecc8f0488d89be121a063c027005a031a2ebc88d0bad045608a81c91d364722057c01b065e4a7c05744b7896e13fc2d58436921b160c2ed4707807a206a062c08701890b2631f8a50842b119c29f82150e0d01be38b87b900dd047e0a7814b023e14b2130c2c904c123f62c1937491eb35c437448f180062dda474c7872191236e36186da8c533994314865c90d7290c84688d8902b12b42ed85c723ea10dca669371256d1afe9a2826c8b170c0c83789d0874f42b41b0c8db10290d661e383cb0ed22d2a1a9c4dd10d50c861a583b6830f061c18fc003172d061e1a98003063e0a24147828305220d641bf836106ca2d6c00189cd0006061c35786d3102e1ecca2b8b4b0ed22ba20c3c205030e084c10583210b160e9c756435997261abc369880f20f22d6c1a88b3886ab007471e431f86f241bc1c7838d05120a0c1318003172a273459c893d06a61b4c4078791063e056c5c086bf15d10d4e00184ba863f0d641a98319063e0f1c1aa8b4a91b711e423390409197160c2eb44a5894a2baa455d12722ad226628685bd2479222649382f890db04c4106949090c30f1c3b4478f8726192434d8f6b0455032600c80c88ee31ecc3c787a10ee1217634c86a128f9212e3e583b6908f01a404984cf225d10061708400900f1b9c816468b80ba098223ac189031639e21d7c80708b611d47384261847a000c13043878b520ebc1c344aba53e1a84039430d8d1612ac186483790520be23f7d3c924fd165e2cb8f830a723e020c2cf1d0fde06140c78e468fdf3c743f78e2e8b2b29344f083cf140505660ac8594903f27fc51a48198bce28d240acea708be3aa2403cfed08d239ba402c56304111ffe5068191030a39323fac6f510d91fb600d89ee830f162c1f781871d4507369d681cd08c61d6a3efc5af161d1f6626f866e8fab049c66447d3827a0f92142c9250cca0a12158c2b12002401c33d8fde8fa3349416e85c3188107360e68fa7039a3bdc79642d985b22aca3e7c12526f5092695f84990a22007412082488f7716a48bc479790660b52225c4df07a5041627a85ad0896113c08285e08efb082c5664775995a16dc650471f95c62e5c09d8cea894b2c5409d8a60893b29bc27e41178cc6045a05dc41501750ca6092871e825f0ca4097442186222c9209ac4a508561082082c0d1093a13c409a4071817a01c40824773a40210ec2984769864e4a2a124c2490fb904be12a812e84af16bc12b89de8ec74a749dd804f27aa23240fd83f489df128c3fa84ef07a61a7c9ea929d03f651aa139c32704e51d6691b865f0cd6107a015c019005610f4a4441058f2e041405e44958e7a1252075c003085e1e5c05e80e70efa03aa3a6c05108791d1e304826d24cd1d1630881ea84b3096432c4741894200ca399d1650e010dde1bb93e08e5b51742a547299186196c15f80328e1b411430e90168e1316bc44c84948c6b0ef415d866d0b9616fc38441c5838a4eec3d086630c691c2619788328cdb0ef415d8859030616fc04a80ad0f961fec52a80fe8c5f060c31780ad0f95019689a80651e0d055e15d8156893f18242d482390cda128c24f88ab24ea013c15c80330372)) (q (ReplayFast.packedGroup 6 0x129c12486c910d50b1e15c82168587026c3a042178cb6085c32f417181821b3428787cc81830b3c1bc82c3266a3c543078611137a1b34021850f0d524aac90088f902e20c949948127006610cc11584fd0702003406081b5058d0c9698b880885cf061451142cf87923c52163c9b520010b0e78a88ed0e1e143c02d805911720e043ea428d88f20df2006c00d12f109ee0a7852b07a909e651d81c4848b11d4122423fa84e1724683423d847e08f419290b484d714d4026811e84cf3ae444591750a5d097e7b781931ca1091672c81931ee5062e287818b286107c64e688ab13ed07be0338e5e832b1cdc42b8a81026e298a0c5c51b005e006c3b9418786de053a0b3c88d079904be3f694cc8257172c59c40fd878208ac021883d01fa0ef40b3892b025e068492f8195053e46f437086e7017e010c095805b029600b41e083bd1256097c33483f713020764354931b058e0b0c0c39275070209fc0f7820903163a242339012831707c40c5900b08ce39ea0f8cf0f08ce387a0c5c04103e213448178ea71f0e062c13341f184d6119c74c41ef8eee05620c3c7d90ca61b0ca1d412b87821b841de80430dce02fc095827882cf04bc0d086e10dce02fc0218195078208ac07e83bd02ce07cc0fa844f0b0a176c1c086bd087205620b3c3c10dc208ac3738043077a1aa4274810b04be096c0b3412f81fa0f04370822b1caa1a7c31592b7053e010c12f85db0cb21e3c3ec411d99fe1f4468840fd878220f414f80fd2636047416382cb0456426c3ea411d823a0f04370829f077a50e407e883d04561b9c05f80431e2e43cc4c0832901a607c40958435025e0e540f78d21077a010c09e87d703de0f4c2fe869f0d321b4c72a8373102204b40c3878922ae30fa0f7c609115d04be327839504f6127a095c11f015a277a08ec0fd07820a7c41e86130cde197416182cb058e02641e981b50182181434f8043077a50e4115811d05ce0cac0f781f50b3e04ac15482630c4219941f3412b85ba2714827411d81fa0f0414f883d0c2619bc32e82c70fa903f61e08395051a0b3c19584a3023a03f404d83c1053e20f4122812f025509161e083bd2872515442e8244865706840818163011104ae167809b02561aa4154835d0d4a195c16a85e9051504be37083c1053e20f409580430dce02fc19483bd287208ac12e87d7290607c44c0412b87820a7c41e80430d321b3c122812f02560b1c4e842cf8dc21b9c05f85fa82571a741b383690552068408186b702550a3608e80fd01360f0441e8511083e1a7c1e0829f0456274415c873d086a18ac0d0828b8bf20712122c2c30e21047607e809b07820a7c41e822b077a1824a1c828d0caa0cac08487a70d6e1fcc08e869b0a2a16d43ac8637059e0a2c09c8777086a25d208ec11d04890cae07e828d0caa0f041de8609013608ac1228275023a144428985150e7a1d640568796848b4fa41ca411d8d5218b4122811d1ca90a3630483c10c621b2c1ca40fd81fa0a441e08655072a193c365832a81fb0a3414e83c105460b5437080fd0dce2a14115428d853a026c37083c1053e20f411583bd0dce17cc0858f17117a176c47391ad05aa4b0c0f9828d097a0e5224fc7d724de0e043274439801e070e40281c281d710bc31580eb020910c68ab8c388723000c5c643878592293a1b7c50f06dd0df673a84731fdd09361268995136208444dc424d849a266452d437ba2a630e20dcc39110a616e41bd855b093e10e40dc855310461d241be41b98a6e178c2d484a309de0e1c218869f0e1e4a740dc88cf0f7631fa24fc43906f6156c32386c310a64d1430483970dee127c0278eb50c6d1bde1bd855b0c8e1b0c443823b0abe1b6c37b8bbb06fe2812443c6470d861b6c37b8c728ab7156c0e247638cc6291a1becc7f06fa2fd22a9c3910fc65304687437b90a60e442ae85370bc63484304855306f61d8c2888faa86f715742dc86b906f5154e42983910aba34842dc86b90aa60dee44388230abe1bc43a4839714a20b741bd8bf6910f15743f194c11a21154e9a2849f16490e46429855d072e14dc309866527de156c41181c50f121f8ca60855f0aa60e44674825b1a210e461cb839119b6290405e812d028e455c5c243918bc616a425192bf070e28b434f929d27aa175c1c888c91f2a13948718b031fd631920e4d4b70392455a429c85308723162429c38f0aba33223f6c02d004e22743f64775a9da193a1cac00307291c1e09e86d2823f047c29a42798dea059c13c46bd841229e464c43af824a4d520edc3af03b5111e35e8446818f006c06341358a2604d21ecc2af07b109ce30882728cd711cc383459f8b4a167a0dcc02d037100163358004867b0cf490042c1977a0b02387c609139518a622a89b28c3f04c49cf4401921e4a9a06dc03b01b6100221cc21111110bc609e9158838b0bc45e281c5110d0bc617883490e1e32ac0e28c4d160e32241e0901a85e30d243878cab038a31341c28b6908720bc460b8ab51c9e189c5838c89035a1eec6504439995a0f4460b82f1838a31341dc82f106921c3c6558b071912187c3dd877519490bc60e28c4d070a2da465686bb156a0bc464894bd0f0e2c1c83c874921b61bb421c8c1685e3071462683490e1e32ac1788c170772406c64442f1838a31341c28b69156a32b41e887491046) (q (ReplayFast.packedGroup 6 0x2fe05f8065130e023c04682471072082c09881d10ea642ec99c8381112d02fe431806580ca261c0d4808f012602340e08973111e24a405f895d250a142c3f4885b0eae082c948885f0716234205fc987017e07044bf86f5111e01944b9808f012602342d5824912d614342c7885b0fd208143ab81d7025a08da0e0c0bf12ee01944b681c1017e261c0d4808f012607544888a33077a010c12089190f3e1f9c2c841d5930e06a4047808d01220a1c3f487e70eae1e8441381d5255e082c11e83bd045a27dc2de940d07063c1c0f5423d930e023c0468a33047a2124948838b116d0a1e0478093250a164411e804312c908f64c386f50d4e1ba451985ab127508b61de804311fd070605f88810382261c37a806510fe023c04992850b2221e443e85ab049107063f389870f3e0a1c1de8a3310e902fe03289870352023c04980bf10e6223c43f9299045a1fa443787b30f420a1c193928b078e0e0c86c8834817f06a40328987011e024c04680bf12e624a494482110e9e216c861850b0a1a16344ae896b0b6240e205fc003011e024c05f92890e9e430c94c806512d902fe05f80650352022c0478093011a22d448d92990fd21d5c3d092910c3e075c74e8915108604b447b8911022f2274742802d047a1d12032c11700ca242c11c894a822f01944478065130e1a9c08b828d0b4e25fc37a92b7025a0704a4a88d0851b0194047808d12ba0a5c3cf875525220a3208bc11725121d3c89d82979d3a0194146c00311a1045e0d4808f011a21cc001811680cb06a4490808f0122019444292890e9e44ec957894504722412123c393130d02fe1e183bd008602fc1238871050e21f43d08836848f261c0d4808f01224a243a7907922764abc47f9155273a157c0f58383107d02fe4c381a9011e21cc45a88f712323a743cf87a10eaa20a430f91550e96210c1c181ea80cb261c35381a9011e02340328873123a1bd42d29295017e23dc08bc8b51d3a1e7c3aa9291022e2452032c98700ca0ef411c8957128101960328904822f0ed40eb4065811e023404892af0f3e1d5408b806511024a44670825b128101960478091255e1e844149435130618244c381a90a4a019443e86b90ec63e42032c08f01224abc3d088290f3e1d541e58583130e0234397929100ca0e0449f824711b9019612d8065109a0e0c4704117811e024495787a1105250d44c1898703520e4437a85a50a4a02fc45f86b91f22045c45b42878352023c0488871255e21ca120c987035223dc488891d1d3a1fd445a42378b5652743158e550cd2176c2ff8eb907ed08b61e7808f01264a6486b948a844b04dc67041eb91ae0f2c46a40b3896202ca0e6c133139907069508e9c83530e3c4c3416985760b4425589490cb905266b78d670cf635ca0a0c0190ca104e69448868826b27348ab89f6812b10c45c64011812a026c0868023256a1a1499a891702e2010c28786a900221b2430489bd048250ec3fe87eb0661004648b810d012a12b401385e901364ad499a81710086143c32783750ba200441858139100605241ca891f050e0a5c0f54095821a4cd40b88135012a02ac0a085cf0ba2039421481498d320d6c00181868283043448b84b9266a143c1ba4135821a010c2d586a9098242142d5810d0d0a245c013850f0a923a3c387931d0cbe0ae4462410d821a009c0b88395034a04d448b92bb0292049c0e2829d0bf104d60b8810d072a05040bf8199034a009c02186a90a564dac18a869d2386143c99b854f026a009c0b8804324c217440b4864f036a070410a92bd0eed05a60218a55285a24b43d292dd05ad04360b4854f004e4aaca6692b70a1e05c409a933502d206a40e0852f008605d4086911b0a8e1a7495e8139045a03440cf81cd095e137c32c410d804e4aaca66850f02e204d499a92b702d206a40ba81c10a5e067c11b80430a8e1a7495e83e30272073425b810d05b60a743bb85cc839b0f8c0e6839b06c106a62a7816d072905a609a8171008605a40ff81f5072a40cc0d44169a56e4cd42ee817114aa45248558027255653340e0944f0a1e14bc259804302d210ec02e8051024e196435092bd074e04e20b4c41d0cb104d609a8171044a50b40668233045e388c0138043072a06641468917257600448559097076204e42368169053a049c17e428d82e20e540cc822501a2009c28793550bd2107499b83d2826b388c01381710086143c99a8395256e4aac09a812f0cd20334a1690ab0382151c34e83b10272200c1b0829d024e42b2120c2410e8905a60b4846b06f909260218357004e20aa0b4c28d1cdd04d63f792aa804f05c4354813502d210cc1248969119a00b4013812313e10a1e8b482da8493092409a8003242a05c46648b6f21622f345118e8702622af2124c13502e2143c36294030dbe24ca0b4c1690536085e14e848c82d3490436f9403242a1f5209ac1692556050428790bd2576245c263921502e2010c0d28761266e085c1ad8249050e1f7415c83ff066204d417685190a9e42ac2818774849305a495581a5028220cc14e82ec842f4cb414a932882d3143c263921508560e3410b85ab0b4e14ac12481690a9e3eb411690a082d305a498e80328493184416342178856143c2639215254e05043878249093200cc04c8216849310ac90a80430d520ae420b865f042e) (ReplayFast.packedGroup 6 0x119c70042f180fe11f40e242ed88fa244a16bc03d007636ba166c2d7059a34f216bc45b08d234ea059cd5d1aae11a4694404b809602ca10fc2a3054235120d9c637036901fe03f86e5052a4ca4453417391521712084c6910d2e467203fc2a30d521aac03f8109054205cc0a793611ac2064c69541738d561b8c37286dd0d5205cc0a7936111e905ce3538a51027a479418889ba821301fc14486a7080e0e5408486910d2e3aec8c1837281ef351473e8d5c814f1a4c1a7407f80fe038406880e30d26431c053880d0cb101fe1c6869300fe4a6c18b80f700fe1b74422821f0bee0a5409340f780fe4a6c1c686dd0d4e03dc422821f02db17dc66440f78d260c5a05dc4251ad101fe03f86a9115201fc35486a70b8901fe03f86930d220a8c144863681434a2c3bb407f85461a9c0d984210a6e1a4c03f82d70542351401d9463014242343ec84e31c16380405d8e08814306cc03f82891b9a1a9c690830b1c2501fe03f86a70366348417686910d2e1b9434a81b51432028414482a123ca52ac8468315108a05b42a590df0baa39846068dc10c3237c2050c0f7061e0c4c03f82ed0d221a5c34a82f101ca05cc050943f1cc251f2178c6a7036a0a84a5540f78d4e06cc592407f83660bb4353869501ee06d417891e5143a0c54189830f00fd0c563538b2485e31a9c07b81b50d26021ca75929b29561ea438840f78a6e1b8c37286dd05ae0a246e6823505e205fc1bf94eb25ba00fc6f788f501ee06646bf42f18a6e1b8c37286dd048e00fc47a42478d521aac0a741b38d5206cc1bf844283670bb417881b30d52091c408878919ce1aac5c98bf5297a2b7a0d9c69328c61aa435381b503660c54221867d0ce253ac85884f71c190c5638c85691a2d06ce354869328c61a9c0da86e30dba19bc96380e126ce06ca178c63f0d26518c4e882f10caa384c1448e8a8617187470042f18d261a4434a82590a8d0bb634989be85af0a546dc42cf8a0e0712163c3cf06360cdc3218786858350d43b88828852f0acc5e6428d865a1cfa0d9c6d12865030e2b680c2802b06cc00a4287824e093c3c48b6f22a6307a13ec64b1c51066e0cd91db266a2692124c15919fa05be0b7876e848f010c4fd424186f62e320b7ca4b0e19031e82785e71fd1010e09e915900861c1c3598d008087010c0b8813d22b22c9a061c57319c1010e38386b1027a4564691813d22b2010c1bf834c8087504c09e9159048e0904063893700864ca438386ad02de1e647c68249006609f40614249939e049a063c13d22b209042be80c7131e20ca123c13d22b20dfc1bb42418e0e1ac409e9159165204f48ac8609162e15b44cb8b0c83df1a4c2e9406580ca07ba004c065001108f60328992847701944b7423780ca1bf2116c065225d005603280148453019438241eb80ca20720ebc06521a901d6272807483ab10d439e41d1a46e34820e0ca5500e906a66928ae11a3208ec620416999b62b4c09d8a0e829b343c3f08d0882731b74372840d23c903061608386812717d467f40918d763e4a047cce9011b15bc0e2408b84521e8a032c0650116204404682f1115a01940458811011a1c1c35889830d660bc44b5817112ba15b43008938811b01940d488eb0116204435a86d30c7e260c0468823114a101496d898c811b2634045881100ca02348ac808f012206a403286af1f22022c3d6867922b90236045881100ca06a446a9159104644d43d686792851022e00188a501160194049824f011a04e40a682f10e0e0c9c4ae86b3018225aa0a6c093049e229409c8065024e06a41f6866c82731e6c11e409381261e24120409381161e2403282f10e0e41cc468408d8126023c3f192850a42229404581a907da019412381d5046e25cc178866c8117000c046808b112502360a6808b011a203c83c87510352000c0b48139171905a615d81a907da01943688011117e234435981eb078e0f3c3b488b0829b000c045879b0352023c048822c8117022c3cd8eb0811722940d4808d102e1ecc3c4808b057607042df862f077a08e42d781a900ca0aec1f680930122093c19d8335025a0c6494f928b029a0f1c1f983f1060e0fec38990f50a6612d432e8f7f02d2198c1bf81810fa6217a0e0c789011a0194407907901160704093824f269a0cd418c929f251606f41e387390cc6159c4c641c180ca0704127812683831e243f183350d1a023c049858f12d902364aa81c10fc61d440478093011a4a140eb81d500060744948887e83af023c3a8808d000622dc948887483ab08e400181d7118d070644f81c1011e1d4404681d4848f049c032422d91664abc46841a980ca248411681a90e0e1b4c31f8983071a019442a85770aca15c44bb8965126a25520d4c0650d5e1ad40d488f283af1e6c3a8808f011a3a740eb424191d64b14463423d9d62231a11bc7e30f36023c04981d1047a3a7411b423d8fc61e6c47d8e9d03a108de942890083a3023c04981d0845b24840d48811114a1e6c475898d046e08b448241eb8dde3f340f54237811e02441d1422d910a20443f187890ea201940478093011a000c4639291258a255412782af024e25dc11c929912d907ae33192371305075e948887083ab4a4443141d191764a1446041a986f2248205fc14f0d52268a032c1a9017e019444d40bf80ca02fc0e0c0031125))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c01040e588aa36c46d784111cba39a4375844d1b6614dc6db84d701361e8c03a8dba813f115403f8de51b7203c401d80790e2a1c5c39d910d0e460efc6e6815d060236e403f8de50dca090c072810b0202368c16d8d5d2596027c0e58d9081cb02641a992330f8216ec7078d7f048a0e846c8408b80d600ac22a821700fe1b8c37286dd011637946dc848d1c0203c401d80e50a6e00fc13488f51c12016c0d940e58056022c10b86130016123403f84550dca23bc154906f06960c041698029005a37e419f8b2129f207cc12280f681171a9c35480e502e6085c005802b08fe184c04586930d221a5429b854d007e03b417582430cb503b68a38d6d1ac635ac6b287271ae50396005802b011613ec07282010f4a1a4c32d40e5805613ec00586e30d261b742ff87c10cb5022e30991e280d701ac03dc693028501ae0158d4508fe085c00584550c96478c6a3829100d500ae00582170d4e071403d864f0c2603b470e8d3300fe34dc0e286e30dca1a9c3548437097200ac16d8d2901163c8427884f90c521c94a74914501ca0efc1808d3481db085c0c9407b83263512034c2911a89019603f8ddd077e3712005c065042e01a4005864b1b71002e03480650016192c6a2400b80d20194005864b1c01002e01d806500d21154309807f0d261a44076847f1bca37bc31b930901e20b8c005830300f201ec08587151c1e1ef407c8e5d1c1103b6032933f00d101ee0f681088043115403f86ab00f2206c03d80e91b3205fc0c880211acd036e11a937e80d3085c0e280db038a085c03f86a9032634dc69c8d3d05c601a422c8d3b086e12b425c8d3f1a52133c02080ed0eda077c0f68d312126350a0c9c1c500fe1b9435386a908e6119c6f9843709720b6c6ab83ab02fe18a206dcd3308ce36c2045c1c50d52030c585406580ca085c045819301b6383c6f781ed1a8a36e401d807f1bca0b8c07881091c0105760b58dd68213119c0eb40db8dba1a4410b807f0dc61a9c34a864f08aa13d41dd85470bfe01240e380db02ba36dc6f18dff05c607840ec81e903ca1d746be8d8f259e517c13b810883c301fc6f180f100f2450411d884709ae381c708865502d637520aec07f03da05746ed8df301e20b8c26a85390479036e03f8dd901b603c493c41d789aa08ea0aec1ed00c601fc0eb80790e2a1ef43758ddd1b620b8c0ae93051c0637ec32a816b1ba5075e03f80f101d237741178539007e359a0e3c07f1a6e34ec69c8d3d1a860b8c29c806909aa1bac0f6803f225a08b469580ed045e34a20c9c69100ca1a9c35486950a8e05ca0aec1ed09b208ea088c7331e4101ae69d8d3d1a6601ac69a40e980fe03c40748d5081eb01fc15440db9bce37a43758dec81171a4c04c80d513a1019634989bf042e01fc178804900ca37dc6a28de51b7203c404590930be6115403c87170e461ee47908d5d0882382420984270dc61b9436e86ab0a4623d404ec1a30041022e0328d4505e237dc6d1866b0e3a1e1403f8de50f0237ba032c21705e20124353864f08aa022c03280db09ea027407880790e2a1c5c38e91410f6a1c8c3c280f51b5a1e046ca40f581e2137479080f505c61e046ce8d9f1a9a12c46d081e11e16211c29b85830a0103d626e86e30d2a379c6f48d53096237ac0f085370bad0276353807f0c9e13d410b8d311a7234f407a90a705c6077c04e80691a5212c469f84cf03ad036e10b80490d4e193c22a806506160b5c06d8d3b1a6234e469e8d3300d210441488d35046a1e043c191450452389c8878111069234b40cc922a81b701fc37286dd081a036c6d68d9507de316206dc6a70c9e115407880790e2a443403f86e50dba10340ae8d9b0522365c06d910f069235d40cc91e482bb1a9c327845501e201e438d875f0e2a1cec34b81930436379c6f484110522370406d82ef05c208dc1a48df1022247940cc8d7903d605740f184cf1b0e37ac2cc81fb0caa071a10dc19301e21a9c35481df07de086c63285e30ad20bf2185c07f0dca1b7420680490d520c441858d3b1a62148c8538c64862301fc37286dd081a1aa46d78dad1b2a148c1f78c64861703c401f853700fe1b9436e840d062236746cf853f082235d414881ff0616365a188c0f100f21c743c286a90626148c1888c6507de37a2189c7811bcd0c4601f853f01e214dc35484110a4631941f78d7903fe0a446e0830b81b608dc1a4811102f90b5e6b18d691ac234ac17183ef0326262a032c07f0dca1b742068455042e376c6ee8d371b3237646d5841101de19ac0ef87150f7a44341488dbf046a389c887937f00ca0d246bb844923ca00fc0cc8d6680930b5c69d80491a65022e2f987a301160e34420409d8d521a9c03f86e5013a0b6c1a042f18d4e0bc423f864e85e3085c03f8d451bca36e46f78e0101e200ec00590930f4617cc22a88e500f212e438b83eb1ab9002e6a2803b00fe379417186e30dca1b743548da303be0bc42678e091c4210642568d5d12e2002c47a42f19a8a01fc6f280f108ce08ea176cdf51d6d085e10b82830d220a74349805d0c6e06cc349844b0cb101d637186dd060a08041918074843f35b430d8d64842f085c14e81c5125e087c23881c4843f0a740e282ed1a7506ce3548419095a10fa03fc289043e18f403f86930d221a9c0d9421f843e0a8c03f81c505e2) (ReplayFast.packedGroup 6 0xa3c004800b0dc61a4c34886dd0d4e1aa435590870c6e03046908603013a087a010c0210013001c37186e50dba071401581a5054e002447a84651ad9002600594e50012071201cc00b062900ae005800705364df403f86e505b60c52005c00b000e00ac0d386910d521a542a385f48017001c01581a70206198c2d881f50072002c1ed403980fe1b94003802b0536040c0fa83f505a62c9a015c6a90cc61aac01585b1007201241ed8925004200ea024c03b0056001c03f931d027a02143c58087027100ee01c81c50ac200fa01cc039038a001c37186e50dba00ec153864511e900e601585b10d52198c00386e30dca1b7401d80490072015447a83db090a180c1bb405583fe001c31e931d027a53840428747299d00e602486a90d2a00e4a7093370be9012601d8055000d00e601d802b0b621aa433180070dc61a4437286dd0d2a23d41ed84850c06153446f402b80561a4434a80390a8e012202ac19f1f59012600386a70d52031201dc0070d521aac0d2814e807300ac35480c3038900ae37186dd0bfd0086043800680171afca7040098aaa00fa003c6910d4e1aa434a80550012067401080070a9605ca003c00b000e00e402a838d0012068c0ce802106fe05fc01581f5014e177c29b803e8043008402a8009033a068c102838d06fe05fc01c800700161aa435586870b6200ac38f8d7b006f04ac5eb402b80fe103c6b281491abe47b405d402180aa00240d1838d00161a9c35486ab18ca01246b780371f4500260108681000e00ac02a800b001201fc01c840f02fe45bc38e8785004245cc6e440098056071403f800700ca0aa43258055001600e4207817f22de1c5c3b3871500c60084004803b04a608d43408dc880130c246ca8db507de19ec004807a80cb002c010829d0cfe1a0470540558016012412380b51add012634080208073008400586811a8100ae005802b1a82117c69e402b801611e42338dfc8043002c03f8de11a6e11e4010800b00fe34dc0038dbf00561aa4355814f06fe04b403f8de1081e1b8c36e86a7071a06640d18d771b32180c21281dd00fa17ac1f88b8d0f5a1e2417e90c9133d008603f86a90d56359c9b0807f1ace008401b94a480430dfc03f80391aa2359c0058de11a6e103c01087150e761aa4355871f158a2f5c0e78d99033a0e346bb8c650dfe35ea01cc07f1ace529403f8d370016378420780210e2a44340038dbf007218f415480550c7e17c41308dd0807301fc6f2829d01e636aa01bc557007d00ae03f802b0322359a015c17f048d008603f86a90d5611e403c916f007205fc010400780fe002c01b86a7000e0a4470582830dca1aa4355802b05a641bc1bf84bb0fe100860a78d66800f0a44141807f004200dc35386a90d56001c83788ef06fe0d9402484bb0d0601fc35483991acd012603f800b081e37946dc8def1afe00ec17181e90cf6384c32a82cf1c121154264823a800f0a4403f80370dca0a0c169800700571a9c0158b24800f01fc3498de50cf6384c181800680430a446a2807f004234da01bc03700d20a4403f800b00ea012401b86130dca382c700850700d60a0c0324075801601d413a8049006e184c35582911c024c24283806b23e636e401d870b0e2a1ef472e8e090caa057203ac03700d101ae283848b0389019616d8db91c4200ec3858e09233e4602024c037001601fc6f28de11a6e3774231864b038900de03f8037001619f46f040378c260084341800b0c7a37f423481c5091601fc20780370076495493e87171c0a1c8c71082bc806f0a0c6da402180161a0c6a0400b801618f40248021091900ae349813d0b160ff2010c021001618f46aa8048804301d46fc806b00ca085c0058049004200ac074808b016636c46a78037013d02ce074807f0dca0b6c35491b71bf200ac35386ab0076027c7228127094a35b204fc4550d4e189413486130e3209fc2ac837f0591022e10b800b004200ac024845500fe37746d5803b04d249f429f86131aee0d9413f407580d6019410b800b009200840158455263a18f403f86a70d5213d425c833f01d2076403a8ddd1b5600ec134853702e501d607480751b62353c26780370476189413482e505c6184c29c807b9b7636b49078db680eb00ec38587150e2e1ed43918f212966355a035c0650092115410b807f00d612b425c8db31bbe04446ac406b8016012431e8d55042e01fc37282db042e049c18a4065842e019469f8e21095a01aa015c3030055019600580490c7a3554032821700d701fc37282db0d5246dc35386ab1c8a049c2528d2a80cb34f420a84cf042e34cc03f8d37097234a479081f70e410126005863d038a01240bf806508e201ac25c80b30756386a035c47d1a750196005863d038a1aa421b85f88093002c0e286a90d560b3415293611ada11a4695402b8d260bec32d4021801618f410b80f4801701ec035802b08aa002c10b808b013e11fc02480f900ca03b4010807f0f7a443406d8075077e05ac6de40db9b4e17c46d4406588aa01fc07b87150f7a44340328dab1b62369c07280f105de0c146dd406588aa01fc03280759bba36fc6ed841101b5019622a83bf00ca370c2088e5d1cd21bac2268dc70a6e372c26b809b00ea373a07cc2170056002c035808b0522027a07bc07f10361c2c6cc40ed82161f02010c71508aa)) (q (ReplayFast.packedGroup 6 0x16243f388270dda3492024c04f00f216243f287e72176209c9de8160808f4afc2178047017a01249618023077a039c15b851501160092040c00306a9011e95f800d085e16bca448081008e0e5405e8709056e2c92023c003008d022e2d794890096220a023c5af077202042178047017a047c02c8053201e2c92023c5af085e522495f80468103001c2d7800d242a02049ab800b00f1020637085af085e522490a804b0e122562038cd190abe33fa037cfc51f3e161c7e0400d801a485403784f506fe2562037c06f085e16bc001837f023d01be217808109110036001842f06fe01c42698381242a0dfc1bc808b017a003411581e700dd022e05e837f0b5e10bca4492151212046419c808b0a5a1234244829106a612f2045c37f000610bc2d7826a80df000c21785af04d610bc2d7852108aa39dc0378053023d01be7f8803d1e061c040378ff8810b2dac3b482bb12c61e2c270407f9006071203ec4fd0b46071203dc5a9009d01d603d8af300ea1b4403e81c5001615cc5f7856100222f8a03ec075038a002c2b68bd680f7002c03ac38d00ea1b440e285790336278c09682791d0d01e65f7855d17c501d61c281c50af20e344e6406b8c820712034c575038900e61e5803921810196331866503a1013e0328d110726013c520406580ca01ac03480431a262b4c31d8b1d00c6218461a4063901e205c83c87b323c2159a027c063000605fc03a81c5009e01e40388127049e01ac5698b850c72010a03cc079009f2c746888ad30006013c0318075038a1f84689807b16ae2e1c1058265079e0e0459a407b809e018c03a81c50dea344c2f1814d18e60b0461a8055197d01d62bc80751a2101e62b88cda80eb2b4c03a806300f201a403d933500f901ee0348075000605fc03d807d8702344c9c9856317bd01ee3628381030d01e62b78075009e31941c08bd32726344a03ac00300ea158c5bf407580060e0459a8d1300c64694027800316ae29b410583cf0c9209945c3406b809e002c5f44069809e31ca031c04f18e6018c032c0031709018e0318d0915a6344c1088c351112323c096813b197e33c49e48cda80c701a4032806300062e34569804f18e2344c9c980a280d32b4c031806500d2344c027800316ae0f3c10884ed269e09945bf87ab170e41e43048649226a198c93340699a26018c0328ad3009e31cc9c983931481018e0318be880cb018c5f48d11009e002a031cad3009e31cc6848b1d000e2dac1de82111a260c9c0278769253e0aec1e383dd07be48741329077003600bc3058d0e80ab001c228404f86f20e3c6888be9163a013c32281c500aa336c2b8838d1481015601382af19e21574684404f8782000c5c2831b02d20acc743824f025a049c2d792a719e2157468486f921023952024c10501790086093824f0086203c83c88110fc61e240108b27163e32fc330868d0a1a238a010c3bd0ed20aec24883df07ba00bc90e400b8042002c62c402180060d240058aa9009231ac2ab8c6512461594502889d19060084370804b18121ddc12d85c318e5012e308802d057e0cb4146804f248500860058923009231ac2ab8c650aca281444e83570096198c01083bd15fd0086005834919062d6c18d8c090eee0084999404b8c2200b400e84170e520f12024c00b15521ad40248c6500062d6c18d85710ad204ec5028c7921d615b431f81c518fe13d42a140498b5e48540e286450092000c5ad4049a2863a1a005c00b0092012c093824f0c260d243688a19052e0c7a025c0490016184c35a86d114321b4c408800300920d245cb804b15c6002c30986b50f121e6c96290c9049e04b438f866d017a1ddc62185d903924a4a025c049164d002e0248b2700aa0d24024804b1a464c740018635001501560248cca8097012c1a482b3049e049c74386b50da620443cd804915c6256c621866d164d012e18f80498d6a0f3c22282de80771abc1e5831d00760cdc01fc7870f1241e43d688670ddd00ee357803b008a19c42b3939710460c248df84c4807721dc33c90fa80730f9487493310cce46e2015c63f08dd008631f863d004231fc304802b04c61c0c714920318d61e743d08795105202e2015d3dd09e61e4c3318370804318fc010870327ba13cc3ca867921cd00869018e9f0f4219e4414856680171ddc5cb8c8317f2310c31f867f1d3e0fc438187af0f2a4f72004c11d15c1001e34a86a90d4e1b7437286910dc6001c004800b010e00e424293090042002c0038039090a00249848087005500e600382a70016121c003800b0906002498486e30d221b9436e86a70d521a540438039004314dc2a6803f032e35cc6b688f529c2008201cc0070016021c2418009261200ae35386a911a60a3c176400b8012001c354800b00a210dc461843c8017002400386930d221a9c0058039005606d201cc0b7038900ae14786328043185c690400b8012001c34886a7052607ba004c0070536002400586a70d521aac01088308013001c153807f0dca002416d803880131a9c005802114a20024003807f0d261b94354828f0056223401d82471ace33a42ac809304fa1a0c0b383d31ade0b4c025403b800e002437186e50dba1aa435588f5013a065c6d181891afd00ae00380090dc61a4437286dd0d4e1aa43559087005623d404e8151032e3e344af402b800e) (q (ReplayFast.packedGroup 6 0x117c0e240fd88ba071207cc463038903de23381c481eb11ec0e240f388d20712078c473038903b622d81c481d713ac0e240e988b20712073c479038903962b181c481b7160c2f040c58b061772027c59d009d030e2d0804e8183128c02740bd894e013a05dc1bb009d02e6254804e816706f402740af8a3a013a055c51f009d02962d3804e8137145c027408f81fa0712045c34503f1021e9a2826c80f3106c05c40758b5e2312039c53f1f15019629c853d25c9018e0ed81c48087121c032403b9fbe21ec7e4861b19f900e6246828a8057022c5c64017a4f60e22004c3bd0096026c05684b50066005c08d80ae800b0024002402780123322010c0090af500460048580801715fc004c0110012000c013800d014a07140058021011e0fe44d24021804e002400680210389002e005800315d2093c0048027014a010c40887890676002c015813106fe26ea015c00b14bd009e0058b0e8023002c0048011005500860058573163d00460138043102e1ecc0058b2715fe02ac57c400b800600ec008800b00860a1c408400b804e00ec0058bcc8023004400485a700c6183c013803b00720024368810d0016000c010807880c7013c013803b024e00e415d83bd00121b44086800b04ba1fec24883c70c120944660855d203e3402008c039077a009c3688010807300e401d812704ba095400480030b564c7424a8947109e47bc08d929e807300e401d8009004e1b440868062807700ec004800d014a05c4031c9a5038900ee004837f014900de288804e804f0de4013800900570294587402780120de41c68075004e0abc4ac400981660bdc1c6802b017a002c05d80b300060dfc03a8bbb0b5a00dc043856917de002431e803b04a2123c5d38609091a25442ed807280131abc05d80b322b243ac0048062817b002c1bf8bf880730dfc03a402b871a00ac0058bd680573194675802b16060c9c05e402b827a33ac05d80b30fa600ac01c866319ce101461440bd99d602ec1e3928b160502ee5898b0f0da20d04221856d038a088c00584be816702cc0018ae8816723c418f80b300060e342b889cc8167000c0058b5b1672010c1ac80628157457433a8926814b003403a40a1899a013a00bc5af2912005a04fc59b009d02463f9804e811f4c74139889c810b0d2453b893080cb11dc0e2400986320022008c6fb012500261e380a0800b004405e8009000a0192004c00919fe34640028c411a4a06e4570400986fe00145fb81a9009e145c0048d21000a31046928cc90cca100c0484009800a31046928bf707a202f418e85172252126c99b40058012001452880111a3215ac6748b25004e01a2008c005000602145ca4005800a0e346404009964a000c5ca8cff000a32041bc8bf7063602ac00482af19d215641c68a508013013c15d8d250d72346400486630cba124c946860511310026286874325d6208c0d587e302be12aa002c0bd164a0014004808f05762b84008804f07da349468c867705fa132c4838bf703562d92002cd250022013c0028cc8811f3104008804f07da34940478ae105fa1f12047cc4100220fb469280c31649004605583ed1a4a310416e801119fe023c68c82fd1111023e35c8ae100062e543b888290de216c404f83470356023a04fcae1172a1dc4414831d0a1214443478ce9292e1e1c89d830c80230044592408f8182189c88e8ce8802334941f68c4105ba02f41f680090c4e323c0d590fd05f900261f68ae1025a04ec674809f1a32004495b85ab009e023c004409f95c2027c09d83b519d1027e5708211009e027c62081ad0f6e349204fcae1027633a40988a51025a26241de8117199102165288ae1010a16ac04f804f014a3104592808f816632040478cc8814b013c0989157035a52443c3878d0416430c3aa8c81014a33fc4e290ce813f02145288ae1026234940558c4122ae1e1c3c482070f5a2fdc2298734810b29445708131010a34942d280ab1882455c3c487ad08a6320404f8b2481572c9411c8cc8810b2944027808518822c9466483d91902023e0028d24810b33a457087bf075a0814640808f0df205b2032cc41063a294468c8cc915c221b41068131009e0cdc2d484a30f1a1d540e98575035607148b8800d0b8900161f68583018631041de8989057601942df80bb000a0c1c16983fb049e0974055883302ca1fec0578129024206dc5fb83dd035609b404289d125d61a642a88cfe81770f1c1e7876917ed001615d898907e24e5c3d686890d761ae492c8789066a2fdc67f80bb000a093c193876901fe2282061c397009e2b8408e8c810796004467481ad017a030609d8626817b000c5ca40bb800a1da41fd80ab114502e62948592816f168c24481c4816b24f40e24007800e181a059c00704dd029e00387c68147001c94a409f800e42a204ec0072319024e00386e8801b000c006408b8c4e30e2038c3e30492082410189430b66408a006c00d072600342d7842f04d6011a024c6c106d5011e326848c801b48540758047001a2562023d21501d600340388a50801b022c00680eb085e02f40a2804904ae124c02385af0a5a142409692bf009e48541b685890fca42ec905408b817a051c57480498b5e10bca44870901d6485400692bf085e02f40a385af0a5a1a7c284812d0572105c32f866309260db40278049047e) (ReplayFast.packedGroup 6 0x3dc7ac413d827a2b120adc13d1501054609e89a0826703a4115412b81d2495a086c0e9105e204a05ec0050726273404680aa816704cc2ac8a6a815704f45344077803200dc0958118802301dc9748010805f00bc05980ab0f92212c05e810c81e34e9c0024069811a01a467040e381c2034407184dd01e1053631e80a700fd05260a48a3d0ab629320a4c0e500d233ea0a3c0e9107a07d406d4145800a1bd446d41438de619cc2f6413d800a04f41c08bd6827b04f40028393145904f60748c6519d64e4c478413987020012076c2c50eb603b410c821c81fb0b143ad80fd275904c63268004823f421c083849c822f08945c640f1901a027a074c38f0009037e1de824c80eb01d4a238a4c80eb16f403a407b80f6030a056c0ad01d203c475340ad9d4a03dc81d409d800a0e3c126403980324be49fc852e8033001436f80190db61a6c2d78039161d01d62db8a3480bb3fec29c9004803300143268018809b192400240198fbe00642d585af09fa015a00cc5270032013201cc01900720136002852b0b5616bc013838f072608ac026864d054e0274173404d800a16ac1c983810a5616bc013804d210e00141c7822b068605ec173404d808e123c03f40479c460a6c40340398a5a14c445c804d008e015c01c8e23100d015e15380b6809b08cc023839f05420a8c01c404785360a7401c4019800a00642198531009a011a00cc88b0b56007400c801b00ea015c298804d0159015e44585ab003a006400d807509fa222c02e8057073e0144151807e81b3418407b8ec681771b5c00240ad80b601f204ec0050b5e10eca66817900061b1c1af809c80b330e45c68acd101633ea029c005071e16ac37a80bb077a0f0c04794af0bfe16c413380d9026202b406f8535023e4b0c096805900a6142434d8f6b05460b5415581170702039435e4117939a27dc0f883d7135e0f2c4ce40df800a1bd42d5838f0176023c2ff94af01b212b406f869f2746192412c40df800a16ac1c7808f295e12b437a85ff0786099c098811701be10241de813921664c6a09cc0051caa0f0c09685ab071e023ca5780a70cd212b437a85ff04ce04c408b81ff015a0ef409c8f6b05460e0416a82ab027a070c02f413d801e07c209cc0050cd207fc36386d7048a003c10a4131806e030c40a88b881b3001405d83c30b560e3c04780b9006e17ea047c3bd011e0a7ca1c40bb800a16ac8a840b9800a1bd4a57932f022d02c635c86f10b6216f404840af814a00dc138409f806e027a056d4e7022d02a605780c3015600ca043c0f71fed007e73a80ff1ce1005e15d85c1065a0cbc41d82d109c60ef41d9931d002e021c05d801f015a0b0a00fc0b1003e0362043c2bb0b820cbc41d82d109c60ef41d980871cc6423406088d8802f0aec2e0832f077a0ecc05482d080130aec98e83bd02621a84197865f02720ecc00b8009015303340548e6301721f2a00bc2bb0d42196c211818307f60a0400b908c82730aec09886a10cb6108c32f942d23c600240c183fb0502005e14c8ab08013002400b413185760ef40ab928b14e6033c96e830511b20fec32e800989420022091c18d024605d2013c027000904ae9aa852c824f38fc7af80f31eb1009e1c98127254e1b7ca0186c5004e062a093c3930d8a009c1b741219ffe3ff42c38fa6804f000c1c08026813b02743e74027824216bc0134121a54e4904749827a822f17fc20480da815f02bc05c80c281f3046c73140f59d96225473340c5818a3fdc80080f31ce9031606280f9020a39e2062ce7101ea3fea05fc5ab0a6a180c2ff90871eca0612053c117007e253c0028393014e001401f91cf0dbe14bc08b86c308564c74304820f017d029e09084dd022e18f4002803f0d863dac98e86db073a13f440a86df0bbe031421691bb0a1e10040538154824318f4002803f0d863dac090838f14e104860908005024e04a61c98004824f0e3c31e8005007e1b0c7b589848243001481c8121000a04a4048890d024d04a61c99086824f049c09480f31fea161c7d241299cb6161c73941218c7a001401f86c31ed613f41ce81170242398c016811b0679049e73b80f31ff1048631e8005007e1b0c7b5839d0e262054a35809e814f02cc05341178c7a001401f86c31ed610cc21a84fc813f029404f403f807e04840da4049a85a2954282403f807e012400683811799012601f806b07022fd201fc049022e01ac27e8d1700d6000c5c9838f1a4631fc35d83cf007e432409693c90ab633f208bc049022d04760968119806e02942974117871e00343118c59001a331c006863d11ca1f641a48343071e0fa418d8ccb0cca0f3c279826302dd012608c8481023a012400686228093048431e840b025a0e3c37a85ab025223a431e838f0dea200483c804906a2415463585b10b7a0e4c08b8e2480931e4418d83490c7a102c98c838f1a020e4c52981270c2a0122094cc7f0efe348a093c15b06361e444cd8049022e186c12f411d823204741c08121801a009a08ec00d179904660da8393036a0e3c31e91a50006102c7b586c70d5a01ac67e8119023a039452b411d825a04744e689e521920f3c01f411d81ca33f208cc0e5140d045e2f9810b00c20242088c4db01b1043637383a9018501de22a807680431154010401188aa0042084c4570389041623081c481ff)))) (q (q (ReplayFast.packedGroup 6 0xa740f88007055612e416a89ba80e7009c0ec9045263201ca047c16f000a18ac961869b032204c4043c5ef015900ce2f9806502b100ae0b7802b0066010e09581d90086023c03d4033805605bc0138065006603fc0ac8031119201460d38a8680670064013852d006e232c0ac402b80760e4401d8c3902de14841999437006600ac0288087035a06bc0d88d1b0b7a02c47f3904b10461e241208095008a063c09f82f4810f3ecca5b85bd0a7614f43ce90bf17e5014601392cf02b100ae01d8091023206ac096802a80770014a4e4033804e232c2d883331a361ae437888230f12047404a4005831600140068cc1027201440b7803b000a04a401980f1004e00e4006818d010e288c02f855f054205d41098a251fd1021e09c8005001a0214028c05105420a6c002800d14cd018e0ef82b080a300ec002818d091d00ee0028033085610cc09480f1004e04e401c8003001a1b8436f818d031606241a18f5b11ca421c0538167048a00ec00793cb0f921fec389824b0a5e00fe08d89468077056482788191fd100ae2f2802a80671b7c0948003000a0634135848c804700ec7ec40058dbe062c094803326fa047c019812926fa03241478027027200e40c6818b0312010c5438051019e03440db88c9000a1cf4432816b005200fc37086df004613043e187c8807f06340948033150e001406480510e7a000c36f85fa806700cc0c58129010e06340ef80c4806700fc0948087031a062c0c4860d0066077c031403383161b7c27e93270046009c1ce946b031a10d405384ad0066213c04f811b01e900fe0138139025200e4043818d031601fc02484fd051600fc25684b9048a07b410a40878252021a0b0c129004e28da0a3c31b1046209441487890f2a1ecc19b94a9255104ae09882a70061044609c813125e1040e2b5811681ff04a4078c08f0265030e0958cc4811f018400c852f0d3604c40dd40618346030c240810300c2023c04881f502c1030e03d800d0856068c061813126da042c0e280610121030e03d842b001a030c08880f0818701ec006842b034604c49b680c30d32076c09383d2818706ec0fb407b80b6000c03d81a322e901ee07f8529003201ec06080c280f701ec0d1808f804e04cc0a381d080f703fc0d080270a52068c00c810b095a029c0e2806100f603d40c68093011e2c6407289ba81ff000c29481a3003217ea07ac0f501ee03fa093c04d024d05ae0bc9208825716dc4fe4127825205e40c88087831604ca00fc01f010d048e053848c821b05d40f781c30ef903fe82e90650b0e3eea07dc1fd024605ba075c3bd033903a65ec81371675039e0a7813302de072c9b081df1e6503764928195079e078410081cd02e5020e00c852e80e3062c2ff40658032009c24b404b836e04aa014c16f005100c601880e701fe3a9a018cea901ee4102016c10d1042049a002c0050172041c018874d0085001605c8003000a020c08c4029849207240f380652045007607582d8800b034405c8107040a00640de80cd004e1dac067802d000a0a9c0d2829b02ee03a409c828f06c619bc038400581a200c405c8107003203748fa80fb098208140de80cd004e1dac016801d0ee61a6c0b581a90dc2012c01482430caa4e2c0028177027201c2002c005033e01c2014c01d005105ae15380b88107020c1aa40dd8172041c1538042805300a401680dd01d2033c4e841538316392205cc0b9019e03a4080c01d005200b406e82bf13a103f6094814a817304e40188205003a03f40138019020210ec03b80b7017213f2080c0cd040a03f40138129005a05f400c8003019e05ac068810106aa04640c2876b001e056451b410189f206f207ecd89016e040406680cf02d602b40018205005a00740df815301fa075a042c08503c62f3a00fc0e7003d036606c80e701fe3afa103c5b30b7a346a102c10b01a208140138003019a081c0e8822101b60d5408c4207825204ca102c10b0206362405b420382f20642074c179009a1832043c0871ce9037e07480de811f03a4047404981d20122100c0e90d4500260748008824703a4091408581d20212038c0e900e107ee0748634800b0e0c00241c181d207020fcca33000907de07493f683e703a42ca41ef81d2207a0f6c0e91299055e074815683d703a418b41e981d229520f3c0e9041107960748a8483c703a453b41e181d20bca0efc0e91309076e074883c80c303a403041d9881600120ebc0e90735074ea01800483a3151400241cf81d20a7a0e5c0e90eed07260748942801f03a400741c781d22b720e2c0e90e61070e07489fe837b52bc00241bb9ed600120dcd1a5000906de074942c836b508c00241b38fc200120d4d3a30009067607492bc83374544002419981d247b20cbd1cf0009064e85b800483231b6c002418d8db200120c5c6f50009062636a8004830f1b1c002417b8d8a00120bcc6c3000905d60748c6a82e703a4632417181d229920b7c0e907c505b60748c7882d703a41f0416781d20fa20b0c0e9044d05760748a04824f03a45b0406b800a0e4c0b38f4b02ba3d7c093828f05363d1479f823502c24df4000816900d60efa0b0c16702c23d2a0aec0050c9a0a9c0ae8e3e82d3010477e4127800a38fc093864d02b9059e15182a1024d0586002864d0cfe3d7a093c48f024d057e074890282bb) (ReplayFast.packedGroup 6 0xeda004c00d002200ec27d800b0376061c0c98007001207aa009c011001a00ec00792c30252421c00581bb0d3a061c0c981d90b5601c40038003251a099c1aa808b05520444190400d801e007c00681a501050036009800d003e006c15080188037003c2f78107210e20b427f4019803e003414d937d000e001400c809d073e028a00cc01f001a0a6c9be8011003600747e18fdb1fee3c041478018803b003400881050d063f6200dc01f001a0a6c9be80130022002c8008ffb1fbe3f1c78281091fe62a1c14780cf1fa20ab4337900680333f3c170823502d24ae2009c00d003e0044007800b000e0e5c013852101a203840948089150e526c9be801b006a058c05081771cc603b427e801d016a01ac7de8f9d2002060408a400d8016007c00c800f0a5e0a84009888b001a001c0d28021000645d401380d7029600bc465800503221a749c3828f030e4c64008806309c6077c01181210d06017458c4021801a0064007852f003e002c14d82a1034a004c0088063001e0064296842b0a5e222c003866f079a0354181836310963a4401f400d801e0064296800b000a06440c381e9001a009c0e0852f1116007c0d2800322ea024447e869907a5007e09480270006007c0078019111614bc46591750032008400f800f001614b403f814d005203d2010c00b091e003c00c852f003e008407080f9001600140c8818703d2038434e800f003214b400380eb076e057c34581108043007c00780190a5a2434002800b03221a6400682ff0a05007e007800b000e029400f8091013e008400687c3091e23940804021803e027c052800f004200942968029895a4daa012c00f102a14ca010c00b00fd007e005801f01c601fc005848e803f00440058007004e007c1de88c90bbe07fc0108025091e048c12281291375009600584ff00fd00860038011001600341ce812901be031200fc0a5000a024a008c00f003214b429780ff00f5003e00580050351002e09880030272002c06a80d30132025c0948019000e059c1db81410ef5002e15380030252002c00780110042007c08d91751cc6016c1ce80b680430ebc03e401f802204a40078133054e0064003800501460084012890d013a007a012c0270252003c09c82a7016e0124056802902ea05241e78be280430064005812900060d54010851500f200942614021801e009c0948011000a006400380a306ae00841d28139054e2c64039802981ca156c0f94021801e009c0948011000a006400380a30a5a0084099813900720a7415182a70052007c037866902662c642cb85411e421c843bc92d31ed214f47ea4029801e04a40ef4021804e232a008c003001604a40928355003200dc03b888b22ea0304054400f854e009c09480531376009c0728b1880170a9c00c8027023214d4297800b019a034405c81d5001e036c0a9400f823203440668027054e1dac27e80c301b1002e00c852f0d3e14d4026802702520a9c002800b00a607942e3800f039e1f6432c400f8252001405f89ba8017009c094813900720a9c09981850032001c00280a31375001e09c8129000e002c2f181328017003c0088021000e04a4005855f02b9002e01080070abe001c00580270bc6232c08c8021025204b44fb8003026a1e1c3c490790f5a0be40e383f28043003c01380070bc6002c4658119263200140cb800d02de05d40f38cfd004204a450f402180be084c057828f1fd23f8c30d8fca8017003c003816f001604c4010400b80160064003802703ce16cc01b8091013e1f0c09480810231002e007800702de009c005817f007200a42f2801300bd00a60078011801a0212005c00f000e05bc00580190bc6009c29085e51fce004c75580ef004211fc29a903d263200f406480108043179400c80050322031c34d80a70a59004e00c8005090a1204a178190801f001c2f18005004e006400981910d3605e42979319001e01fc0d2828f2936033c06888c90cde00a2007c0050026064400c869b0a5a001c2f1816f004e02c4053800f018d004e01380070bc605bc00980210056232c2f2808f006204a40138039210e061451b40318026001c2f1802102de009c01588cb0bca023c98c82a700be232c0018031025e01d40868fe68063016c07e402b8032001c2f1816f004e00dc08c82a7006202c4048809f23ce0552010c007004e003a009c00702de009c15380ad001f156c0f340078396001a005c129001d001e0b7802b0026001c01085210b560194021810b0be600cc29a80510ffe002c3ed873b00ae03dc8218f870dfe3d3a02bceab1c9a1bfc71b403380f6021a003c01302de00cc0108057010e17bc05380071d5a03dc82240578b56076404a8534806700ec010c027005605d4001805902c1004e013802b001a004c010803b1971008600c800501fe14b434d80570321004e015816f0262006400280270a42064434d852f0a5a4c6403080a70902004c7c58ead1fd2008407781dd0fb6004439d94ac805705bc0028027005600cc05d801901924c6429a852f08fe06a2064c00d004e3d6c0ac40bb811e00aa058c4dd28d6479c2eb408f804e00cc0b781290072139c0ac40739196081c75580f7208500ce0b78033011e029c0398007012b16ac0388e550d3e0464486804d04b1001e013847f000602ec0b7812d263217bc02f81290546)) (q (ReplayFast.packedGroup 5 0x14675800502e604e40948a2d17ae0f3c0a383508017001405e800982620002003c3cf0cca21447e68067046a208c41287890f2a1fe486492a9008a044c12980150eca111c17440018252000400180090272001c4e6813b14a605744f1933b058e29240dc8a36801326a4000c00302720014000817f124a00040c780050002002c09b8173001e002400681b904ca0fcc3d78795028a001409b817301d2254c67e4009800a003c0bf800b000204dc0b98013022e436410987ab0f6241e43fb81430b6216dc004801080270014007817f0016000409b8173036600640a382852269003e002817f01ba0002005c0050002002c0dc81030155002e0008005016602aa000c00b000604e4009816f005a00040028b8d02fe053c0998f33042608340b84001800a04e4001800b002600b40b7817f029e3d4c5b78001051e006c71b4001800a003c09c801302de000c005802d02fe053c5b7801d002e0aa400082b5039e0b540da937c803b0a6c71b8f53003701b40798f4e8003001409c80030016004c016817f001e053c0b78f41002e3d1c79e82a9046a006c00e800105964df40d98a110375007602080ca803707e4023819a802f001409c80030016004c016816f001e05fc150830f05120a5400b818b029e3cf471b8f531e823c4c3b28767221a1c5c448872b1eaa01ac10187d8802f000c09c801302fe00140734013800a003c001813902fe0ef415d801305420c3c14a815703061a8419789d12802049c00b80fb0309004e00782bb077a04e41fd801303f223640db80168027003c42c829b000604e400983fb05760ef498e8139002e06dc0f488d903f6478a009c005077a05fc41d80fb0096053c0c24011800a157c668400f8006002c574400d800a01a2005c00b002206e40ba80050ab205ca005c00b0026003c00d800d027215645f0400d801a006c009800b02721564578400d8316004c006800b003a007c02a81391795007e09c8ba3021e2a0a00ec5590037002c09c8019800a056a009c1b90023003c005813917dd003e0058005027215ac0ad400d800a002c00681b902722f742b58bf2801b0014005800d02722f72006c559001604e45f340098136074c36f80088017001400581730ab215ac0ba81b902d9002e86487870f121e443d6800b001a15642b58d1b03723402006d0c90f0e1e443c487ad00160014675400ba5520f3c118400982f61cb4027400782a20016002800b0406001c008800d0076003c961800b0b56064c0028409095a0f4a003c00d001e04a400380030b5617ea003c129001600340dd869d030e16ac0028011081201c40038009002606641e6800304ce) (q (ReplayFast.packedGroup 1 0x40268005027a001c094808d149d001e00081310016003404680070252294a003c131001a023431e8139025219940ae81ed13c609940038164801b) (ReplayFast.packedGroup 0 0x90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34559 : (runProg 6 (evenMask 217) (s34559,get4 s34559 0) p34559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7481,(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z4830,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1643 92),(R Z5510 u38 38),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2505 u108 108),(R Z6646 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4095 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z997 84),(R Z4956 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R (R Z5641 u50 50) u114 114),Z1857,Z1857⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6800,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4391,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5245 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R (R (R Z5806 u50 50) u114 114) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,Z6941,Z3319,Z3319⟩⟩,⟨⟨Z547,(R (R Z4674 u50 50) u114 114),Z547,Z547⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5384 u50 50) u114 114),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u44 Z2266 44),Z6234,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3546,(R Z7241 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7616 u99 99),(R u65 Z25 65)⟩,⟨Z802,(R Z4852 u38 38),Z802,Z802⟩,⟨(R Z1706 u99 99),(R Z5540 u38 38),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2635,Z6723,Z2635,Z2635⟩⟩,⟨⟨(R Z269 u38 38),(R Z4218 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4979 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u117 Z1903 117),(R (R Z5681 u50 50) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4447 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5296 u22 22),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R (R Z5855 u50 50) u114 114),Z2136,Z2136⟩,⟨Z3372,(R Z7046 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z583,(R Z4741 u78 78),Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),Z5421,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z6326,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3596,Z7298,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R Z7777 u99 99),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4877 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1764 u114 114),(R (R Z5575 u50 50) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2672 56),Z6745,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4283,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R Z5013 u78 78),Z1070,Z1070⟩,⟨(R Z1974 u118 118),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3034 57),(R Z6867 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z470,(R Z4527 u38 38),Z470,Z470⟩,⟨(R u92 Z1317 92),Z5327,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),Z4785,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),(R Z5442 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,Z6414,Z2417,Z2417⟩,⟨Z3645,Z7405,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4054 u22 22) u78 78),(R Z7824 u99 99),Z88⟩,⟨(R Z915 u114 114),(R (R Z4935 u22 22) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1824,Z5609,Z1824,Z1824⟩,⟨(R (R u117 Z2771 117) u125 125),Z6771,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4331,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z5768 u50 50) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z6895,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z515,Z4594,Z515,Z515⟩,⟨(R u92 Z1372 92),(R Z5351 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u44 Z2250 44),Z6110,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3473,Z7166,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z714 7),Z4806,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,Z5474,Z1600,Z1600⟩,⟨(R Z2453 u127 127),Z6514,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3733,Z7443,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7494 u99 99),(R u1 Z12 1)⟩,⟨Z769,Z4836,Z769,Z769⟩,⟨(R u92 Z1650 92),(R (R Z5515 u50 50) u114 114),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z189,(R Z4102 u78 78),Z189,Z189⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z4960 u50 50) u78 78) u114 114),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5657 u38 38) u50 50) u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),Z6809,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4418 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1191 56),(R Z5253 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,(R (R Z5817 u50 50) u114 114),Z2083,Z2083⟩,⟨Z3323,(R Z6964 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4688 u50 50) u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5395,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6262,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,Z7658,(R u65 Z29 65)⟩,⟨(R Z806 u78 78),Z4860,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5545 u50 50) u114 114),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2646,Z6729,Z2646,Z2646⟩⟩,⟨⟨Z285,(R Z4246 u22 22),Z285,Z285⟩,⟨(R u84 Z1019 84),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u117 Z1914 117),(R (R Z5693 u50 50) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6851,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4467 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5306 u22 22) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4745 u50 50) u78 78) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1481,Z5426,Z1481,Z1481⟩,⟨(R u126 Z2382 126),Z6354,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z7305,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4007 u38 38),Z7785,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z4883 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z5588,Z1782,Z1782⟩,⟨(R u84 Z2701 84),Z6750,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4294,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5019 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z6876,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z486,(R (R Z4550 u38 38) u127 127),Z486,Z486⟩,⟨Z1341,Z5333,Z1341,Z1341⟩,⟨(R (R Z2237 u99 99) u108 108),Z6030,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3443,(R Z7121 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z653,Z4791,Z653,Z653⟩,⟨Z1554,(R Z5453 u127 127),Z1554,Z1554⟩,⟨Z2428,Z6430,Z2428,Z2428⟩,⟨Z3661,Z7412,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u78 78),Z7852,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z4942 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,(R Z5616 u127 127),Z1828,Z1828⟩,⟨(R Z2851 u53 53),Z6779,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4346 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),(R (R Z5777 u50 50) u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6900,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z523,(R Z4618 u127 127),Z523,Z523⟩,⟨(R u92 Z1377 92),(R (R Z5357 u50 50) u114 114),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u44 Z2254 44),Z6134,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3491,Z7190,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R Z4812 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),(R (R Z5482 u50 50) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6574 u99 99),Z2463,Z2463⟩,⟨Z3741,Z7459,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7550 u99 99),(R u1 Z16 1)⟩,⟨Z774,Z4841,Z774,Z774⟩,⟨(R u1 Z1663 1),Z5522,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6706,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4190 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4967 u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1870 u108 108),(R (R Z5666 u50 50) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4427 u38 38),Z387,Z387⟩,⟨(R u84 Z1219 84),(R Z5268 u22 22),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),(R (R Z5826 u50 50) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z7007,Z3339,Z3339⟩⟩,⟨⟨(R u44 Z561 44),Z4702,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u92 Z1439 92),(R Z5402 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2321 u61 61),Z6286,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3572,(R Z7272 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,Z7703,(R u65 Z33 65)⟩,⟨(R Z810 u78 78),Z4866,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1751,Z5557,Z1751,Z1751⟩,⟨(R Z2660 u99 99),Z6734,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R Z295 u78 78),Z4255,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1050,(R Z4993 u78 78),Z1050,Z1050⟩,⟨Z1954,(R Z5707 u127 127),Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6857,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z452,(R (R Z4490 u50 50) u114 114),Z452,Z452⟩,⟨Z1282,(R Z5316 u38 38),Z1282,Z1282⟩,⟨(R Z2186 u108 108),Z5970,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3388,Z7066,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4771 u22 22),Z618,Z618⟩,⟨(R Z1496 u125 125),(R Z5432 u38 38),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,(R Z6374 u99 99),Z2401,Z2401⟩,⟨Z3618,Z7362,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,Z7796,(R u65 Z65 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4892 u50 50) u114 114),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1790,(R Z5597 u127 127),Z1790,Z1790⟩,⟨(R u117 Z2757 117),(R Z6757 u99 99),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4311 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5027 u78 78),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5755 u50 50) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6886,Z3071,Z3071⟩⟩,⟨⟨Z490,Z4562,Z490,Z490⟩,⟨Z1361,Z5340,Z1361,Z1361⟩,⟨(R Z2241 u99 99),Z6058,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩,⟨⟨(R Z673 u30 30),Z4797,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1566,Z5464,Z1566,Z1566⟩,⟨Z2434,Z6450,Z2434,Z2434⟩,⟨Z3689,Z7421,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4067 u78 78),Z141,Z141⟩,⟨(R u84 Z944 84),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 Z1832 44),Z5625,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6786 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4366 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5213 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R (R Z5790 u50 50) u114 114),Z2058,Z2058⟩,⟨(R (R Z3234 u61 61) u64 64),Z6924,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R Z4646 u127 127),Z535,Z535⟩,⟨Z1386,(R Z5371 u38 38),Z1386,Z1386⟩,⟨(R u44 Z2258 44),Z6162,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3501,Z7199,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),Z4816,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6598,Z2488,Z2488⟩,⟨Z3757,Z7465,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7604,(R u65 Z20 65)⟩,⟨Z782,Z4847,Z782,Z782⟩,⟨(R u65 Z1692 65),Z5530,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6715,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4202 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4972 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1897 u53 53),(R (R Z5674 u50 50) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2955 121),Z6830,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4435,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5279 u22 22) u50 50) u114 114),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R (R Z5841 u50 50) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7020 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u92 Z575 92),(R Z4736 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1461,(R Z5417 u127 127),Z1461,Z1461⟩,⟨Z2336,Z6306,Z2336,Z2336⟩,⟨Z3589,(R Z7277 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u22 22),(R Z7716 u99 99),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4871,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R (R Z5566 u50 50) u114 114),Z1760,Z1760⟩,⟨(R Z2664 u99 99),Z6740,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),Z4274,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),(R (R Z5001 u78 78) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5718 u38 38),Z1963,Z1963⟩,⟨(R u57 Z3030 57),Z6862,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z458,(R Z4511 u127 127),Z458,Z458⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5321 u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2194 44),Z5994,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩,⟨⟨Z638,(R Z4777 u22 22),Z638,Z638⟩,⟨(R u126 Z1530 126),Z5436,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,⟨Z3633,(R Z7378 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,Z7810,(R u65 Z69 65)⟩,⟨Z895,(R Z4903 u127 127),Z895,Z895⟩,⟨(R u44 Z1820 44),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6762,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4322,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5036 u50 50) u78 78) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u92 Z3115 92),Z6890,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨(R Z1365 u28 28),Z5345,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2246 44),Z6078,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3469,(R Z7153 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z705,Z4801,Z705,Z705⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,⟨Z2449,Z6498,Z2449,Z2449⟩,⟨Z3713,(R Z7437 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4083 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R Z4952 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1836 44),(R (R Z5632 u50 50) u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2885 56),Z6791,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4382,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5800,Z2071,Z2071⟩,⟨(R u126 Z3306 126),Z6930,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z543,Z4654,Z543,Z543⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5377,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u44 Z2262 44),Z6198,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3517,Z7218,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),Z4824,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1633 92),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2500,Z6626,Z2500,Z2500⟩,⟨Z3763,(R Z7471 u99 99),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7482,(R u1 Z5 1)⟩,⟨Z754,Z4831,Z754,Z754⟩,⟨(R u92 Z1644 92),Z5511,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2506 u108 108),(R Z6650 u99 99),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4098 u50 50) u78 78) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4957 u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1860,(R (R (R Z5642 u50 50) u114 114) u127 127),Z1860,Z1860⟩,⟨(R u56 Z2897 56),Z6804,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4398 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z5246 u22 22) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z5809,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3320,Z6943,Z3320,Z3320⟩⟩,⟨⟨Z548,(R (R Z4675 u50 50) u114 114),Z548,Z548⟩,⟨(R u92 Z1430 92),Z5390,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3547,Z7245,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,Z7630,(R u65 Z26 65)⟩,⟨Z803,(R (R (R Z4853 u38 38) u50 50) u114 114),Z803,Z803⟩,⟨Z1712,(R (R Z5541 u38 38) u127 127),Z1712,Z1712⟩,⟨Z2640,(R Z6724 u99 99),Z2640,Z2640⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4230 u22 22) u50 50) u114 114),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2963 121),Z6837,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4448 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2151 44),(R (R (R Z5856 u50 50) u114 114) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩,⟨⟨(R u92 Z584 92),(R Z4742 u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1473 u61 61),Z5422,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2347 u125 125),Z6342,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3606,Z7299,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3999,(R Z7779 u99 99),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4878,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R (R (R Z5576 u50 50) u114 114) u127 127),Z1771,Z1771⟩,⟨Z2674,Z6746,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z315 7),Z4286,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1104,(R Z5014 u78 78),Z1104,Z1104⟩,⟨(R Z1975 u118 118),(R Z5736 u38 38),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),Z6869,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z476,(R (R (R Z4530 u38 38) u50 50) u114 114),Z476,Z476⟩,⟨(R u92 Z1326 92),Z5328,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2228,Z6018,Z2228,Z2228⟩,⟨Z3428,(R Z7100 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z649 u78 78),Z4786,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1544 126),Z5446,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3647,Z7406,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4055 u22 22) u78 78),(R Z7825 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4937 u78 78),Z917,Z917⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨Z2825,(R Z6772 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4334,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),Z6896,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z518,(R (R Z4598 u50 50) u114 114),Z518,Z518⟩,⟨(R u92 Z1373 92),Z5353,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u44 Z2251 44),Z6114,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3475,Z7179,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4807 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u127 127),(R (R Z5475 u50 50) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6522,Z2454,Z2454⟩,⟨Z3735,(R Z7454 u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R Z7532 u99 99),(R u1 Z13 1)⟩,⟨Z770,(R Z4837 u127 127),Z770,Z770⟩,⟨(R u92 Z1651 92),Z5516,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u121 Z2547 121),Z6682,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,(R Z4114 u78 78),Z194,Z194⟩,⟨(R u84 Z1002 84),(R Z4964 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1867 u99 99),(R Z5661 u38 38),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4419 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1202 56),(R Z5256 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z6975 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4690 u50 50) u114 114) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u92 Z1436 92),(R Z5396 u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6266 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z7263,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3907 u22 22),(R Z7668 u99 99),(R u65 Z30 65)⟩,⟨(R Z807 u78 78),Z4861,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1740,Z5549,Z1740,Z1740⟩,⟨Z2648,Z6731,Z2648,Z2648⟩⟩,⟨⟨Z289,(R (R Z4250 u22 22) u127 127),Z289,Z289⟩,⟨Z1023,(R Z4989 u78 78),Z1023,Z1023⟩,⟨Z1919,(R (R Z5696 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6853,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z4474,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5313,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z3384,(R Z7061 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4746 u78 78),Z599,Z599⟩,⟨Z1485,Z5429,Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z6358,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,(R Z7313 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,Z7788,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨(R u84 Z2702 84),Z6753,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z319 71),Z4305,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R (R Z5020 u78 78) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6881,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4551 u38 38) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1355,(R (R Z5334 u50 50) u114 114),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6038,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,Z7123,Z3445,Z3445⟩⟩,⟨⟨Z654,Z4792,Z654,Z654⟩,⟨Z1557,(R Z5455 u38 38),Z1557,Z1557⟩,⟨Z2429,Z6438,Z2429,Z2429⟩,⟨Z3663,Z7414,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4061 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R Z4943 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1829 44),(R (R Z5619 u50 50) u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u117 Z2863 117),Z6782,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4347 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5206 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5778 u50 50) u114 114) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3231,Z6902,Z3231,Z3231⟩⟩,⟨⟨Z525,(R Z4619 u127 127),Z525,Z525⟩,⟨Z1378,Z5361,Z1378,Z1378⟩,⟨(R u44 Z2255 44),Z6138,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3495,Z7191,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),Z4813,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),Z5486,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u44 Z2472 44),Z6578,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3750,Z7460,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7598 u99 99),(R u1 Z17 1)⟩,⟨Z777,Z4842,Z777,Z777⟩,⟨(R u1 Z1666 1),Z5524,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6710,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z4968 u38 38) u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6816,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R (R (R Z5827 u50 50) u114 114) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R Z7016 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u44 Z564 44),(R Z4730 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5403 u50 50) u114 114),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2323,Z6290,Z2323,Z2323⟩,⟨Z3574,(R Z7273 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u78 78),(R Z7705 u99 99),(R u65 Z34 65)⟩,⟨Z811,(R Z4867 u127 127),Z811,Z811⟩,⟨Z1753,(R Z5558 u127 127),Z1753,Z1753⟩,⟨Z2661,Z6735,Z2661,Z2661⟩⟩,⟨⟨Z296,Z4259,Z296,Z296⟩,⟨Z1051,(R Z4995 u78 78),Z1051,Z1051⟩,⟨Z1955,(R Z5710 u38 38),Z1955,Z1955⟩,⟨(R u57 Z3021 57),Z6858,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,(R (R Z4492 u50 50) u114 114),Z453,Z453⟩,⟨Z1288,Z5317,Z1288,Z1288⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨Z3390,Z7073,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z4772 u22 22),Z620,Z620⟩,⟨(R Z1497 u125 125),Z5433,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z6378,Z2402,Z2402⟩,⟨Z3619,Z7367,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u50 50) u114 114),(R Z7798 u99 99),(R u65 Z66 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z4893 u50 50) u114 114) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1791,(R Z5598 u38 38),Z1791,Z1791⟩,⟨(R u117 Z2758 117),Z6758,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4314,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5030 u50 50) u78 78) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),Z5756,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6887,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4566 u50 50) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1362 u28 28),(R Z5341 u38 38),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2243 44),Z6066,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3454,Z7143,Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4798 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,Z5465,Z1574,Z1574⟩,⟨Z2438,(R Z6466 u99 99),Z2438,Z2438⟩,⟨Z3691,(R Z7427 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z156,(R Z4071 u78 78),Z156,Z156⟩,⟨(R u84 Z945 84),(R Z4947 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1833 44),(R (R Z5626 u50 50) u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6787,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4367 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z5791,Z2061,Z2061⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6925 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z538,(R Z4647 u127 127),Z538,Z538⟩,⟨Z1393,Z5374,Z1393,Z1393⟩,⟨(R u44 Z2259 44),Z6166,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3503,Z7200,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),Z4817,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6602 u99 99),Z2489,Z2489⟩,⟨Z3759,Z7466,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7605 u99 99),(R u65 Z21 65)⟩,⟨Z783,(R Z4848 u127 127),Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z5531 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6716,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4203 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z4973 u50 50) u78 78) u114 114),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1899,Z5678,Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4439,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5283 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z7037,Z3355,Z3355⟩⟩,⟨⟨Z577,(R Z4737 u78 78),Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),Z5418,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z6314,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3591,Z7284,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,(R Z7769 u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4874,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),Z5570,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2665 u99 99),(R Z6741 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z305 7),Z4275,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),(R (R Z5005 u38 38) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R (R (R Z5719 u38 38) u50 50) u114 114),Z1965,Z1965⟩,⟨(R u57 Z3031 57),(R Z6863 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R Z4515 u38 38),Z459,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5322,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2195 44),Z5998,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3422,Z7080,Z3422,Z3422⟩⟩,⟨⟨Z641,(R (R (R Z4778 u22 22) u50 50) u114 114),Z641,Z641⟩,⟨(R u126 Z1533 126),(R (R Z5437 u50 50) u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2412,Z6398,Z2412,Z2412⟩,⟨Z3635,(R Z7381 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R Z7820 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R (R Z4924 u22 22) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1821,(R Z5606 u38 38),Z1821,Z1821⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6764,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4326 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R Z5040 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5762 u50 50) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u108 108),Z6892,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z503,(R Z4586 u127 127),Z503,Z503⟩,⟨(R Z1366 u28 28),(R (R Z5346 u50 50) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2247 44),Z6082,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3470,(R Z7155 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4803,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,Z5471,Z1582,Z1582⟩,⟨(R Z2450 u127 127),Z6502,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3725,Z7439,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4086 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),(R Z4953 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,Z5636,Z1837,Z1837⟩,⟨(R u56 Z2888 56),Z6797,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4383,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z5234 u22 22) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5801 u127 127),Z2074,Z2074⟩,⟨(R (R Z3315 u120 120) u127 127),Z6937,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z544,Z4666,Z544,Z544⟩,⟨(R u92 Z1426 92),Z5380,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u44 Z2263 44),(R Z6206 u99 99),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3519,(R Z7220 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R Z4825 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1637 92),(R Z5502 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2501 u108 108),(R Z6630 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3764,(R Z7472 u99 99),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7486,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4832 u50 50) u114 114),Z758,Z758⟩,⟨Z1646,Z5512,Z1646,Z1646⟩,⟨Z2507,Z6654,Z2507,Z2507⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4099 u50 50) u78 78) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z999 84),(R Z4958 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1863,(R Z5646 u127 127),Z1863,Z1863⟩,⟨(R u57 Z2939 57),Z6806,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4399 u50 50) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5248 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z5810 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,Z6944,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4686 u50 50) u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5391 u50 50) u114 114),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2308,Z6242,Z2308,Z2308⟩,⟨Z3550,Z7246,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,Z7631,(R u65 Z27 65)⟩,⟨Z804,(R Z4857 u38 38),Z804,Z804⟩,⟨Z1714,Z5543,Z1714,Z1714⟩,⟨Z2643,Z6725,Z2643,Z2643⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4231 u22 22) u50 50) u114 114),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1015 84),(R Z4982 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 Z1909 117),(R (R Z5687 u50 50) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6848,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5862 u50 50) u114 114) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z7053,Z3375,Z3375⟩⟩,⟨⟨(R u92 Z586 92),(R Z4743 u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1475,Z5424,Z1475,Z1475⟩,⟨(R u126 Z2377 126),Z6346,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,(R Z7300 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R Z7780 u99 99),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z4881,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5580 u127 127),Z1773,Z1773⟩,⟨(R u56 Z2683 56),Z6748,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4290 u50 50) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R (R (R Z5015 u50 50) u78 78) u114 114),Z1105,Z1105⟩,⟨(R Z1976 u118 118),(R (R Z5737 u38 38) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3047 121),Z6872,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z481,(R (R (R Z4531 u38 38) u50 50) u114 114),Z481,Z481⟩,⟨(R u92 Z1328 92),(R Z5329 u38 38),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2234,Z6022,Z2234,Z2234⟩,⟨Z3430,Z7102,Z3430,Z3430⟩⟩,⟨⟨(R Z650 u78 78),Z4787,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1547 u78 78),(R (R Z5448 u50 50) u114 114),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2426,(R Z6422 u99 99),Z2426,Z2426⟩,⟨Z3649,Z7408,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4056 u22 22) u78 78),(R Z7830 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4939 u78 78),Z935,Z935⟩,⟨(R u44 Z1826 44),(R (R Z5611 u50 50) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2830 56),Z6774,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4338,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5049 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5773 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z6898,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z519,(R (R Z4599 u50 50) u114 114),Z519,Z519⟩,⟨(R u92 Z1375 92),Z5354,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u44 Z2252 44),Z6118,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3488,(R Z7181 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),Z4808,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u127 127),Z5479,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u44 Z2459 44),Z6526,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3737,Z7456,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7537,(R u1 Z14 1)⟩,⟨Z771,Z4839,Z771,Z771⟩,⟨Z1656,Z5519,Z1656,Z1656⟩,⟨(R u121 Z2548 121),Z6686,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4118 u78 78) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4965 u78 78) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5663,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6811 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4422,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5257 u22 22) u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z6985 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z557,(R (R (R Z4691 u50 50) u114 114) u127 127),Z557,Z557⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5397 u50 50) u114 114),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6270,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3569,Z7264,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3923,(R Z7671 u99 99),(R u65 Z31 65)⟩,⟨(R Z808 u78 78),(R (R Z4862 u50 50) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1743,(R Z5550 u127 127),Z1743,Z1743⟩,⟨Z2652,Z6732,Z2652,Z2652⟩⟩,⟨⟨Z292,(R (R Z4251 u22 22) u127 127),Z292,Z292⟩,⟨(R Z1044 u22 22),(R (R Z4990 u78 78) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1951,(R (R (R Z5697 u50 50) u114 114) u127 127),Z1951,Z1951⟩,⟨Z3018,Z6854,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4478,Z440,Z440⟩,⟨(R u121 Z1279 121),Z5314,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u108 108),Z5962,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4749 u78 78),Z609,Z609⟩,⟨Z1487,(R Z5430 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6366,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3615,(R Z7325 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,Z7789,(R u65 Z63 65)⟩,⟨Z859,(R Z4888 u127 127),Z859,Z859⟩,⟨Z1788,(R (R Z5592 u50 50) u114 114),Z1788,Z1788⟩,⟨(R u84 Z2712 84),Z6755,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4306,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5022 u78 78),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R Z5752 u38 38) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z6884,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4554,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1358,Z5338,Z1358,Z1358⟩,⟨(R (R Z2239 u99 99) u108 108),Z6042,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3449,Z7127,Z3449,Z3449⟩⟩,⟨⟨Z657,(R (R Z4793 u50 50) u114 114),Z657,Z657⟩,⟨Z1558,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1558,Z1558⟩,⟨Z2431,Z6442,Z2431,Z2431⟩,⟨Z3665,(R Z7416 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4062 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R Z4944 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,Z5623,Z1830,Z1830⟩,⟨(R u117 Z2864 117),Z6784,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5208 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),Z5781,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6910 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4627 u50 50) u114 114),Z526,Z526⟩,⟨Z1384,(R Z5364 u38 38),Z1384,Z1384⟩,⟨(R u44 Z2256 44),(R Z6142 u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3498,Z7193,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z4814,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5487 u127 127),Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),Z6590,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3754,(R Z7461 u99 99),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7602,(R u1 Z18 1)⟩,⟨Z779,(R (R Z4843 u50 50) u114 114),Z779,Z779⟩,⟨(R u1 Z1672 1),Z5525,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2617,Z6713,Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4194 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4969 u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1893 u38 38),(R Z5671 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),Z6818,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5275 u22 22),Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z5837 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7017 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z573,(R (R Z4734 u22 22) u78 78),Z573,Z573⟩,⟨(R u92 Z1443 92),(R (R Z5406 u50 50) u114 114),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,⟨Z3575,(R Z7275 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,(R Z3975 u78 78),(R Z7713 u99 99),Z35⟩,⟨(R u1 Z814 1),Z4869,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R (R Z5560 u50 50) u114 114),Z1756,Z1756⟩,⟨(R Z2662 u99 99),Z6737,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R Z297 u78 78),Z4263,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u117 Z1053 117),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R (R (R Z5711 u38 38) u50 50) u114 114),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6860,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z454,Z4506,Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5319,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z5978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩,⟨⟨Z625,(R Z4774 u22 22),Z625,Z625⟩,⟨(R Z1498 u125 125),Z5434,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2403,Z6382,Z2403,Z2403⟩,⟨Z3620,(R Z7370 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4027 u50 50) u114 114),(R Z7800 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4896,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R Z5600 u38 38),Z1818,Z1818⟩,⟨(R u117 Z2761 117),Z6759,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4315,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R Z5031 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u92 Z3104 92),Z6888,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4567 u50 50) u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1363 u28 28),Z5342,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2244 44),Z6070,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4799,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1577,Z5466,Z1577,Z1577⟩,⟨Z2440,Z6482,Z2440,Z2440⟩,⟨Z3696,Z7431,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4079 u38 38) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),(R Z4950 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6788,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4368 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5221 u22 22) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z5794,Z2067,Z2067⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z540,(R (R Z4650 u50 50) u114 114),Z540,Z540⟩,⟨(R u92 Z1421 92),Z5375,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u44 Z2260 44),Z6174,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3505,(R Z7208 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z4819,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5494 u50 50) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2490,Z6606,Z2490,Z2490⟩,⟨Z3760,(R Z7468 u99 99),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7613 u99 99),(R u65 Z22 65)⟩,⟨Z784,(R Z4849 u38 38),Z784,Z784⟩,⟨(R u65 Z1695 65),(R Z5532 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6720,Z2632,Z2632⟩⟩,⟨⟨Z247,(R Z4214 u22 22),Z247,Z247⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4977 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u117 Z1900 117),(R Z5679 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2957 121),(R Z6832 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z5846 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7038,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z578 92),(R Z4738 u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5419,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z6318,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3593,Z7285,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,Z7773,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4875 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),(R Z5571 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2666,Z6742,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),Z4278,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),Z1060,Z1060⟩,⟨Z1968,(R (R Z5724 u38 38) u127 127),Z1968,Z1968⟩,⟨(R u57 Z3032 57),(R Z6864 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R Z4518 u38 38),Z460,Z460⟩,⟨(R u92 Z1315 92),Z5325,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u44 Z2196 44),(R Z6002 u99 99),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨Z644,(R Z4782 u22 22),Z644,Z644⟩,⟨(R u126 Z1535 126),Z5438,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z6402,Z2413,Z2413⟩,⟨Z3642,Z7390,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u127 127),(R Z7821 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R (R Z4930 u22 22) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,(R (R Z5607 u38 38) u127 127),Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6768,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4327 u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5041 u78 78) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3200 126),Z6893,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z509,(R Z4587 u127 127),Z509,Z509⟩,⟨(R u92 Z1369 92),Z5347,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u44 Z2248 44),Z6094,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3471,(R Z7156 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4804,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z5472 u127 127),Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R Z6506 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3729,Z7441,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4087 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z958,(R Z4954 u78 78),Z958,Z958⟩,⟨(R u44 Z1838 44),(R Z5637 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6798,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4386,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5240 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),(R (R Z5802 u50 50) u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,Z6938,Z3317,Z3317⟩⟩,⟨⟨Z545,(R Z4670 u127 127),Z545,Z545⟩,⟨(R u92 Z1427 92),(R Z5381 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u44 Z2264 44),Z6222,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),Z4828,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u92 Z1638 92),(R Z5508 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2502 u108 108),(R Z6634 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3784,Z7474,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7488,(R u1 Z7 1)⟩,⟨Z761,Z4833,Z761,Z761⟩,⟨(R u92 Z1649 92),Z5514,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u57 Z2521 57),Z6662,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1000 84),(R Z4959 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5652 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z2940 57),Z6807,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4414,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R (R Z5252 u22 22) u50 50) u114 114),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z5816 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3322,Z6959,Z3322,Z3322⟩⟩,⟨⟨Z551,(R (R Z4687 u50 50) u114 114),Z551,Z551⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5392,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2310,Z6258,Z2310,Z2310⟩,⟨Z3563,(R Z7258 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7636 u99 99),(R u65 Z28 65)⟩,⟨(R Z805 u78 78),Z4859,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1734 u38 38),Z5544,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2644,Z6726,Z2644,Z2644⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4232 u22 22) u50 50) u114 114),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4984 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u117 Z1911 117),Z5691,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4466 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,(R Z5868 u127 127),Z2167,Z2167⟩,⟨Z3376,Z7059,Z3376,Z3376⟩⟩,⟨⟨(R u92 Z589 92),(R Z4744 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1476,(R (R Z5425 u50 50) u114 114),Z1476,Z1476⟩,⟨(R u126 Z2380 126),Z6350,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z7302,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4006 u38 38),(R Z7781 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4882 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5586 u127 127),Z1779,Z1779⟩,⟨Z2700,Z6749,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4291 u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R Z5016 u78 78),Z1107,Z1107⟩,⟨Z1977,(R (R (R Z5738 u38 38) u50 50) u114 114),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6875,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z482,(R Z4546 u38 38),Z482,Z482⟩,⟨Z1339,Z5330,Z1339,Z1339⟩,⟨(R (R Z2236 u99 99) u108 108),Z6026,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3441,Z7119,Z3441,Z3441⟩⟩,⟨⟨Z651,Z4789,Z651,Z651⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨Z2427,Z6426,Z2427,Z2427⟩,⟨Z3651,Z7409,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4058 u78 78),(R Z7831 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z4940 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1827 44),Z5615,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2834 56),Z6777,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5774 u50 50) u114 114),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6899,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z522,Z4614,Z522,Z522⟩,⟨(R u92 Z1376 92),Z5356,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u44 Z2253 44),Z6126,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3489,Z7185,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),Z4811,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),(R Z5480 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u44 Z2461 44),Z6570,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7547 u99 99),(R u1 Z15 1)⟩,⟨Z773,Z4840,Z773,Z773⟩,⟨Z1659,(R Z5520 u127 127),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6702,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4119 u78 78) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4966 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5665,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z386,(R Z4426 u38 38),Z386,Z386⟩,⟨(R u84 Z1209 84),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2112 121),(R (R Z5823 u50 50) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3333,(R Z7002 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4692 u50 50) u114 114) u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5401,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6282,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3570,(R Z7265 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3931 u38 38),(R Z7698 u99 99),(R u65 Z32 65)⟩,⟨Z809,Z4863,Z809,Z809⟩,⟨Z1749,(R (R Z5553 u50 50) u114 114),Z1749,Z1749⟩,⟨Z2657,Z6733,Z2657,Z2657⟩⟩,⟨⟨(R Z294 u78 78),Z4254,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4992 u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1952,Z5700,Z1952,Z1952⟩,⟨(R u57 Z3019 57),(R Z6856 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,Z4486,Z450,Z450⟩,⟨(R u121 Z1280 121),Z5315,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u108 108),Z5966,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3386,Z7065,Z3386,Z3386⟩⟩,⟨⟨Z615,(R (R Z4750 u78 78) u127 127),Z615,Z615⟩,⟨(R Z1495 u125 125),Z5431,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2391 126),Z6370,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,(R Z7336 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,Z7794,(R u65 Z64 65)⟩,⟨Z864,(R (R Z4889 u50 50) u114 114),Z864,Z864⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R (R Z2713 u114 114) u120 120),Z6756,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4310 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,(R (R (R Z5023 u50 50) u78 78) u114 114),Z1116,Z1116⟩,⟨(R u7 Z1990 7),Z5754,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),Z6885,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z489 u78 78),Z4558,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1359,(R Z5339 u127 127),Z1359,Z1359⟩,⟨(R (R Z2240 u99 99) u108 108),Z6046,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3451,(R Z7138 u99 99),Z3451,Z3451⟩⟩,⟨⟨Z663,Z4794,Z663,Z663⟩,⟨Z1560,(R (R Z5463 u38 38) u127 127),Z1560,Z1560⟩,⟨Z2432,Z6446,Z2432,Z2432⟩,⟨Z3670,Z7418,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4063 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4945 u78 78),Z943,Z943⟩,⟨Z1831,(R Z5624 u127 127),Z1831,Z1831⟩,⟨(R (R Z2876 u120 120) u127 127),Z6785,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5209 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z5788 u127 127),Z2057,Z2057⟩,⟨(R (R Z3233 u61 61) u64 64),Z6923,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4642,Z529,Z529⟩,⟨Z1385,(R (R (R Z5367 u38 38) u50 50) u114 114),Z1385,Z1385⟩,⟨(R u44 Z2257 44),Z6150,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3500,(R Z7195 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4815 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R (R Z5488 u50 50) u114 114),Z1614,Z1614⟩,⟨Z2482,Z6594,Z2482,Z2482⟩,⟨Z3756,Z7463,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7603,(R u65 Z19 65)⟩,⟨Z780,Z4844,Z780,Z780⟩,⟨(R u1 Z1678 1),(R (R Z5526 u50 50) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z6714,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4195 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4971 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5673,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2953 121),(R Z6822 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R (R Z5276 u22 22) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2121 121),(R (R Z5838 u50 50) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,(R Z7019 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4735 u78 78),Z574,Z574⟩,⟨Z1447,(R (R (R Z5407 u50 50) u114 114) u127 127),Z1447,Z1447⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,⟨Z3579,(R Z7276 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u22 22),(R Z7715 u99 99),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z4870 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u114 114),Z5564,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2663 u99 99),Z6739,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4271 u38 38),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1054,(R Z5000 u78 78),Z1054,Z1054⟩,⟨Z1961,(R Z5715 u38 38),Z1961,Z1961⟩,⟨(R u57 Z3029 57),Z6861,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z456,(R Z4510 u127 127),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5320,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z3413,(R Z7075 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z637,(R Z4775 u22 22),Z637,Z637⟩,⟨(R Z1499 u125 125),Z5435,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,Z6390,Z2404,Z2404⟩,⟨Z3632,(R Z7377 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4028 u50 50) u114 114),(R Z7801 u99 99),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z4897 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z5601 u38 38),Z1819,Z1819⟩,⟨(R u117 Z2764 117),Z6761,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4319,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R Z5034 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5760 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u92 Z3106 92),Z6889,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z493,(R (R Z4568 u50 50) u114 114),Z493,Z493⟩,⟨(R Z1364 u28 28),Z5344,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2245 44),(R Z6074 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3458,(R Z7145 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4800,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,(R (R Z5467 u50 50) u114 114),Z1579,Z1579⟩,⟨(R Z2448 u127 127),Z6486,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3710,Z7435,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R Z4082 u78 78),Z163,Z163⟩,⟨(R u84 Z948 84),(R (R Z4951 u78 78) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1835 44),(R Z5631 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2884 56),Z6790,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4371,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5222 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R (R Z5796 u50 50) u114 114),Z2069,Z2069⟩,⟨(R u126 Z3303 126),Z6927,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z541,(R (R Z4651 u50 50) u114 114),Z541,Z541⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5376 u50 50) u114 114),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u44 Z2261 44),Z6190,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3506,Z7213,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4820 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5497 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6622,Z2495,Z2495⟩,⟨Z3762,(R Z7469 u99 99),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7615 u99 99),(R u65 Z23 65)⟩,⟨Z791,(R Z4850 u38 38),Z791,Z791⟩,⟨(R u65 Z1703 65),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6722,Z2634,Z2634⟩⟩,⟨⟨(R Z268 u22 22),(R Z4215 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1012 84),(R (R Z4978 u78 78) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1902,Z5680,Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4446 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5852 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩,⟨⟨(R u92 Z580 92),(R Z4739 u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5420 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),(R Z6322 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3595,Z7293,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3995,Z7774,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4876,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R (R Z5572 u50 50) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2671 56),Z6743,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4279,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),(R (R Z5010 u38 38) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),(R (R (R Z5726 u38 38) u50 50) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3033 57),(R Z6866 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R Z4523 u38 38),Z462,Z462⟩,⟨(R u92 Z1316 92),(R Z5326 u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u44 Z2198 44),Z6006,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3425,Z7090,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),Z4784,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1539 126),Z5441,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,Z6406,Z2415,Z2415⟩,⟨Z3644,(R Z7404 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,(R Z4047 u127 127),(R Z7822 u99 99),Z87⟩,⟨(R u84 Z904 84),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u44 Z1823 44),Z5608,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6770,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4330,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5767 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3202 126),(R Z6894 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z514,Z4590,Z514,Z514⟩,⟨(R u92 Z1370 92),Z5350,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u44 Z2249 44),Z6102,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3472,Z7165,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z4805,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z5473,Z1591,Z1591⟩,⟨(R Z2452 u127 127),Z6510,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3732,Z7442,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4091 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z969,(R (R Z4955 u38 38) u78 78),Z969,Z969⟩,⟨Z1856,(R (R Z5638 u50 50) u114 114),Z1856,Z1856⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6799 u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4387,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R (R Z5805 u50 50) u114 114),Z2078,Z2078⟩,⟨Z3318,(R Z6939 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z546,(R Z4671 u127 127),Z546,Z546⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5382,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u44 Z2265 44),Z6226,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3545,Z7232,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z4829,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z5509,Z1640,Z1640⟩,⟨(R Z2503 u108 108),(R Z6642 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3787,Z7480,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34559 ok34559)
