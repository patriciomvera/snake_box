import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963869282075574283) (lf 1071961177267748926) (lf 90117)) (node (lf 12148056197) (lf 1026906485403975708) (lf 12148056197) (lf 12148056197)) (node (lf 927853687049044106) (lf 7896161332227578953792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 134702523695130) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 125351842578443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1116987273641803820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827031) (lf 1026937270790029396) (lf 1827031) (lf 1827031)) (node (lf 3227927) (lf 1130500274902138922) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 125351036928024) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8486511179185817124916) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610177982670) (lf 123153758945376) (lf 122610177982670) (lf 122610177982670)) (node (lf 3547567) (lf 101166210138120) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 774704904928591900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691372719) (lf 1008906379606097974) (lf 106115691372719) (lf 106115691372719)) (node (lf 630829) (lf 134702523580428) (lf 630829) (lf 630829)) (node (lf 3383707) (lf 7010555462912068419604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 100063074762763) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 810742498443296812) (lf 11745419427) (lf 11745419427)) (node (lf 120960038027404) (lf 8412724209487914467392) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056381) (lf 1130500274231050272) (lf 2056381) (lf 2056381))) (node (node (lf 1433739) (lf 819740897712504856) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 864790088797077556) (lf 11879702695) (lf 11879702695)) (node (lf 136354475983060) (lf 1008923971389489238) (lf 136354475983060) (lf 136354475983060)) (node (lf 3490077) (lf 1130514568956166192) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279848181766) (lf 112157702848536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 98964503134260) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 136347495825514) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7010429357724455305228) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293663) (lf 7822239228152575868956) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744825) (lf 100064014762038) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040902830) (lf 1103472078591655956) (lf 16040902830) (lf 16040902830)) (node (lf 117657073008664) (lf 101165136642070) (lf 117657073008664) (lf 117657073008664)))) (node (node (node (lf 78582687194285503361908741) (lf 9329164346) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12349472934) (lf 8412580083304722071596) (lf 12349472934) (lf 12349472934)) (node (lf 62128917192781) (lf 105561572900928) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 1103478676735262756) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 954857684640038936) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 864790091615698996) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224362949183415074970) (lf 117656200806486) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244331) (lf 138004682702958) (lf 3244331) (lf 3244331))) (node (node (lf 32437673631771) (lf 1117010363385823256) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616103) (lf 134701314785288) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 6272640659568023879692) (lf 3375457) (lf 3375457))) (node (node (lf 123708011454609) (lf 7896071240443822080028) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 116555749425210) (lf 1663171) (lf 1663171)) (node (lf 974899) (lf 134700107366420) (lf 974899) (lf 974899)) (node (lf 981870486713761799) (lf 6494019610548032061466) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 614411) (lf 1008923970718318603) (lf 614411) (lf 614411)) (node (lf 94569476931722) (lf 981879283881033772) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 1117004865827848268) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 1130500274633703462) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 98963563118616) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 954862084565925940) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034719) (lf 1117012562409242714) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473719) (lf 16442523728) (lf 3473719) (lf 3473719))) (node (node (lf 18143888236557) (lf 1117018059967332376) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 8043744286519220420662) (lf 12953559197) (lf 12953559197)) (node (lf 1621361844068098150) (lf 16442523656) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3482023) (lf 7010438369321756573716) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 963856089681149980) (lf 15235113123) (lf 15235113123)) (node (lf 15503909071) (lf 123153758814266) (lf 15503909071) (lf 15503909071)) (node (lf 1728691) (lf 138001058545686) (lf 1728691) (lf 1728691)) (node (lf 918828891312324652) (lf 828755801064947750) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 286727) (lf 98965375500340) (lf 12348883012) (lf 286727)) (node (lf 125906229502117) (lf 1035913684658733084) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 954868681635692608) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 1130514567479771162) (lf 16577650871) (lf 16577650871))) (node (node (lf 7527046286980775231620) (lf 7517061127) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1116987274044571692) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 1035944470044786772) (lf 14430134423) (lf 14430134423)) (node (lf 3408153) (lf 1130514568553513002) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 8456192024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 8486529193584326639668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556818464) (lf 1035953267077333092) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162443) (lf 12348686344) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 7084360458003596869660) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 1026920777712959542) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129856929871) (lf 1130514566540247052) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539327) (lf 101165002719252) (lf 3539327) (lf 3539327)))) (node (node (node (lf 873787397950750852) (lf 116557561364538) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503581351) (lf 8043600165833586163756) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1008911878103760960) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 1130507970812559392) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 963856087935844376) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 981883680853540916) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275530) (lf 8486529212276024311894) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 1130525564072607792) (lf 3277089) (lf 3277089))) (node (node (lf 14362534034) (lf 1008922871206674456) (lf 14362534034) (lf 14362534034)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 1035953273856082082) (lf 134699569741832) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 8191020978444014092300) (lf 3424599) (lf 3424599))) (node (node (lf 53328528777233) (lf 819740901605031964) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 1026926274868150330) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407076245678) (lf 1130496974890811412) (lf 131407076245678) (lf 131407076245678)) (node (lf 9329000472) (lf 1071957876451164182) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 73735) (lf 105560632983563) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 8412634126500250615852) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716473473078755344) (lf 8486457149184428113996) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3252619) (lf 1103486373316771876) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 94565113888792) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 7822338320538517733428) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853197) (lf 1008926170815397978) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 1130525565012131902) (lf 3260721) (lf 3260721))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 864791192469504054) (lf 16711622837) (lf 16711622837)) (node (lf 16040911075) (lf 138000520839176) (lf 16040911075) (lf 16040911075)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531856) (lf 9150449837458353291292) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235375299) (lf 1026938369496236090) (lf 15235375299) (lf 15235375299)) (node (lf 2056437) (lf 1130488178931875862) (lf 2056437) (lf 2056437)) (node (lf 85769020735499) (lf 101165405372442) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1663115) (lf 1117010364661170262) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647172) (lf 8412679184486756958292) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178765) (lf 1130507971215212582) (lf 3178765) (lf 3178765))) (node (node (lf 29138736029715) (lf 864791188308672536) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840787) (lf 8265105214304626065460) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701855) (lf 1117012562812010586) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440955) (lf 134705073422430) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305635348) (lf 1117019159478976536) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 963870382929657910) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 1103463281961631756) (lf 7181262891) (lf 7181262891)) (node (lf 3539315) (lf 828747003763834900) (lf 3539315) (lf 3539315))) (node (node (lf 55528894275589) (lf 981870487788011548) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 1117018059967332410) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007253) (lf 134700241387542) (lf 2007253) (lf 2007253)) (node (lf 981879282806915079) (lf 909828290939273254) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 548883) (lf 98964502642699) (lf 12348883024) (lf 548883)) (node (lf 1368103) (lf 1116978477548830748) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 963875880487796800) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161192) (lf 137999044902938) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 385035) (lf 136348770959466) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 7822239241346715402292) (lf 7449485359) (lf 7449485359)) (node (lf 16711868629) (lf 116556689129556) (lf 16711868629) (lf 16711868629)) (node (lf 3162395) (lf 134701583761450) (lf 3162395) (lf 3162395))) (node (node (lf 954862087519248516) (lf 1026926274868150296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307581975) (lf 1026919679543509044) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304993) (lf 1117018059967430756) (lf 15101304993) (lf 15101304993)) (node (lf 3178833) (lf 5534689831825006821388) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 8264952078723155656732) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1035927976967716918) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324303) (lf 134699570495500) (lf 69826438324303) (lf 69826438324303)) (node (lf 98965375057944) (lf 828750302432985110) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 2483101701) (lf 125353654517818) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 819749697698054188) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 9150611986836148224064) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 134700912476192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 85769020735512) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 98963563167796) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350219) (lf 1026938371241181270) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 1130534360165761072) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 116555749425176) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1026920777309962294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 134700240912392) (lf 7047258181) (lf 7047258181)) (node (lf 3440987) (lf 6272568601973985820684) (lf 3440987) (lf 3440987))) (node (node (lf 53330676293649) (lf 954848888547131420) (lf 53330676293649) (lf 53330676293649)) (node (lf 7121298999747529801888) (lf 1116998268757737530) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856913489) (lf 138001058529300) (lf 62129856913489) (lf 62129856913489)) (node (lf 774704907143184412) (lf 6051252716781923729434) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9739988966106397196292) (lf 963886874261880843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 7896161321232462676012) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 981896876067078220) (lf 5704933443) (lf 5704933443)) (node (lf 3416479) (lf 137999715794980) (lf 3416479) (lf 3416479))) (node (node (lf 5570224147) (lf 98959939239960) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 9150503893848021368884) (lf 12953460911) (lf 12953460911)) (node (lf 15101304989) (lf 1026940568922259546) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 1130534361105285182) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 1026943867054456856) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 918834387998048310) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577781927) (lf 138001460477960) (lf 16577781927) (lf 16577781927)) (node (lf 3309929) (lf 101164465553420) (lf 3309929) (lf 3309929))) (node (node (lf 6644080675) (lf 8412670146501176623132) (lf 6644080675) (lf 6644080675)) (node (lf 11953940561512599404548) (lf 1026940568519524410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439)) (node (lf 1116978478823964700) (lf 855785095008075808) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 81000833945388945089052676) (lf 119854284357639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1026915280154820652) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 981901274516242516) (lf 14295916693) (lf 14295916693)) (node (lf 3162383) (lf 137999850012710) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 100062672109592) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 9150548929844295155764) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 9150612004428334268512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 666609712007053320) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397525) (lf 8456585240) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 8265123229802647207990) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 1130488178260787212) (lf 876645) (lf 876645)) (node (lf 3424633) (lf 6272631656766815633428) (lf 3424633) (lf 3424633))) (node (node (lf 12148056227) (lf 1008892085552283676) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 7517061178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 137998776467478) (lf 8121147479) (lf 8121147479)) (node (lf 1116987274916986924) (lf 1071957877524906022) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 130854232637544) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7896017206044386557996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 981890278997311552) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153058410315284664) (lf 1130494776672829472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81605370723245044590002182) (lf 8456634379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8412535051706494795828) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 8412697199984778100822) (lf 1843413) (lf 1843413)) (node (lf 3326235) (lf 138001058758704) (lf 3326235) (lf 3326235))) (node (node (lf 47830836387863) (lf 1116998268757737496) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 1035926878798266420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 126452293779558) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 6124985642184786214924) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 810733702350274588) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 100063075188790) (lf 106115691421873) (lf 106115691421873)) (node (lf 110620845065368920025317422) (lf 1130485979774369812) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 105557411430411) (lf 6494019608349008805910) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 4630618117) (lf 7516667911) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 94565114003500) (lf 101166882275492) (lf 101166882275492)) (node (lf 1827023) (lf 105560633327680) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 137999447556128) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 810742494416699416) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 7896071253637961613364) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 1035945570495938646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 16845832272) (lf 3309863) (lf 3309863))) (node (node (lf 1261021641035644936) (lf 1008923970718318616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651826838) (lf 100064014319670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134155788370084) (lf 134700912082952) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211615) (lf 6493947545257412608012) (lf 3211615) (lf 3211615))) (node (node (lf 87046201075363972919787536) (lf 1026906483658801180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933327044768) (lf 112157702848570) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584161841) (lf 134700107169812) (lf 7584161841) (lf 7584161841)) (node (lf 85771235573788) (lf 6272631660065350516762) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1138699) (lf 116555749425159) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8043744281021662281772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 1103512761596231716) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1008905279020367896) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8265096207105371308084) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 1035947768177016922) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 134703731245130) (lf 3522869) (lf 3522869))) (node (node (lf 981870491076804746) (lf 123153758814232) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414162721943142426) (lf 8412670160794827784246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66528037642343) (lf 16442327048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244399) (lf 5682272796012252938260) (lf 3244399) (lf 3244399))) (node (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 1761487) (lf 119855223881786) (lf 1761487) (lf 1761487)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419)) (node (lf 819749699509993516) (lf 101165808025632) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 112710479126669) (lf 123152416636939) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1035922479409578028) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 1008922872280514644) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 137999850209318) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626131) (lf 112155286781976) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 8486484157588052852788) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008928926708973774) (lf 1035951068054077536) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408193) (lf 101165136265224) (lf 3408193) (lf 3408193))) (node (node (lf 103914386137229) (lf 7084324429206577840156) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576148511) (lf 981884782781349942) (lf 34638576148511) (lf 34638576148511)) (node (lf 925773) (lf 1130494775330652172) (lf 925773) (lf 925773)) (node (lf 3187075) (lf 6494019607249497178132) (lf 3187075) (lf 3187075))) (node (node (lf 125906229436579) (lf 8486529180390187106332) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 8456634426) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 1130494776270176282) (lf 8523800631) (lf 8523800631)) (node (lf 98965375107124) (lf 101166479114282) (lf 98965375107124) (lf 98965375107124)))))) (node (node (node (node (node (lf 155653) (lf 981883680853491723) (lf 111063023042628) (lf 155653)) (node (lf 15369412773) (lf 1035913683316555804) (lf 15369412773) (lf 15369412773)) (node (lf 981897982156300426) (lf 8043735284817523802176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130775) (lf 138001058578458) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 125353654616164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580123788) (lf 94566456573996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14967038103) (lf 9150611997831264501844) (lf 14967038103) (lf 14967038103)) (node (lf 3277079) (lf 138001058709546) (lf 3277079) (lf 3277079))) (node (node (lf 117110136348821) (lf 7114014744) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1008905280094470196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 1117015861346893920) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 792726996127137800) (lf 3195205) (lf 3195205))) (node (node (lf 8117414155484147122316) (lf 774704905331245084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565935550638) (lf 9150593966940080570422) (lf 105565935550638) (lf 105565935550638)) (node (lf 1957999) (lf 138001058463756) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 855785094202769428) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 1116992772475125814) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 810742499382820908) (lf 12282290339) (lf 12282290339)) (node (lf 14765629580) (lf 1008911876761583680) (lf 14765629580) (lf 14765629580)) (node (lf 2105589) (lf 134702523744288) (lf 2105589) (lf 2105589))) (node (node (lf 1695883) (lf 85765799510040) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 918833285130829876) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1008923971792142422) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 134701986218032) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 1117004865827602456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 1116991672091082804) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 8456634474) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 666609715228344332) (lf 3539285) (lf 3539285))) (node (node (lf 35736342732825) (lf 7896026204447548293148) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 1116992771602710582) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407076245678) (lf 1103473178103300116) (lf 131407076245678) (lf 131407076245678)) (node (lf 119852807421963) (lf 101165136740374) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 10000375941) (lf 10000375941)) (node (lf 12349472932) (lf 864785693569187884) (lf 12349472932) (lf 12349472932)) (node (lf 12396644407632502292496) (lf 1116998269160849472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195139) (lf 1130500274499485732) (lf 3195139) (lf 3195139))) (node (node (lf 11879587985) (lf 963864884028997656) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 864790092018352180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956382669815962) (lf 1117010363788755030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 1130514569895690302) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 117656200593432) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808365607) (lf 137999849668616) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225))) (node (node (lf 105563922071696) (lf 8412580074508629049372) (lf 105563922071696) (lf 105563922071696)) (node (lf 1728707) (lf 1117009263874179130) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 137998642249748) (lf 679987) (lf 679987)) (node (lf 981870486713761803) (lf 7010528444612839030810) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1155211) (lf 117654858416139) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 981879284283686956) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 1117004865827897420) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 134702523793446) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 1116991671687872536) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 53332690001999) (lf 119855224012890) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522871) (lf 16845176912) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 125352782102552) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 8265105215404137693238) (lf 12685058221) (lf 12685058221)) (node (lf 7449960547) (lf 16845176840) (lf 7449960547) (lf 7449960547)) (node (lf 3359091) (lf 6051225691885624573972) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 9150548916650155622428) (lf 1351717) (lf 1351717)) (node (lf 126458200178882) (lf 1035953265466703930) (lf 126458200178882) (lf 126458200178882)) (node (lf 9224480056518695862450) (lf 1130507970141470742) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 954857684640038923) (lf 828759099599880230) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 155659) (lf 98963563118599) (lf 111063023091786) (lf 155659)) (node (lf 125905692565637) (lf 85769424027676) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117028512710705334) (lf 137999044706330) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 253969) (lf 7517061131) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 819754092120686644) (lf 3288719403) (lf 3288719403)) (node (lf 14967038103) (lf 9150621005030519259220) (lf 14967038103) (lf 14967038103)) (node (lf 3424537) (lf 134701583564842) (lf 3424537) (lf 3424537))) (node (node (lf 954862087519248530) (lf 954868679756480536) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 1026919678201331764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457250336) (lf 125351842627684) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195211) (lf 122058139484168) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 7822230220953321111580) (lf 4228128799) (lf 4228128799)) (node (lf 12819284142) (lf 1026920778115612726) (lf 12819284142) (lf 12819284142)) (node (lf 62129856929839) (lf 134699570298892) (lf 62129856929839) (lf 62129856929839)) (node (lf 85771235328024) (lf 1071957876316946452) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1089541) (lf 119852807700491) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 8486529200181396406336) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 134700912377888) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 981870486713761816) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1008905279020417076) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275482) (lf 1026938369899003990) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 134701986414640) (lf 3326241) (lf 3326241))) (node (node (lf 117659959222418) (lf 1026937269984591896) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015642742935) (lf 963870381587251254) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 137998104625160) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 666609717644263436) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293661) (lf 9150404801462079504412) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 1035933474257109050) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584211049) (lf 1103478675661520916) (lf 7584211049) (lf 7584211049)) (node (lf 7516389387) (lf 855766399552307222) (lf 7516389387) (lf 7516389387)))) (node (node (node (lf 188423) (lf 112157300195339) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 918828889097732140) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 8412679180088710447180) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 1130507971080994852) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 94565516541976) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 7896125296833490157620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832853149) (lf 9150593986731289870426) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 134702925938750) (lf 3309873) (lf 3309873))) (node (node (lf 85232590831888008332066826) (lf 119853881704472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 8412634131997808754742) (lf 16711688377) (lf 16711688377)) (node (lf 15504007335) (lf 16443179016) (lf 15504007335) (lf 15504007335)) (node (lf 3539297) (lf 765688909446594572) (lf 3539297) (lf 3539297))) (node (node (lf 1335331) (lf 864776898818342940) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 117655261069370) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007267) (lf 1103469879702585366) (lf 2007267) (lf 2007267)) (node (lf 85771235967004) (lf 828752502127362080) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1155085) (lf 1008926169741606923) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 1008900881645305900) (lf 3288703019) (lf 3288703019)) (node (lf 186922681647124) (lf 963886876006727764) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195149) (lf 134701315031078) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 954863182198259736) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451415) (lf 8486529217773582450784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 138003608305758) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305635340) (lf 126452293746712) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 963870383332311094) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076604459) (lf 1130484879725854732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 6272613642368306118676) (lf 3252619) (lf 3252619))) (node (node (lf 10773132750418740527108) (lf 981870488190664732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 125352782102586) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 137998776270870) (lf 2007221) (lf 2007221)) (node (lf 1008900880973791243) (lf 101166210482214) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 548899) (lf 98965375664180) (lf 130854232637520) (lf 548899)) (node (lf 30239724199971) (lf 85770363600924) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 963875880890449984) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 1130534358689366042) (lf 25233924214) (lf 25233924214))) (node (node (lf 385055) (lf 8456585227) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 7896026217641687826484) (lf 3154468903) (lf 3154468903)) (node (lf 1843415) (lf 1117009263874408532) (lf 1843415) (lf 1843415)) (node (lf 3195163) (lf 138000118644778) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 1035933474257109016) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 1035926877456089140) (lf 65425170161687) (lf 65425170161687)) (node (lf 17248821409) (lf 125352782200932) (lf 17248821409) (lf 17248821409)) (node (lf 3211601) (lf 5682263784414951669772) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 8412526031313100505116) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 1035927977370370102) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438324271) (lf 137998105378828) (lf 69826438324271) (lf 69826438324271)) (node (lf 100064886702104) (lf 7010483406417541988374) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 4630585349) (lf 7114014727) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 819749698637578284) (lf 12416508069) (lf 12416508069)) (node (lf 1695947) (lf 1026926276613275712) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640414) (lf 137999447359520) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731785) (lf 85769423388696) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1116991671687921716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510733373595) (lf 1035945569153761366) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 138001461477438) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 1117009263874179096) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 100062672142390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 137998775795720) (lf 7047258149) (lf 7047258149)) (node (lf 3473755) (lf 5903651734897633214476) (lf 3473755) (lf 3473755))) (node (node (lf 87045020344130017658339344) (lf 963856087936090140) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595545776) (lf 105561572507706) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856913457) (lf 1103486372243030036) (lf 62129856913457) (lf 62129856913457)) (node (lf 810733698323546123) (lf 6272613645666841002010) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1188959098322862084) (lf 981901273039798283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 981896876469731404) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 1130525563267301412) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 864790088797028376) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 918833288486420532) (lf 12953460909) (lf 12953460909)) (node (lf 14832804045) (lf 1026940569324912730) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 138004682096708) (lf 3424565) (lf 3424565))) (node (node (lf 85772310036618) (lf 123152416636952) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414164371814629418) (lf 7896161326730020814902) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108016365720846502) (lf 16442228744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 909828289194442764) (lf 3342697) (lf 3342697))) (node (node (lf 2886000675) (lf 8486457122796149047324) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 119853881704506) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023651) (lf 1103473178237517846) (lf 2023651) (lf 2023651)) (node (lf 810742494416699403) (lf 101165807730720) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 81000834017446539126980612) (lf 1117012563684425818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 1026915280557473836) (lf 3288703013) (lf 3288703013)) (node (lf 14832803989) (lf 9150566961834990714964) (lf 14832803989) (lf 14832803989)) (node (lf 3211535) (lf 1103503965637296166) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465157) (lf 100063074762776) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 963869284760207412) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424664121374) (lf 1026943868799320160) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 765688905285599240) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397517) (lf 136347495825432) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 8412697182392592056374) (lf 69823350956079) (lf 69823350956079)) (node (lf 876621) (lf 1103469879031496716) (lf 876621) (lf 876621)) (node (lf 3449251) (lf 828752501322055700) (lf 3449251) (lf 3449251))) (node (node (lf 15369281699) (lf 1008892085954936860) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 136347495776314) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 1130534358420930582) (lf 8121147447) (lf 8121147447)) (node (lf 94566456066055) (lf 7010555475006696325162) (lf 94566456066055) (lf 94566456066055))))) (node (node (node (node (lf 1335429) (lf 100062672109575) (lf 1071978764487688286) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8043591158634331406380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14765629642) (lf 981890279399964736) (lf 14765629642) (lf 14765629642)) (node (lf 2056411) (lf 1103475377931894816) (lf 2056411) (lf 2056411))) (node (node (lf 1187979) (lf 136348771008632) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 819754095341912116) (lf 7449468967) (lf 7449468967)) (node (lf 16711950549) (lf 981902374027870294) (lf 16711950549) (lf 16711950549)) (node (lf 3375389) (lf 1103486374122078256) (lf 3375389) (lf 3375389))) (node (node (lf 47832447000599) (lf 105561572507672) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 98963563561012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1117019159479058534) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 6272559594774731063308) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 9150395794262824747036) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1116992771199942710) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332567638062) (lf 1130488178797658132) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 112159514787864) (lf 7453250300183650320406) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 2483200005) (lf 7516667915) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 94566456180780) (lf 101166882275492) (lf 101166882275492)) (node (lf 1958095) (lf 1116998268758081600) (lf 1958095) (lf 1958095)) (node (lf 17249018049) (lf 1130534359092019232) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 819749693805658136) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 8043645206227906461748) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029675210) (lf 117655261233238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326247) (lf 138003608961118) (lf 3326247) (lf 3326247))) (node (node (lf 1261025489527685128) (lf 1026938369496236056) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155788370084) (lf 137999446966280) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277151) (lf 7453178237092054122508) (lf 3277151) (lf 3277151))) (node (node (lf 106113677893777) (lf 85769423634460) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602263833815416992) (lf 963886874261880890) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7583965233) (lf 137998642053140) (lf 7583965233) (lf 7583965233)) (node (lf 918820090991050763) (lf 6493992588950267789338) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 106507) (lf 116555749425163) (lf 106507) (lf 106507)) (node (lf 96218878664867) (lf 8412679162496524402732) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916739) (lf 1026932873683042380) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 1130534359360454692) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1026919677798285336) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 8412670159695316156468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 1035947768579670106) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 138002266128458) (lf 3359031) (lf 3359031))) (node (node (lf 119857170497674) (lf 1035953265466703896) (lf 119857170497674) (lf 119857170497674)) (node (lf 11584834533905444192282) (lf 954863183674900534) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642341) (lf 16844980232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 5903633724897170210836) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 954848891365916700) (lf 15235063971) (lf 15235063971)) (node (lf 1892559) (lf 123152416636986) (lf 1892559) (lf 1892559)) (node (lf 2056371) (lf 1103478675795738646) (lf 2056371) (lf 2056371)) (node (lf 94561892663307) (lf 1071957877122252832) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 112711552868493) (lf 123152819290123) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1035922479812231212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1540295950055694418) (lf 1008922873220038740) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3326223) (lf 1103512761730449446) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 116553870163992) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328347856916) (lf 981883682330198068) (lf 169328347856916) (lf 169328347856916)) (node (lf 123160269373654) (lf 123152819372128) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440961) (lf 101165807435784) (lf 3440961) (lf 3440961))) (node (node (lf 6936696433977169445004) (lf 7822194192156302082076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216705591) (lf 8412724203990356328502) (lf 69823216705591) (lf 69823216705591)) (node (lf 925741) (lf 1130496974353940492) (lf 925741) (lf 925741)) (node (lf 3219847) (lf 828755799856988180) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 1026906484061798428) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 136347898544186) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798679) (lf 1130496975293464602) (lf 7986798679) (lf 7986798679)) (node (lf 918833289358835764) (lf 101166881767472) (lf 918833289358835764) (lf 918833289358835764)))))) (node (node (node (node (node (lf 286725) (lf 981883684142137396) (lf 12348686404) (lf 286725)) (node (lf 15369281669) (lf 1035913683719208988) (lf 15369281669) (lf 15369281669)) (node (lf 981896882577490058) (lf 8412670166292385923136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130743) (lf 1130507970409906202) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 126450951569419) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 1116987273641852972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761431) (lf 1026937271729553492) (lf 1761431) (lf 1761431)) (node (lf 3293463) (lf 1130507971483648042) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283269) (lf 7516667928) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 9150593965840568942644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332689952801) (lf 1035953265735155812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 104465953177608) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615890572) (lf 6715425576528734748700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12886466742) (lf 1008906380545622070) (lf 12886466742) (lf 12886466742)) (node (lf 62129856929895) (lf 1103486371706159116) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441023) (lf 101165002522644) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597587) (lf 112155286781963) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 819749694074175532) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1008911877164236864) (lf 1695823) (lf 1695823)) (node (lf 2105565) (lf 138001058627616) (lf 2105565) (lf 2105565))) (node (node (lf 1695919) (lf 864776894657298456) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 954862082686664756) (lf 16040468655) (lf 16040468655)) (node (lf 52232909905947) (lf 9150593984532266614870) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 138000521101360) (lf 3178785) (lf 3178785))) (node (node (lf 118209782145171) (lf 963886874261880856) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 136347898544234) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 7453151215494289850380) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777241) (lf 8264961085922410414108) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 954868679756480570) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040706222) (lf 1130494775867523092) (lf 16040706222) (lf 16040706222)) (node (lf 119856096296984) (lf 999900282413105174) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 11074117765) (lf 105560230330379) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 864785693971841068) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 8043735291414593568844) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3219847) (lf 134702523777060) (lf 3219847) (lf 3219847))) (node (node (lf 96767761850508) (lf 1008900880973791256) (lf 96767761850508) (lf 96767761850508)) (node (lf 11216124835161333678124) (lf 9150449850652492824628) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101305051) (lf 8412724223781565628506) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 134702925742142) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 1008926169741606936) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 864791191529979958) (lf 16711622839) (lf 16711622839)) (node (lf 65428391780391) (lf 138000118136840) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440993) (lf 6494019602851450667020) (lf 3440993) (lf 3440993))) (node (node (lf 123156108116112) (lf 864776897476165660) (lf 123156108116112) (lf 123156108116112)) (node (lf 1859779) (lf 116556688949306) (lf 1859779) (lf 1859779)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 981870490002604060) (lf 101165405175834) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1269899) (lf 117657073172566) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 112158642667596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 138001058676774) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 98964502642712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 954862085505450036) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 1117012562409291866) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 134706147213392) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 126450951569432) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 8412679167994082541622) (lf 12685058205) (lf 12685058205)) (node (lf 7449960523) (lf 134706147213320) (lf 7449960523) (lf 7449960523)) (node (lf 3391859) (lf 6272586620770541846548) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275619) (lf 8265123215508996046876) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 125351439925306) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 134700241289238) (lf 2040053) (lf 2040053)) (node (lf 954857688331354156) (lf 855785095410728998) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 286731) (lf 98963563118603) (lf 999910180299456586) (lf 286731)) (node (lf 125906229436549) (lf 1116978477548781596) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448843) (lf 954868682575216704) (lf 5436448843) (lf 5436448843)) (node (lf 2039929) (lf 1130525562596212762) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 9329049706) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 7084369478396991160372) (lf 3288719399) (lf 3288719399)) (node (lf 15101255893) (lf 1035944470984310868) (lf 15101255893) (lf 15101255893)) (node (lf 3490073) (lf 138000118448170) (lf 3490073) (lf 3490073))) (node (node (lf 954862087049461892) (lf 963875879145439256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 1026919678603984948) (lf 1499191) (lf 1499191)) (node (lf 193520556703776) (lf 1117018059967381604) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293515) (lf 12348882952) (lf 3293515) (lf 3293515))) (node (node (lf 6375612447) (lf 7896017197248293535772) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 9150611981338590085174) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 137998105182220) (lf 69826572574823) (lf 69826572574823)) (node (lf 94560952975371) (lf 6272586621870053474326) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 872488965) (lf 119856096297018) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 8486322023603420708908) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 1103492970118201376) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 1026906483658555416) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1026919677798334516) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224209946) (lf 1026938370301657174) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 138000521297968) (lf 3178789) (lf 3178789))) (node (node (lf 14362787991) (lf 1035944469373550616) (lf 14362787991) (lf 14362787991)) (node (lf 135802505322663) (lf 981884780365168694) (lf 135802505322663) (lf 135802505322663)) (node (lf 7047258211) (lf 134700106678280) (lf 7047258211) (lf 7047258211)) (node (lf 3359067) (lf 8781316788803793485836) (lf 3359067) (lf 3359067))) (node (node (lf 35736342700049) (lf 819740902544556060) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695649) (lf 105560230330426) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584211025) (lf 1130500273425743892) (lf 7584211025) (lf 7584211025)) (node (lf 136348770959384) (lf 8781505945485701529622) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 319495) (lf 112159515033676) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 918828889500385324) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 963882477557563468) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 1130514568150859812) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 94566456066072) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 8486421107193269551156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101305045) (lf 1008926171754922074) (lf 15101305045) (lf 15101305045)) (node (lf 3326257) (lf 138001460822078) (lf 3326257) (lf 3326257))) (node (node (lf 85232590957989897477251082) (lf 119854284357656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1116998273120780468) (lf 8486421108292781178934) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577847527) (lf 16845832200) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 8781415867995595816972) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 8412634117704157593628) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565911115702338) (lf 1117010363385823290) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 2007251) (lf 1130491477466808342) (lf 2007251) (lf 2007251)) (node (lf 85769423388683) (lf 828753601639006240) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 42334217805837) (lf 119853881704455) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1008900882047959084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 963886876946251860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 1130514568285077542) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 1008906378532012056) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 8486466143189543338036) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451407) (lf 1026943867457142880) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 1130534363252768862) (lf 3506491) (lf 3506491))) (node (node (lf 1279038238836817932) (lf 7517061144) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 9150548930943806783542) (lf 35738356244511) (lf 35738356244511)) (node (lf 13355938164155175485482) (lf 1103464381473275916) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 828750302298767380) (lf 3375481) (lf 3375481))) (node (node (lf 10773348923200854310916) (lf 981870489130188828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 126450951569466) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523817079) (lf 1130525562327777302) (lf 8523817079) (lf 8523817079)) (node (lf 94567328989228) (lf 999900283486847014) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886734902) (lf 122058139566174) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 7084360466799689891884) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436448781) (lf 8265123235300205346880) (lf 5436448781) (lf 5436448781)) (node (lf 25233924200) (lf 1103472079396962336) (lf 25233924200) (lf 25233924200))) (node (node (lf 647199) (lf 9329164394) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 16711950551) (lf 116556689178708) (lf 16711950551) (lf 16711950551)) (node (lf 3244315) (lf 1130534359763107882) (lf 3244315) (lf 3244315))) (node (node (lf 47830433718291) (lf 105560230330392) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 1035926877858742324) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564941984) (lf 126451354255462) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244369) (lf 5903624713299868942348) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 8486313007608072929308) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 9150620988537844842550) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826438291535) (lf 1130534357749841932) (lf 69826438291535) (lf 69826438291535)) (node (lf 3892510731) (lf 828752501456273430) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 1409392645) (lf 7114014731) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 864785690750566444) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 1035933474525855808) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 1130525562998865952) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 1116978477548142616) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 98964502691892) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 1035945569556414550) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 138002266783818) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 116556688949272) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 100063074795574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731139018789) (lf 134700509380616) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 6051225687487578062860) (lf 3539291) (lf 3539291))) (node (node (lf 87046200935750735069642768) (lf 981870486714007580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545760) (lf 981896874993221690) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856716849) (lf 1130507970007253012) (lf 62129856716849) (lf 62129856716849)) (node (lf 810733704162213916) (lf 6493974574551758274586) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1188963496369373188) (lf 116555346771979) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 954857686116761644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 1026932872340865100) (lf 5839151171) (lf 5839151171)) (node (lf 3457285) (lf 134701181108260) (lf 3457285) (lf 3457285))) (node (node (lf 10403094675) (lf 954862082686615576) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 7896161325630509187124) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 9150612001129799385178) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 138002265931850) (lf 3473717) (lf 3473717))) (node (node (lf 981870491076804746) (lf 123152819290136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629402) (lf 8043735279319965663286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 62129454243941) (lf 134703730999304) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457387) (lf 101164465651724) (lf 3457387) (lf 3457387))) (node (node (lf 11208532131) (lf 954848890023739420) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565911115702276) (lf 119854284357690) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2023635) (lf 1130494776001740822) (lf 2023635) (lf 2023635)) (node (lf 810742500255236140) (lf 101165807829024) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 112709673787525) (lf 119855223881735) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702989) (lf 9150611975841031946284) (lf 3288702989) (lf 3288702989)) (node (lf 1098999269653364884) (lf 981901275455766612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244303) (lf 1130525563401519142) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 100064014286872) (lf 46732801187861) (lf 46732801187861)) (node (lf 819754100241744018) (lf 8265123228703135580212) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025195735) (lf 1035951066711900256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3350935) (lf 101165002031112) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8456634392) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956063) (lf 981884781439172662) (lf 69823350956063) (lf 69823350956063)) (node (lf 876589) (lf 1130493675819008012) (lf 876589) (lf 876589)) (node (lf 3506553) (lf 6272640663966070390804) (lf 3506553) (lf 3506553))) (node (node (lf 99517413499043) (lf 9150593952646429409308) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 8456585274) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800679) (lf 1130491477735243802) (lf 8523800679) (lf 8523800679)) (node (lf 94566456066059) (lf 7453277332776530870314) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1597573) (lf 100062672109579) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 8412526040109193527340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758972044) (lf 9150566950839874437184) (lf 13758972044) (lf 13758972044)) (node (lf 2105595) (lf 1130496975696117792) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 774704900767711256) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 819754095744565300) (lf 7449600047) (lf 7449600047)) (node (lf 2040021) (lf 9150566962934502342742) (lf 2040021) (lf 2040021)) (node (lf 3391773) (lf 1130507971886301232) (lf 3391773) (lf 3391773))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 98964503085108) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181459523) (lf 126452293828710) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 6493920523659648335884) (lf 3391829) (lf 3391829))) (node (node (lf 35736342749213) (lf 810733703289798684) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 100064014712886) (lf 106115691389105) (lf 106115691389105)) (node (lf 110621361578709332299202606) (lf 1103469879568367636) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 116553869885451) (lf 8191120063133374562326) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 4630683653) (lf 9329049658) (lf 4630683653) (lf 4630683653)) (node (lf 11812520100) (lf 7896071249239915102252) (lf 11812520100) (lf 11812520100)) (node (lf 16040845519) (lf 105561572851776) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 1130494776941264932) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 94561892663320) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 8265006135112823734324) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675162) (lf 117656200757334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162411) (lf 16443179112) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527668744) (lf 1035945568885194776) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 16376438948) (lf 134701180551176) (lf 16376438948) (lf 16376438948)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 85770363158556) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 981901273039798330) (lf 1597507) (lf 1597507)) (node (lf 62129454063665) (lf 1103503964429336596) (lf 62129454063665) (lf 62129454063665)) (node (lf 954848892238331932) (lf 6272640667264605274138) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 221195) (lf 1117009265149542484) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 963864885774172204) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1035940071595622476) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 1130496976098770982) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 1035926877187244056) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8486457135990288580660) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 1035947769519194202) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 1130534361910591562) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 125351439925272) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 954863184077553718) (lf 12953559221) (lf 12953559221)) (node (lf 1621357445551800420) (lf 134705073340424) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309935) (lf 6272568606372032331796) (lf 3309935) (lf 3309935))) (node (node (lf 11476983971) (lf 8043744272225569259548) (lf 11476983971) (lf 11476983971)) (node (lf 1892567) (lf 123152819290170) (lf 1892567) (lf 1892567)) (node (lf 1859795) (lf 1130500273559961622) (lf 1859795) (lf 1859795)) (node (lf 94567328596012) (lf 828753601907441700) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 112711552835717) (lf 1117015860944044043) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 8486529211176512684116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195157) (lf 1130534359494672422) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283283) (lf 119852807700504) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 9150566944242804670516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269373646) (lf 123153758896224) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506497) (lf 855771894291628040) (lf 3506497) (lf 3506497))) (node (node (lf 8117288054694580748428) (lf 8043555121041219354652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705567) (lf 8486511180285328752694) (lf 69823216705567) (lf 69823216705567)) (node (lf 827469) (lf 1103478675124649996) (lf 827469) (lf 827469)) (node (lf 3416479) (lf 7010528441314304147476) (lf 3416479) (lf 3416479))) (node (node (lf 11611185285) (lf 1026906484464451612) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 8412634137495366893632) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 1103478676064174106) (lf 7986798647) (lf 7986798647)) (node (lf 954862082686615563) (lf 1071957878195994672) (lf 954862082686615563) (lf 954862082686615563)))))) (node (node (node (node (node (lf 548869) (lf 1026919677798285323) (lf 122058139484228) (lf 548869)) (node (lf 99517413499013) (lf 9150620974244193681436) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982089117834) (lf 954868681233039424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781943) (lf 137999044608026) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980976582794) (lf 126451354222603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580074636) (lf 94566456623148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038163) (lf 1035944469642133588) (lf 14967038163) (lf 14967038163)) (node (lf 3326231) (lf 138000118349866) (lf 3326231) (lf 3326231))) (node (node (lf 810733704834072708) (lf 136347495383064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 1008905281033994292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556818512) (lf 1035953266137808996) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 12348588040) (lf 3342661) (lf 3342661))) (node (node (lf 2214846491) (lf 810733698726395932) (lf 2214846491) (lf 2214846491)) (node (lf 12886466734) (lf 8486529194683838267446) (lf 12886466734) (lf 12886466734)) (node (lf 69826572574827) (lf 1130507969470382092) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506559) (lf 999900282278887444) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 116553870163979) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 7084369473998944649260) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 9150593972437638709312) (lf 5436465227) (lf 5436465227)) (node (lf 2105533) (lf 1103486373048336416) (lf 2105533) (lf 2105533))) (node (node (lf 113261375783050) (lf 954848888546885656) (lf 113261375783050) (lf 113261375783050)) (node (lf 11745452199) (lf 963869282075623476) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1008923972731666518) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 1103503966308384816) (lf 3244321) (lf 3244321))) (node (node (lf 12215050386) (lf 981901273039798296) (lf 12215050386) (lf 12215050386)) (node (lf 105015642841255) (lf 918834384642457654) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007331) (lf 136347898544240) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 666609716033650700) (lf 3408215) (lf 3408215))) (node (node (lf 35736342732817) (lf 819740901202378780) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 981890277923356730) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407076245678) (lf 1103475377126588436) (lf 131407076245678) (lf 131407076245678)) (node (lf 123154631229464) (lf 101165136936982) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 11074183301) (lf 105562445267008) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 864785694911365164) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 8412670172889455689804) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227907) (lf 138001058660388) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 1026915279751708696) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 864790092957876276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832853205) (lf 1008926170412744794) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 138001460625470) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 1026940568519524376) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 9150449851752004452406) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238713586335782) (lf 134701985955848) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490145) (lf 7010528436916257636364) (lf 3490145) (lf 3490145))) (node (node (lf 123158188531868) (lf 864776897878818844) (lf 123158188531868) (lf 123158188531868)) (node (lf 14161633475) (lf 981902372551442490) (lf 14161633475) (lf 14161633475)) (node (lf 2023669) (lf 1103466581167652886) (lf 2023669) (lf 2023669)) (node (lf 1008892084880637959) (lf 999900282681540634) (lf 1008892084880637959) (lf 1008892084880637959)))) (node (node (node (lf 1400971) (lf 117655261069323) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 981879285223211052) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 1103486373450989606) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 100059450884120) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 8043744285419708792884) (lf 3959840803) (lf 3959840803)) (node (lf 69825498701903) (lf 119855224062042) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391803) (lf 138004682096720) (lf 3391803) (lf 3391803))) (node (node (lf 10477894764999764770828) (lf 126451354222616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 8486466144289054965814) (lf 12684992669) (lf 12684992669)) (node (lf 7449960491) (lf 138004682096648) (lf 7449960491) (lf 7449960491)) (node (lf 3506547) (lf 6493947549655459119124) (lf 3506547) (lf 3506547))) (node (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033081294923) (lf 125351842578490) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 1130514567211335702) (lf 2007269) (lf 2007269)) (node (lf 963864884028997643) (lf 101166210383910) (lf 963864884028997643) (lf 963864884028997643))))) (node (node (node (node (lf 286739) (lf 1116991672963498036) (lf 122058139484240) (lf 286739)) (node (lf 8412526040113556504708) (lf 85770363551772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 8412679173491640680512) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161192) (lf 134700510019610) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 253963) (lf 136347495776267) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 7527091336166825705524) (lf 4228259887) (lf 4228259887)) (node (lf 1761493) (lf 116555749605460) (lf 1761493) (lf 1761493)) (node (lf 3522841) (lf 1130525563669954602) (lf 3522841) (lf 3522841))) (node (node (lf 7822230220957683957892) (lf 1008911876090232856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 9150611980239078457396) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321377) (lf 125352782151780) (lf 15101321377) (lf 15101321377)) (node (lf 3342667) (lf 1071961172301299720) (lf 3342667) (lf 3342667))) (node (node (lf 2080595991) (lf 8043591149838238384156) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1026920779055136822) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324327) (lf 1130525561656688652) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567328481304) (lf 6272613643467817746454) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1409359877) (lf 125351036928011) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 819749697295401004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 1026926275673751616) (lf 7449731147) (lf 7449731147)) (node (lf 1153058959936684220) (lf 1130514567882424352) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3288473613) (lf 1035913683047514136) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 98963160514612) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 9150611998930776129622) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 1103512762401538096) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768341) (lf 116555346771992) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 1008906378532044854) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731139264549) (lf 137998641561608) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391835) (lf 5682272791614206427148) (lf 3391835) (lf 3391835))) (node (node (lf 53330676293657) (lf 864776894657544220) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 105560632983610) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584210993) (lf 134702523645972) (lf 7584210993) (lf 7584210993)) (node (lf 774704900767711243) (lf 999881586957123606) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 9739988966106397196292) (lf 112157702848523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488291) (lf 9150503889449974857772) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107603027) (lf 963882477960216652) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 134701180911652) (lf 3318163) (lf 3318163))) (node (node (lf 3422740499) (lf 819754091852234776) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 918833287546896436) (lf 11879702701) (lf 11879702701)) (node (lf 15101305037) (lf 8486529214475047567450) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 1103512763341062206) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 119855223881752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115755) (lf 918834387058524214) (lf 34638576115755) (lf 34638576115755)) (node (lf 16040911015) (lf 134702925594632) (lf 16040911015) (lf 16040911015)) (node (lf 3228009) (lf 7010555458514021908492) (lf 3228009) (lf 3228009))) (node (node (lf 2885984291) (lf 8043735265026314502172) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 1008926169741606970) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2007219) (lf 1103472078725873686) (lf 2007219) (lf 2007219)) (node (lf 85771236016156) (lf 747685504442744864) (lf 85771236016156) (lf 85771236016156)))) (node (node (node (lf 80999653353768227677749252) (lf 119856096428122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 8486529189186280128556) (lf 3020251173) (lf 3020251173)) (node (lf 186922681532436) (lf 981901274113589332) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326221) (lf 134701315129382) (lf 3326221) (lf 3326221))) (node (node (lf 29138736029701) (lf 1026920777309929496) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 963869283820683316) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418639) (lf 1026943867859796064) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 134706147213416) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305586188) (lf 136347495776280) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956091) (lf 963870384271835190) (lf 69823350956091) (lf 69823350956091)) (node (lf 925803) (lf 1130485979237498892) (lf 925803) (lf 925803)) (node (lf 3408249) (lf 7010483405318030360596) (lf 3408249) (lf 3408249))) (node (node (lf 11611185315) (lf 8412724189696705167388) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 126451354222650) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 134700241584150) (lf 8121147495) (lf 8121147495)) (node (lf 94567329038380) (lf 101166210678822) (lf 94567329038380) (lf 94567329038380))))) (node (node (node (node (lf 1138821) (lf 954863182198259723) (lf 1071978769453793374) (lf 1138821)) (node (lf 10846928735012479320070) (lf 7822230229749414133804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167947789) (lf 8412697187890150195264) (lf 5167947789) (lf 5167947789)) (node (lf 17249018041) (lf 1103473178908606496) (lf 17249018041) (lf 17249018041))) (node (node (lf 647215) (lf 136347495825419) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8264961099116549947444) (lf 7449468971) (lf 7449468971)) (node (lf 2040023) (lf 8265123247394833252438) (lf 2040023) (lf 2040023)) (node (lf 3277083) (lf 134702523875376) (lf 3277083) (lf 3277083))) (node (node (lf 30238650343447) (lf 105560632983576) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 9150620987438333214772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 1117019159479009382) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 6051198665889813790732) (lf 3293521) (lf 3293521))) (node (node (lf 6375596055) (lf 810733701947621404) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1035927978309894198) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826438291503) (lf 1103464382010146836) (lf 69826438291503) (lf 69826438291503)) (node (lf 9328607256) (lf 828753600967917590) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 2483134469) (lf 9329000506) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 981879282807029804) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 1035933474928508992) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 134700912672800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957257) (lf 85770362912792) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 7822284277342989189172) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066907) (lf 9150621006130030886998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 16443179088) (lf 3260711) (lf 3260711))) (node (node (lf 1261025489527685140) (lf 981902372551442456) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16376439010) (lf 137999044263944) (lf 16376439010) (lf 16376439010)) (node (lf 3162463) (lf 6272586616372495335436) (lf 3162463) (lf 3162463))) (node (node (lf 87046201075363972919820304) (lf 1008892084880883740) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595480224) (lf 112157300195386) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584161873) (lf 1130514567077117972) (lf 7584161873) (lf 7584161873)) (node (lf 819740903416971292) (lf 828750302701420570) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1188963496839159814) (lf 116557561544788) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267570048622602) (lf 954857686519414828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 1026932872743518284) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 137999715991588) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 981883680853491736) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8043735278220454035508) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738461) (lf 1026940570264436826) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 1130525565817438282) (lf 3506485) (lf 3506485))) (node (node (lf 119857237680266) (lf 1117015860944044056) (lf 119857237680266) (lf 119857237680266)) (node (lf 1414164371814563866) (lf 8265096208204882935862) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66527500755045) (lf 138002265882632) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162479) (lf 101164465848332) (lf 3162479) (lf 3162479))) (node (node (lf 11476967587) (lf 954848890426392604) (lf 11476967587) (lf 11476967587)) (node (lf 1892547) (lf 1117012562409111610) (lf 1892547) (lf 1892547)) (node (lf 2023603) (lf 1103475377260806166) (lf 2023603) (lf 2023603)) (node (lf 819749693805658123) (lf 999900283084193824) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 95118293082253) (lf 119856096591962) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1026915281496997932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1008922871877861460) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 134701315325990) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 105557411708952) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 8412697181293080428596) (lf 1482805) (lf 1482805)) (node (lf 123710025195727) (lf 1035951067114553440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375425) (lf 720658405899026440) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 981884781841825846) (lf 34638576148527) (lf 34638576148527)) (node (lf 925797) (lf 1103473177566429196) (lf 925797) (lf 925797)) (node (lf 3539321) (lf 828753600833699860) (lf 3539321) (lf 3539321))) (node (node (lf 125905692565667) (lf 1008892086894460956) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 136347495825466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 1130493676758532122) (lf 8523800663) (lf 8523800663)) (node (lf 819754097556504628) (lf 8781442906086034505770) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 1204363) (lf 100064887128118) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 810742498040643628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027404) (lf 981890280339488832) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056413) (lf 1103478676466827296) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 810733698323546136) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 819754096684089396) (lf 11879702699) (lf 11879702699)) (node (lf 2040033) (lf 8412724221582542372950) (lf 2040033) (lf 2040033)) (node (lf 3440925) (lf 134701986119728) (lf 3440925) (lf 3440925))) (node (node (lf 84023517438318590189256710) (lf 1035940071326973976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 1116991671688364084) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 1117019159881777254) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 828743704692031500) (lf 3424597) (lf 3424597))) (node (node (lf 35736342749209) (lf 7084369465202851627036) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389089) (lf 1116992771199991862) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040902862) (lf 1130491477332590612) (lf 16040902862) (lf 16040902862)) (node (lf 116557561364504) (lf 855785094336987158) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 4630814725) (lf 136348770959418) (lf 4630814725) (lf 4630814725)) (node (lf 12349391012) (lf 8265006130714777223212) (lf 12349391012) (lf 12349391012)) (node (lf 62128917192783) (lf 1116998268758130752) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303889002688) (lf 1130496975964553252) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805715085) (lf 864785690750451736) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 8412580087702768582708) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029609626) (lf 1117010363386036310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 134706147819630) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 117655261069336) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 1892455) (lf 137999715434504) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 828750301761896460) (lf 3342687) (lf 3342687))) (node (node (lf 123708011454621) (lf 7822284264148849655836) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 1026937269984591930) (lf 5033730115) (lf 5033730115)) (node (lf 974931) (lf 1130525562193559572) (lf 974931) (lf 974931)) (node (lf 963856091493089308) (lf 828753601236353050) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 352267) (lf 981902372551442443) (lf 352267) (lf 352267)) (node (lf 95669055742090) (lf 8265123224305089069100) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698602707) (lf 112157703094348) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 1103478676869480486) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 98963160465432) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 954862084163272756) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 119854284488794) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 138003608223824) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236565) (lf 125351842578456) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 954863185017077814) (lf 12953559213) (lf 12953559213)) (node (lf 1621361843598311524) (lf 138003608223752) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342703) (lf 828744804740546580) (lf 3342703) (lf 3342703))) (node (node (lf 12013887651) (lf 8412679153700431380508) (lf 12013887651) (lf 12013887651)) (node (lf 15503909059) (lf 1117015860944044090) (lf 15503909059) (lf 15503909059)) (node (lf 1859763) (lf 134702523662358) (lf 1859763) (lf 1859763)) (node (lf 864785690750451723) (lf 6494019617145101828134) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 112711552966797) (lf 125353654567012) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580123812) (lf 94565517049900) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1540295949585891350) (lf 1026937270387376212) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3162391) (lf 1103478677137915946) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626117) (lf 123151745237016) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 981883683269722164) (lf 169328347742228) (lf 169328347742228)) (node (lf 123160269340878) (lf 1117015860944175200) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522881) (lf 101166075904008) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939732) (lf 8412490002516081475612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96111964126363120197550110) (lf 1008906379203444790) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 827437) (lf 1130500272888872972) (lf 827437) (lf 827437)) (node (lf 3359103) (lf 828759098391920660) (lf 3359103) (lf 3359103))) (node (node (lf 15369347237) (lf 9150611967044938924060) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 8486421113790339317824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 1130500273828397082) (lf 7986667575) (lf 7986667575)) (node (lf 954862086377865268) (lf 999903583229689918) (lf 954862086377865268) (lf 954862086377865268)))))))
set_option maxRecDepth 524288 in
private def p29986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442e04c869322131dec339510785460e8c1c3414182823b02882c387014e0e3421281b30132439435250ad8c3629960328156828343ec74a8a6514ce38ec0a08eb1073a0e141868321063e37cc73e804b03a60a4c11b82171cb6359c3588031016604cc320865d009d299e1cf8386828343ec74a814104ce396c1348d95008a018c1458a650c3638ec87c8d67215a057404090db02ae0c34190831f1c2637cc73e80cd03a6299a856c38b070e0c8418f838d1be639f409990ac94cb050487d8e95013a028415682a31cfa3ac413382691cb63654022808102ba29941c2838d073e38ec6b390d5a15a04d40998dc51be6434e0698126a15b02e487c804d03661a9c324866100ad299604e80a121f63a540a082a31d62099c72d82691b2a011404082ad1cfa074c144830d064237cc6b390371c7605cc0bb8a64a06f013410b86b10c82197405a90f914ce04cc001804e94cf0134099811d042e1a0c3ad86b694cb384c066818f009a37146b38131005e02d43f4c11d009e1b8e33f864b8ef219720a0c7e9070a1b8c30d864b14ce1fa41c382ad070a050487d8e950bb617441b48df3066e434c1a285f714ca18d43f9d03120591fa61c690fb1d2a186c3258a3714c209443f4814100be441c15191088c971fcc3254a899c76288e1cf8ec08c970e1437190fb1d2a192c1c382ad070a2a0c51d814121aa42b42ed85d11be60cdc8698345067e114c5448a230be240b417090370eda1e043b147f3a1f63a5432587f321fb0e7476047f3871a43ec74a8a3b150609443f9805f0282442287dc06721f5192e87e838d0c96050402f910500be05041c5830d065639f402681d30526085c35a86490cea442c0a082d9074638ec88780a7084a443404c510f9c76188430f806300ca36540c08e1302c21ec2886c0bb1dcd442e1c69109a1da3ac2882c289055a0a8c73e8eb1009a43b287ed0fd0c97050430d8df30c963bb48848387014a0aa42808e9508ee434e88280c7019a434a884cdf3009605041c6910705120a8c1548eb11d2a017c876464b9be6012c0a0861b21be13ac86e8061094e384c032815b21f6031c74a9105071a192c883c38b06823b02325c0650c36055c0a0809d014a0a241518eb10c9643ac71d80af02e63652882c04b070a0e1c1868289055a048c73e91038d0a074c10b91018c9e1ae286ec61b21b943fe35c80990c9e19e287ec6e3070943c630d90f0a1f70aa412f4141a1f238ec0a08e13031e37cc7608321073e0e120a0d0f91c76023c045861b00ca055c0b8815d02e637146ca803500de19ac32286c521f238ec049808b02820e1c1c683a305863ac287cc61b030e06247098df321ef019487850f383a6085a0a0c61b0142029415682a3055243cc73e8eb11d2a3bb40e984fd02820e1487b8e1302b6036c6f981890a1e38ea87bc18f21eb1b8c6f941418126023c045861b071a43d41618e130d86061c3208e3b0d7a06fc1298147028225f287ac61b02ae056c0df80db1c7606246f950f38c36065c0c98df31c2643c606d815aa1df0e34876d0e31dcd43ae16190e98132439e36190e58ef219c2871c61b017a0b0c36186410ce2026421390dc8c97186c05c82c30d861b24320864b0ce21aa404c90df1dda13f428181b702ba438c0ab8e12a1c705740af81611b8a3654870c0430101437e30d842d21bb417476e50db813a0e2a86cc3bb070d435e818860ea1ab17642e48536a1a7433c70950d18ade2a12867c61b219b01940ad50358bda40d2371c3211d81196632c86e2a1970bec847d08f0dc9432623586578e42184c32b8774a18f17b485e865b8cb61dfa862c1a50a11430e1aa85c3095543060a28168a17f1c8417086570dae0bea85ec5ed0c6d42ee3b790b98efa1b4285bc76f0c2542ce2f590b28cb7196c3b68612a16b113423550b385d60c1a858c0a509fd42be07382faa15b29cc2b78a70a157170c17d50a98bda184a853c1d9005142960d58508a14706bc28450a18cb61bda84fc509089a1d1438f846aa13b1d1c32b86fd0725426e22784aaa13317e431b5097835e0e4a84ac6f70db71e0436d50938e3a1df43a146d383560e4a329c6d30726194c37d50918efe423e3c086cea11b0b7c17d508b82360c62844c69f0e3f1dcc38f472d8e5a1e0434d468d8cae1a32843c71b210b1e0439650838ca61b7c18c50818e361c963c08724a0ff1a7c83ec7730da541ee01180250a5141e62ff9077823611f283ac5d90b9640f2160c2c1035a0e5a839c2a704b941c6269841aa0df141c836c7710ee61d12835c5e70a6d41a62fc8371062d419e2268468a0cb0aa412e505f8872417a831c48b090e0392830c4cf038941161e09044a0bf120427c505d80d210cc1e08406a0b717ac1a3835d0609416616390578d6241563bc86c2a0a70d7c3175051813e0712827c75b0d05076e051802883b307640ed85e2a09b10f4053446581b2119239bc7790e6d412e2678422a0931de43885047854a169a822c06908660ffa821cd57094e357a820c5eb040614f281fc4d706ce18ba81ec3612077135c31750398a9e408281bc5190b8940d630890338c6a40c63b6902f8f021dfa816c5f10c2540ae0718154a05317cc309502788b611740145025a04a15d41018b1aa04b07fc1018a20a0470b941b58352a0430774153822ea03f136c80ec4530951) (ReplayFast.packedGroup 6 0x13433986750c8a1924349870b0d6a087410c830d001e004c86d838b02960fc4050815d081201b40438d7a857f44dc89d814114460a4436582bf0eb215ac8ab8df910da39d28abc05f009a074c88b915584aa1acc8a9c77b0d7d21b60a086cb14460afc3ac856b0c3617642e884a70aa633623acc05f226e186c82e913b1c1239b476b819303a610c48a99036857f017c89b861b20ba44ec14887590b6a0afc4368e091cda3b5c0c9804d222e10c487f511ba2361ad2436c61b0ad63b7c8aa804d22ae21b28aac42f1dbe017c8aa86490d6a445c7385159837e0eea8aac6750132064c7054759a26e44ec1489155085e15ac2cc87590c921ad48ac8e7522b7013488b51598c36222466f911722af129c6fc515580be44dc30d905d22760a447048e6d1dae013488b843103261ad432486750132454e05e8ed4a26f10e489b4ee39dc634528a8cd150aee341282cce6d1aae445c05a9058a29f19c43bc8668a297019c154825f22960b5a8a6c6750131452e03182a904be0e2c13d83210471451e32782c6a287072c131511783a60862511ca231a9202dc75250f182ee070a771c24d17dd3ab6310861d0bb6174419b83bb0709288e77180630d9639840a09143228e3a0451180a521e2445c75650f183a60a6c026861b227637fc878821920ba3a842b591371d5245262538ce30b1a337a89bc61b228143c689d8dff22720a6c02686b50c9219d404c90f10326388489b8ea894471b2c73081411dc6451c74081d300c6450c89c829b009a176c2e8838707160d041868a23066e085c053913b0d6a37fc32486750132064c21c8ea8a28f018c154825f04f60e1c1c583410471450e02e805f1bfe3a0486782a9227f008c1314eada2720a6c02680990cea192435a913f061a0e2c1548e8103a63ab289fc04d042e43cc0e58e810552098a88bc06321e2445c89ed0f51c413b8e0a091390d96398414d804d0c360b5c6bf90fb00b63a047718385227a44fc04c838b014202948788e212286377488b8197215a3aa48a2c1bf09f943c60c381891bfe43c46ee51438c3644ec6ff81931d5245062458500a27f074c14d804d0cea192435a8ead84321504756513d9dc60e146bf80ad1c420e7c74c4ee38d9605047718ea4a273186c217905d1d413b8e73082d721f63a040e9829b009a0c3410b86b50c9219d46bf805b016210ac04c8ee3227637fc0c981871d5244e4710513b80ca43c289cc439226f186c89ac50f09f93b8e2ed85d1066e37741a08189032e0e1c7108ea9013a2a1e28781c88d97050415686cb05ae44d41c3838b068208ac74c8d8304d22a1c2da85b31dc52a1e53d8a7f0b1e2a1a890c05f04d202bc89051358d960b5c87d82ad1d060c7c1c55133818e03348678dfaa2634174704512f809e000c08e42c9817a10ac164512d80de0b0c335912b8ef61b12723cb35146209345cc46cb9c8e08cc3655119a2320262894c76b0d01449e6208c390b1e30da892c68122371dac33a51198cee413c08e46cb855a288c723806321de0504310861d070e0e2c053838d07760cac87a911b04ca4462164c0990b6a19e4164864f8c9e1b2a891d1231c1a065c6e45123831e064c6f651218522186c16190eb0d86002402586411bb21af482e82550ad6379a88fc05d00be37ea88ec0bd016a356a88dc1d5008a18842ed85d90b92438418385378a6e083a723c2ad00c643bc0a086210c3a0e1c1c5838d063e0cac51183bb014e43d472391199d06378474c8e03052e063c02e8425009643ac05e8eb8a22f37fc0c78ddca22737ec0c78dd89c8f3a648898e46a1c3018c0bb90e0a227099c74150fd8ef219fa87cc04b006202cc09990e5809e438e04c90d9a1ca197234bc75b0d2d288e310861d017e43620a0c6210282438c0318a2300f60ab487e827f21df077413150ed873a0c7c1c2407b9446396c73e81cd009a0504132862100f6022c04990f91c76441c758827f05520e2c1c39057861a0e3482b407b828201ec75882a321ab0b4c1c3407b9446396c73e81cd21c6018c0a082650c420ad413f82a904c6008c8678e1300ba01ec81b80b91c76299c760407b8552438c031807b084a029a81bc28d009a02648758675071a19241c286b5061a085a544d0f3071a0c341c24a23a1c6050413e8eb104f63a54145805f04ca288c0ae90ad1c262a24156838b070e0cac1c68df30096063c8764a899446057403d8ec1151238ec1cf81c29513438c0a0827d1d62359c13d8e951cfa0134145805f04ca43e481b90ef0709192e32586b09447288c18690e3028209f47588d67016a012486a8e3b04f63a54145807b15120e1c0e182ad02ee39f46e290f3005e1ac4320865d009e3b0409883211be52a2686a8a88a1eb05cc8564a23a1aa38ec5118384a1ab359c871814122260ab473e827d1d6240dc1c2838d21a940de871814104fa3ac413d8e9503a60a2c186903721e9415e1619057042d44563bc86b0a227066c871814104fa188430e838b070e0d041dd50fd854643f41c351118ef61a4a871c14105ae0a8c1c3814121fa0b5e3108283050e019c15490e280f70504310809b013a0e1c16b807b0506443e14390e383ae098a03dc141013a0e1c16b8eb1071a436c04f809b04ca188430e861b00f602fc2018ee71c760eec6b38edd21f20c7c02480611cfa0a34871510d8296)) (q (ReplayFast.packedGroup 6 0x416c5a15177a27645d42e485d922ee2a6c5a1834b173617b48be917f83ce14e45c4517d85f245ee36c87010eee184a8bbc5c90bb20d0429c857f185945d62e485db0bb217445ce8335067608cc29c857f1a1d0ba631085c90bb60d541ab82e905ca0b84123867d173a2c7419f83072226381458991748cfb19f46a88a231a6d19f630d91771c0a019489d8de322f638a40ad90f501aa361c6da80ab026219f28bdd13b1bc602cc099867da2f20124027865d0cbe1de43bd86b10cfa43cc73480f71b0e09b41348e4b04623a7207bc0650c3605646da80f702ba055a0acc0650c3605628bcc0650c3600b40178d871b6a056606a817502b145de5898a2322eb0e1c701917386820d1c54d4a239626188430f861b00ca444c0ab913304d60e1c511806b030a441c74c4b1385620a8c0364a23a276444c31085c90bb6174451182d1073a0e2c183833704562c6c2d08b1322e316340a04a238c4218745118d7f056243d413583baa26744ec2ed85d1056a01b4158826b071644cc19b516f85ca0dec1aa50e1817e43828b6c1330262367c87a8d6a8eff1e043bf90bca2d719f43bd865ea2d337ec2b58e08a087410c69b516788820fac76a5165887a16928b1c2b500da4586158915f887616928a5c28b051a39728a2c53f0b4144ce11585a0a25710b48af512786420e2a889c0d5219d416671781891bcd40de19081269d5b3ab46e481871b993b8e70e8187031237ec89d8dd89db7095404c91090d7d35d63bc86bc95132a246ba8d7a9d27186c82e8e889c7f019c154825f04c609940e590369c7b1dac35a4e399bb236a46a28d93826204726c1c0b5015e34aa544c27104d238fa328c6a70c931dac3304645809a38f2043c56b1cd901b6365861b010e457c30d905d00d9190605e809880db01b40438eb480db0134043806d0282288c14886cb0bb217442a981471bce355c76d85b30a82259c0998e2f14ce0aa47448ee320b115163c086e484d70e1c1a0838a828f186c82e408794461b2c0a08651028e021c2b58545017209ac1cf864884d7194404381d3028215ac026806114460a441c2830d21e61acc32286bf04d609522a2c141010e15ac6c181470ca210bc0308a2305221b2c2a28189031e19041348649073e17642e885530da20af468a85411b2643d470846d1986a449c2c68c3c8c83074c02682550d7a1afc32086450d861acc54482c28c9317642e885530da238e22a2c1d3009a0a4481b809904ce19c433a86410c921b0c35a911721e615142a0830d061e0e141c6834b068e0b2c2c68b1d1a4a0be416bd0bb0c21021e6c18651028210bc0308a2305220b5c87d8087222638746a2804d0312026433a86490d6a19c4320865d0266013c0028e930a820862889c141144601b42178651028e360c16b808721f644cc02682910d9617642e88a67073e02740528385061a070c0ae911302e236a42a98e931a8a16cc2a0813112cd444e030861b222637ec04c86730cea191432486930d02052c09184a708ee14047474087a1f6021a16bcd830ca201340a0842f00c201b4511829104ca0b5c8958e931a8a16cc05a90e90312444c87a8e1ca2570b5c03182651b0619440a0842f00c201b451186cb0552098c16280230396433c7569037224302e405a8d3a9d5b06240c78df49b0719440a0842f00c201b451186cb1b06376403382a904be098c16282650046072c6e690cf017237240c390369b0715ac6c14df18d7e44ac1634d838bb217442a98df10da316cc2a08d14828f01b46f086cb00da3ab416280a50ba2176c19b8385028e063c0cb861b1c061b4475d41478d9601b475682c5055217442ed8337070a0e340a0842f14463a0c8908d8321ea380c0a086cb00da3ab416282a91d0615ac328842f00c2288c1488eb9017a16d40a34d7584ce35d273ccb9d173216345c846518d9619447324e3d805e013a368d145215919460a086cb144601b471e8e5d0ad60da48a58e19073e0e141a2833f0bb217442e485531cf216cc68a8bf11a422c6c893855705c20e4c68586f90a7219440f186d105f1452e0a086cb144601b471e8e5d0ad6375473c85b31a8604cc4b64e3d9baa10bc030829100ce0aa412f8263004607bc8678e3d1bf2063c1628e1921f2350a162c5db0ba2299c19b838a80db1b2c8a586cb0c360b14036915fa0ba39b28a4c77b0cd543a687482c680db050403682c50c36150482e8eda828f074c026861b19be2fc48af81470c8202643618675059619241c686b5070a1d6618690f2858b44ec03686cb02820b146fc85411c210b160a087590ad601b436582c5229244dc73a51498c364522162c1410eb244ec88f8a2304d60b128afc6710d7a02640a38258a2bb44dc76f42c583a601342b5829104aa1af435f86410c8a1b0c35990f3061a0e141c685af05891d6689d911f00da050451182910d96186c72e8dfb009a417489b80871d123a3c2178193094e026433886730cea190432286490d861c2c35a8759042e0c341c2838d059621b62c6858519c51d6630d905d1d1210bc00983f70b0a163c67342bf808a0202036d13b0282288c14886cb0c36417489b82bf229639747478dfb1d1210c40308087009a44dc747819300da02648758675071a19241c286b5061a0872036d1371d1e129c0c98061009a01b404c8087817a3a32036c26500c2) (ReplayFast.packedGroup 6 0x384429c8d250ab6343a173c2b30cfa381451182d315120b3c2ed85d10da208ac19982e71c211b462d086d11c25288e33e8e05056617242ed85d90ba22a0c1b7837b148628bc1a08a7f066608c41158e110a7229e42aa8a708cfb0acc2ed85d1227619f411a833b14462a241698e4395060dec5174a8995120dac1bd8c3c95132e741b78b42944717642e4867d046e14e489d85db0ba208d419d8e4b1d9a0b9c51185331711288e15982b505ca2a241aa42e78bb2172411b8539144608d42e88a43185a0b3c61c855505ce30d2544c39121421b92511c2d3069629fc538855b150119f689d82b30bb6174419a867d05a62a0c5118a2e8cfb176c2e88335056619f45a18c3d14470dec759467d8bb6174419a82b31d660dbc1b58b9c8567176c2e88bf514720b4c1678bf1175a0e1c159913b0cfa0cd474c467d97e22fd42e485db0bb2174411a8237067614e45998be506e23b342aa8bed05cf457c2a942b397ea17242ec8e0506e22ccc7018237068a384429c8bf30ab62f9207bc5db0ba20b9c5fa80f716260acc89d870d04d60cdc1158bf117da16848b842b381ee0acc1738e03220e37d458991270cfa240a07bc2b305ce2fd42e485db0bb203dc7028e03046e37dc29c8be503ce2abc82d833f175a20ce1b88b3281ef2fd42ed85d1227603dc19a8b33144620cc5d64a23906e186c5e98bf50c42187c30e83b505a20b645f8815721ea029c0df8bdb09be3aec21a841f1d7211045db40f7a2760ad45fa85c90bb617642e88235046e0cec29c8b3317ca03dc5d6834b068e2fcc5578e5717e103de132853722760dc41c88de31d0a39a437c8293061e42e407b42b385ce2fd42e485db0bb2174451182b3227645ac5448e9d22ee2eb41b88b3306760cfc1198aaf1c8614e40f38be4a2ef099429b8e812276377474e916b0c4218741a083b71666460c18882331cc12a268b582650a6e188430e9181175a0d041a58347076e2ccc5f98aaf05be43d454481e322ed461685d82f8a3030af45f8516ba2762fd431085db0ba218741d98335175a3a66599883386e23aca159ce031bfe0b9c5118e05106e2fd413286210c36187474c809d014a0acc6fb826704e237ec6b882610556006c70980810c62383427e8bf1057a2eb40df83b685670b9c5118e051bfe3a6441b8265046645ac6fc80a51c0a37fc1478835106637ec15981d304b21b043b586b522ff445c8bac53f0b3d3a6614782e7106a20dc419826504be37ec1338df7046637e470881d304b21b043b586b5222e14fc2a085a11c25288e58982e91c06299c89389031bea19f66e481331a6d0ba6589913304d63a62173c5db0ba20ba437287810d9e0b9c589867d22ea44ec38683370456288c2d0806c94471c341158b130b92176411885390b4205048c08a2322e6079c682858d1a1545d633e8e02958317dc27286368cfb0b9c589826a85cf2b0417382e90dca1e0437b867d1d3a45d411b8e4b0722462a8bac2e71d6519f656082e71c0a44ec6f182650a6e3a14123917505d21b943c086cf04ce09a46c381591b6a032433e917385c20be2560c2e705d21b943c086cf04ca0c341728ac10e1a14dc742824701ee39a47598233046a392c1338e9c81ef0c3438682650a6e3a1402f80f704ce09b474e8d871aa2030489d8de300ca186c0ad90f5004a38a40c490f9084a029c20382a51d8610bc768453780ca14da07bceb300ca099472582f9046e354474e80f71b0e09a4742916b83ae098207bc0b522f244ec6f181591b6a0324098864522d603da560c30d05ce3814386cb1307150b9e8c282e68a6f09841a7c023219d0b9e1a7836905d21b943c086cf04ca18842ed85d10c3a0b9c560836f0e1a14dc032913b066a2d0c1d982d104be3a0a29bc2651bf614dc0338a9a95830d3c1b48265112a45d489d8dfb0a6e2a6e0e582608e1b17242ec870d06820cfc56082f903c614e48c4470d8b9217645a1917305f2078c8bf42e7869e0da42ed85d105ce1c32174c5db0ba20ba41b4834f06b20b9c172870d85c214dc89d917506de1c3454d823322e60cec5a14a9ba276019431085c90c36176c2e8833515360c1c06a815a8e1b176c2e8870d22e6416c19a8a9a8e1b18842e485db15822d0c19f83048a6f099430d8dfb00ce098412f801b004e075c0ee809d014a0a2414f82ab080e37dc6fc8dff1c263824138804d042e01842178d710d72021439e84090e1a0fcc1df8e06869f091c1a78537230e0dbc8c68e03046608dc69b8df91c2237fc02480b521e61ac43bc86c3059616f4705518d9bee380c8c5c5c90bb214e48c48b431712079c8b9518986820cfc56081e71859461e2e485d9173a46246fb918b067e461a8c5c6210b92176c2ec8305230d46267018237068237fc61e82bd1a4514de1a782650b921764186837b06d630f48c48e03046608dc1a38df91bfe0c441348dc91ae2049c02280230a6d46262e485db0bb237dc82d9187963a079c29c8d0e869f0d3c8c2c37b2301395e0f3855b1cad460e12283ab21ea2a246bf826d1c8546062bd8d22a2fb078c1a583471a4a2c748bbc2f91c8f1b64380877720510d3e89d834f06d2176c2e8917506de45dc0f18e4704660cec5a1917306962e6c17c85ed22f5391e89d82650bb617447235177a27609942ed85d122ee391e19a857b1c8d45de2ed9177067e))) (q (q (ReplayFast.packedGroup 6 0x45f62b58bd2a1ff43fc10c517784aa16041fa50d5800e014a3b2c77d0eca17125d3c61b21aa0dac1b88bd8967f186c59f8c1f06f62e9a8b1c04922c50dfe1a8837ea1c719243634057a1c6015a8b8c13322db02cc8b5c04900ad458e018804ea2af04cc059828d001d396e74a82771cb5455602f80611d25450e02490e4a25f0a541458e9c8e3b012438e512b8a9e16a2893c56b1dad35e6016802f1af205646d2511f809200cc028511b8c3644aa884c29d1d2943e61c782ca8fd31414223400f809243bc39e86b9042e003c00287e8a1df01243328685225d437e21890dea1b3446c10e50d58c362de41b78b2ca1430a8c1c5505ba2521a5282ac015013244243215049a092384a13bc1d704ed41261a88e948e0b1dac382501b81a640da775c06304f2097a766c2a50b493ace8a780989d3319cc04c4e798132111c82486709caf3a041a88e9c9c97019c4194e43912a0e5a13bc06704ee0982708c6510365366602480ab1b31366e0988db09b3301bc0288d198c9219b25d6c0cd02392e7622984db09552e6e26d8cf2963b0a8c1c34adf80be094a544c36f07211b9e3be86e6944701240598189036604744cbd1290d4d055e31080650c36055c30f90cf01aa0614035913b22da366409a8dcc8cdf1c6437a866e857f018c060827d057d237e8838dfe912b14e437d483383ba0a9c13147718e5e237c56f80ed132d1cbe39780eb01e22752397c92f01ea22c238ed0d900a11b963ad86768da3113c86446c5a0da1422360c5ed0c211af63c1864d8efa1cba29cc7730ee1101633c809886f3381489d8de285d33784173d13b1c050b2639587490f0d0ace3be871c84d70b8417d40f781ee09ac17382c922760acc6f182e91c5206240258e9d0a72188430f861b02b6055c011802501aa06142028e850c9a457c7688379084a10bc2038ec286f30a2c02f80b906f1193674e8e85051614e430d80a5080e3b0c32682af1cd245d48ab464d9d3a3a14145805f01723b44217837986f243a2202d13b1bc6062430d853704c609ec03f80a505120aac72584031da23b0c030842f21f23542174c53905663a7430d815b02ae43d401180d502ba361c6da805b015e00d4037866b0cd21dec3bc86c50d7a0ba4131828905560b1c76883798b6a3b1a174cd8700b63a74742828b04aa074c0e78e691c9608cc75942b3a27614e4310861b0bb2174430e82b305d2101432683b3076e0d2c1a3815b02ae43d401181bf05060a1c131823303fe0294155855309fa0de43608b1d173a0b848be46c186f2186c1bd8b7517362dfc5c48b911cf2137c2ab901a86f3186c5fa8bd317e62f6c5f28bed09be155c77542e98a7218842ed85d106760cd411390ef04660d0413f870c856714e431085db0ba20e3438682e906760cd411390ef05650b261738e050d820b24174c38d151220cc5fa42c981ee0b9c70286c104d637fc14782c91bf6447c3688df903a634dc12a80b50d7a415416142c984d60b9c70286c105d237fc14780f7054e0aac6fc8e13009a22543728893173a0de416446e5851e0dec1be881d05930b2470546c185d202741358dff05ce381414780f70bb6174418682271bf20ccc19d804d06820d1419f86c1048a0aac70986e51bea0e3c61e8631226e3832372ce131bfe0a3c0e488950dca30f41be8e0b108a0b2244ace131bfe382c41bc5b517e11b961b78b1d12e2349417083590dca1e04367876d05f640b40788cbd091a3242386ca3915060dbc52146c1809a37ec88f81d322aa43ca174c2e704d603dc36082e91bf11b0670285390c42187487786d10d8228e4541836f14860d041d946c18c421b02368ce050c421014360c27f0466380a326ca89175910167218a3885d303dc135853905ce188430e821105d20e341d983410696101229cc62100ce018c14187ec880b09ac6ff82e71c0a0a3c07b84050a721ac43bc86c30e1a0b0a202c40504d637fc1738e05051e03dc310837b06222a0c6928dc9024e008c1318dfb04fe455c0ff8e110aae343a202c26b1bfe0b9c702828f01ee188451c8b3317e60c446e481270046098c6fd827f22ae07fc708855717c90ba66fc804d04d637fc1738e05051e03dc310861b05d237d43688bf517a628e441b8835175a0dc459985391c061ae435a833f0e7a1dac55789030c9a1b0412b8dfb04c6009c0e581d7050e02fc0e1817700fe366c2028bb701de03a470483e900291b461738df904d637fc70280f70da21c3605e8e0a8da32a24186804d051e1b441b7836d112a14e435c873d0cf21c3444980988e1b10942d28e130856382a29cc04d0a711b46026884705861b1c3b586b50a7343cc10b91431bf50ba61738df9009a09ac6ff8e05051e03dc0c5838f01722eb44228c3d058643ac1bd86c7084a1dac35a821d0b4a165470942e784d60ba48b18dfe856708cc13f426b81ee176c2e882b316260b9c29c913b0e1a09ac1c3833705a608ac53f85a122e229e229cc0f7056614e41c2867d873a380a29cc0f705ce0acc58985c90ba2187429c82d3073a43ec53f8dfb0cfa08ac30c8e1114f21564540467d9bf20a4c8ab853f0b1a168403d453981ee0acc589838685cf0acc58990d515050ace15985c90bb617642e8867d1c0a288c1698a8905ce0dbc69186d1066608c41158e110a7234642aa8d0e8da317242ec8237068a) (ReplayFast.packedGroup 6 0x109476646ada356004c3568ecd0286186c82e8ee71c9a0d445e9912717b1393630d905d0322017476f8e511d260a7c7264e518286186c31888771ca2029c14f8e8c9ca304fc310861f0182030c8e58e330302058488446ad8322004c0a1805d0092186c05180a50876462c04c86710ef219a432e86ad1dbe3b9c3188bd906a23a348e5827704c6097c0168e510036008c0e5826522c607ac03782f701d605740838dba9d0f1dec38540138026186c7438edc9da7019c14f80a69d8301a42014e878872004a0a6d0d507e1004e0a1805d0092186c0098e5b029a3b240c9905d1d863b348c58be1013219c433987790ef6197438590d52305396e30d8429084e46220a6c0131d9a462c02e81910092053404c4d8f890a04a20a6c61b20ba19cc3bd870b0d2606440a1805d23ca363c1a88bd9029a057472d91971da5396e8c791e11d81363e30d905d0cee1d6c39d86730ef61c2c0c8814300ba396c6c7863109e63a1c14f8e4d07e211046734e879d260fc42058e86a3c3030c8f15177a3c2338a66ec049013219c43bc865d00a6001487f401382860174024861b014602942128cdd1d92064c82e843b1d86462c5f080990ce219cc3bc877b0cd21afc3859183000e004c8f391771d09479e729825f1b0e09942078072a307465c1f88e85081e394c6c34cdd884a017402481910876462c66e80989da718c476b4d8f9dae3a3c1f88e53081e363a008c6730ef61afc349819100ba437472d80111da5337630d905d0ce61dec385814323ca3b4c8c1863119c60f6c66e51838322109405280a3028601748c14ed38ce61dec38584250286017486e83f108163b4a8c1d1831dae465c74751e58ce21de432e90d4a3c70eac0e14cdd99ba47862c28ce6a31f187430f85150286186c7768e3b1cb614148c751df8c3614042ed85d105460e1c1c5839d09060cda8eec099224a047a8edc13f030e3ab471491d986560e2a8ebc61b1db947568838ec6a3a7186c8e8c069080d473e148829b1cc1473615080a6a39736347298e8ca39310ac8e3d18121b94716034861b08060a8405380c12095470e15085a4a38345746f551af809246ba86ac04921a946fe21e9180a36f10f47734143828646ae30d91a788723b728d1c4271dcd396e33a876b0d6a3a5403388331cfa0da48c580491cb60a7c0e68263042e008c1868311024e37ca8c0c2af0b493bae30d843d1dbb12042804ed18622003a2cdc28f053239820a1c61b20ba166c0a180b71dbd394e14f8eea8287166c76b81431d9246ac2cd806d04af0a8c8df8386828746ac2cd8eed085e01740248191053a0264339877b0d261afc38581431c96095c7474143a356166c776842f00ba0644024829d013219cc3bd86bf1cea050c747856b06a2074c12c41438b3646ac776842f00ba0644024829d0132050c75485af00ce0a74874826504c2075c1398e528287019c339877b0c8619c43bc86690b360174024829f1dd6097c1318d8f04ca072c016884100de0fa40a180149d6b0c341c54e2f8182108a2cdc61b20ba166a5f0c1411da1210601680728b3746ac25388410b363a248c08b131d85166e86f805d03263b5405b80490512026433c873d0eba3b74154829f1d863a8431885b50b3615d48744841894e3b5405b91ab1dba437c0c9805d00923ad47268e89052e026433986750ef61dac35f86810d6a468c4208ec307161b2c186832b220e469c8ca8e2e90833b5476e83510c6221040538be101863a842da8bf897c33b5430f861d0a2a38bc2828be0a3470a5c73691a31d860e2c18691c2a34739b40e9829700ba0d448db82529c9b0124033883304c639b40eb829b1c993ad62538ed5016e46ac76e90df0326017402491c11d120a5c04c86750ed61ad48c091a307160c348e18e6d063e3ad28e1c04921e5460625391811db9470605191ab094e3b7486f819300ba012441982631cda008c0e5829b013219d43b586b5042e0c34093838b234e0c4476151ab8c3641748d551b9809246e28d5d1ab1dae01740248edf016e109c8af80a505120abc15882ab1cea3b2474781d3032246e28dfc39d1d75460e024883304c639d40eb82992306394a8ddc0b5015635fa8d5d15f0562468c8af82af05120294253819300ba186c8d5905d237546f63888444a377012476a8e6d016e10a40e991b9a2ea43fa8dbc57504b146ae253819300ba46ac8d88e92a3573b5421491aaa36b10dc2d251b3856216928d8c0670556098c013861b086e101a8d7c53f21fd46ae0248e891daa019c41982ab016e46aa8d6c2ab0b4946ae1318e6d03ae0a64726ce4d230702640189182a35337cc76880cd06a2053a893c631224d19ee33d809884af0d442b5801104ad469e6f684a71bcd46968d28295052e44ac76851a59c963a148958e78a33f39e48cf51a38c363b2482e84a71d8546862c38bd4a33f3a1414b8ed0a33b04c4028519b809204cc08f519981ee45a470951978ad60fda884c61b0c62129c4f64e79852a44221f9c5051cf10fbe324871484af095c2c083f280230a541a880110026053c1f78258944704cc511519582662eb28c9c67101314646897828f1d09439e87382caa31f0d445e7518da0ba3b0a8c5d18b05360a74734518b9cfa0a647685189a0ba3b5a8c3c099230719c43bc865d00a545de2b59176a30318c41a8856717e9)) (q (ReplayFast.packedGroup 6 0x18c003c43b014d000e008800300da000c00384252365000e001856490ef0abc21285a4828f12140964003828e001c21280030286186c2ed85d11d8e46041a88e7120ba3b5421691c122ba0c4419d8b2c90db2e9c59f4147828e1592416c38f167d1c2e30d91888acb001c001861b1dce10bc1fad05d1da9095e89c8eb0828f001c0438e93085a3bac7474087884a46b2003c011000e3a0c03640078006050c72b80071d8e0d4430d8bd917a6468477340078006001c7258e8c800f000c2b2825700ba012470c918b013219c433986750ef21dec3b586c30d261ad41fa8ec70286462c30d835117a6051c00380871cf9001e001856500ba050c1a8814f018e186c5ec804921e6445c1868007024e46a21fac0031d8e000c73880030aca01740248e192316095c0a183f4800f186c2c7858d000e2f4a1fac61b1d1a3b9c385853f10da0fd2385c067013219c43bc86c31ca243fc18681cb174e098413282c28cf3098413290e88acb0644763425780060044752400380061094215842721ba47248d9842b084e437472d84250286186c2ed85d10b4a0aac749905d226e3b0c736833b1bce05361a883111659000e0088e8300da3a0c0a1861b029a095c0018e4b1bc2159433c8edd1059159674180031c96467c02e8049028605346f08191013219cc3bd86930ce21de432e813f10ed000e12b861b175a3a0c8c5814d02860174024800317c239a46f085b51c4a019c29f90e921fe099454d40039d06462c02e8049013219c43bc86c3029a050c30d80030b6a339c5ea800786de0b2a001c56500ce3a0c8c5805d0092026433887790cba053486e8e7d00a6017402480990ce61dec3858693028600ac0038003000a00b41f8814b1d423654204815d04ca02222b2ce83231605348d58ccc84af0534741814304ae392c8cf8de1032215926f0c61b17c23a142da905d1bc1159602e8049013219cc3bd86930ce21de432e8e4b1d06050c09f8439105a159443b42578872095c30d81431d06053482e918b014a028c02e80491d9a2f8476185b519be43a42b5826504be3a12766c1431d0610e405280a3199a098c12f81cb04ca3a8473e86791ce93a8602e8049013219d43b586b5028643ac10b830d174d333602e8049013219cc3bd86930ce21de432e8e83028604fc416867910ef412466646798c3616d43188ce6829b004474181430c363a74758887720ba3a8476691d71d5218c48bb819100ba012414e80990cf21cf43ae86770eb61cec339877b0e1619c43bc865d028618c4279859d08820532766c01100ce20cc730829d0322050c02e80490c36029421c82631d52072c318917721fd3a0e8b08e579c32393621d91809c33186c21d8e19175b06440c78bac9c333a0c21d805d1c3239a48d6828d1cae3a1270cc05d00923a0c14780990ce61dec34986710ef21974726843b0b4a0aac70c4e838022017474e8191087646b48c08e811cc2166c72bc1d3237139361a88ccc9c4b16d41fa4e1980ba39748ba8cdc9bc33b0c2b58cde999b050c02e8049199921de30d8e571c9a3ac21fac61b19ce337c2c78cda80f7462c8e7807a8027452c1498e608023004c72582a1002210941fa85a521be21dc5f0842f1bc121de86f88769bc3186c76f8ed5238a13f21fac4250856109c8e3401180260a8400883f5032247548ed43f58022004c1508e4b00ba01241fa910707160c341958e190b4a05046f08e8c9c3301740248e8d1bc6378614b80990cea1dac34080491c6646546f543f58022004c1508e4b028638642d28ec71bc23a3430d83f49c3310e421d8e8d1bc63b1c416861b06a218c45ec4de388763b9a1fac35117b218c4773401180260a8430d801107ea06440c791db220e2eb612b91411bc50fd61fa801305420e2c195830d21da441c1b480111c962eb489343f58022004c1fa91811bc246ac7644de19c9621de0a191ab105b186c7478eed20ba0d448be8ed687eb0174024801100260a848d280990ce61dec3858e4b0286186c6f083f50022004c1508e4b028604fc30d8e190186029c41688770c62412270cc6770eb61cec26c80131c96050c30d918f0c622f6427983510a0a38726f0c0112386004a008c0130542392c0088369220e0e2c87691db061a0cac21d8141175b01740248e83052e026433a876b0d0237845d681331c49265e4cb81b88023004421c82568023004c725843b233e050c02e80490c360264339877b0e1600441face8517c24174761856b081a0fd2008c0131c9610ec8cf805d009202640a1861b0022159470c83511c9b2f4c8d08bd89c3310e474745659c96186c3188bd919c60d442b28e92999b053c001805284af06440c98ec88027176c2e8801305460e1c1c5839d066e095c2128ccd1d9a437c8ae4ccd884a477c72d42578026442486a80130546441c0a1861f0c3618748ef851504ae386473a8505199a331c2d28cc90b0e050212bd1071c9a0a8c1b48257224f16945f050d5a1aa004c884c2a3070e0e7475c50d58026441c86a91ab1c994356009843b02820a8c1c3839d1cca46ac12bd0d905460e2c18691070c3e187428a90d504ad43661518387073a441c71250d580ba012414d81430c3614146668cc70b1e394686c80989c9b064c0c38e348d5b0a4c879401380263b1c30d86ad084a3b7430d8e4d21be3bb421791889c9b) (ReplayFast.packedGroup 6 0x100e0088289070e000c6fc828d0cfa37fa173c143002201b4173842523660042173c01105ce2c4c1bcc61b00ca056c0638023215a057489d801100920e1c1c582c504c60e3418681571bee017c04c86710cea1de43b586a50d0206cc08e8dcc85cf050c0018dff1c1237e417384271c150b9e0018e0900c2004402480991c7e19d46668dfb0ed60ac435a87590715050e00880030bb61744151838707160e7417383368023186c008918d000600441bc8e050c3601940ad80d51b6a04c40a1870b22f203dc03086451cd2392c74284030ad62f8443b9143032e46fc764464580c2000c00883791c0a186c032815b01aa36d409890ad02ba050c38591790c8a197c3bd866b0cfe06247148ec721ea361c20780708cff050c0088e9d00060de4702861b00ca056c06a8db502621c2c322865d0ef219fc338828d00c2031c0248099023e109421684770a023b22341c5b5088919e621b91808023186c82e801087eb000c02484372362474c01290cf1c0e37fc6fc8dfb006602d4029865d0ef21ac48bf4011800603dc1fa80111c96333489d8de107ea00447258ccd0c3601940ad80d502861c2c89d8e79009219e46f38db71d1200bc098805f0e3a026421290df1dba3b5a33cc3f50022392c666861b00ca056c06a81430e1644ec73c804900c219e404c8425085a10bc76e8eec8cf3000c07b8e4b0d06012433887790cba19e42b58b3f1b5119e633887790cba012459f8dc48023000c30d8679234e004233cc14307ea462c33c861b00ca056c06a870b227638641fa918b028619e489d85db0ba20cec35c8ba7085e468a5d3c53700c2186c032815b01aa031c385913b0092026433886750ef21dac32e86811c1a35c45d38d791baa46746d24ba780c2012404c86750ed61ad433887790d8619a4132800301ee0b1c8758585174e43fc10e83eb000a073418880731ba209ec6b74d71809237746d68d931cc11ae630d806502b60354063913b1bc635c233cc0031c2633346ff8e091bf201842178679032a004489b8dc88cf302d4033800301ee012404c86710cea1de43b586c30d6a1ae46e483111ca2085c2c281cb0cf11ae605a80670006363c011826104ca0b1c2da8e0a8d0736546f943f58876460421d8e25227636340a1843b1c4a019489d870b0c36056c06a85a50556031c2cd80491b7e140423b86b91cba37546d28e6d00be04c408f867f0d061de43ad865d0cee0fd404c46b98876167c21d861b1b7e140423b81431c4a019489d870b02b603542d282ab018e166c024853f1b76445c02f81d30d7246bc39e86650d0a0fd46f3831102450fd621383f49b7f050c21d8e2500ca44ec385861b02b603542d282ab0b3601246df8e5d1af237546d28e7500be04c488d90e49b7f050c21d8e2500ca44ec385861b02b603542d282ab0b3636ec2cf8deb03a6017c024853f235e445c21686b91bda36fc39e8311026243ba6ddcda91b763762712c0031c12000c8d68e1d9bf615a407b4e199cda37ae6f38db71b770c44098800e9b1b000c30d81950316004489a8dcc8e1702cc05a913d2375100e89791911d010fd65d68e711bd636ec09886448287000c07b80490c362f641fa8e0506f22f84032815b22f2009406a8db50262050c02f82970ad63b0c2038425086a2eb4764819721c9050e1fa8143053e3a121facbd90c3e186c1fa870b1c960a8454d8ccd00d2100c71791cc8e17186c82e8bd923160fd430d85db0ba2363489d8a9b06763b743854d71809237cc74a8e7d032a0c448818e0c8e170a7c30d806502b60354063913b000603dc02480111ae2378c749870b1cda379c6db81d30c620c44098811d0d061d6c35b8ba10b0a087a6f1c61b00ca056c06a80c72276000c07b804900c210bc2b58e5d1b5237640988311023a1a0c3ad8677013202cc0558e1d21ea35ea6b8c0030022186c032815b01aa031c89d80491d2a3bb4706805f21be1a0c3ad86771ae202626c6cccd00ce0a7c12f82d585aa029a6b8c0b30156363254dc6210c3e186c54d4ccd800646621fac00301ee186c6668d711c96378c1fa8e8c9bef37645118e1c9ae3000c6668d71002202940518bd90c36462c705913b02b6008c06380d504c641745d68df69ae30294051800301ee186c8db84351c163b540ad856b0046098c7464ccd814a028c5ec80030c3610e40088e191c9639e46b8913b02b6008c1ed8ccc9c33000c21c801117b2462c05b80a50146186c6b8913b02b6008c06380d504c641746fbc425000603dc0248df700be026433a876b0d0238342b58e6d1bce364c6db4e0d809237cc6e28d931cf937de21280a5014601242b28e5d1bb201841888099224a38e26b8c0b7084a0294051800301ee012430d8e1320ba45a470482771ca6097c0308df71ae2099404c8031081e453c0394de1832a37cc6f38d958ad637626c9c3111b25363671d90f51b2933362ed85d1045e08d419a4a9b80ca42b40ad80d51536029a5ecc2a522bd2eb600180b3015602dc7198d8d21ea382a59fc02f23392a6e06080c30309050e001861b1c0a3a1403281428acb000c30d8e091d12050e89f815a802306540cc8ded22763832001c003016a02dc7528011000602cc86c40118286000c05a80ab016e004430d8ea51d8e3b9c8e5835117a60fd62b583f48023000c05b80ab016a02a47528d8d054a)))) (q (q (q (ReplayFast.packedGroup 6 0x504037866b0ef619cc1288d5a8283000c13282690a6e351204cd13b000635248908d331a7606541c781411a5e03240978003227634cc02580610c3642b40ae81b30d4e1aa43b5875b0d0219dc08f809908ee109421685011abd05060018d451a9218840ac8d2b050609a42b4870c80f70324097811c8027000c0a080112276000c2ed85d10676004c6a890f5027e03dc89d8143075601ea0a1c0031a9901ee43680030c3e350c6ab8d3306220fac20f807a8027000c6a88013002101ee0ad8b3a802704fc07b913b00ca000c6a18d571a7634cc14c818b0622004c6b3856b1a8a0a7c1a78262802701840268003054a356c0098427013219d43b586b500f6087c0e581d304c6351203dc2a5228900460018d3700063544008835102ae01ec72580030286092412b82331a99095e0018d490c42186c69f827f04ad092600191bf2085050e0018d491aae050c6b3401180f6392c008415780f6000c0a0c2351a9901ee0ab807b00063542043c2ab0b5101ee0018d5700ba06440a0859b010e092403d82e905ce10bc14b82c50006356c2da83f5017e2a1a1fac0031ab6187c695841f081e2ee41b78c6482b7056c1b78b5086f316f422342e98b36064402e838d05ce10bc14b82c58006350c88e8d5b009a02642da90e68287000c6a28d5b06a215ac41b407b8006355c0a18249010e050400182e7052e01ec6af842f0b360644253863100ba000c16280bf038607240ae81770a0634bc27980cb0e7e052c37a8698858b186c43a82c51b06027404c81c90cee140c3ad873b09e5050e30e81410c420ecc0438341028e050a03dc0870bb6174403d833b028501ee043807b00210b9e0018d6684af099c51b42498492000c6ab42498282021c12491ab0c3a18840a083b7010e000c30d8d671a76410c6af838f0c62307a124c61d0c420edc30d8e611c42095c758804d0492469c7544219809a0862162c0670c42443c12f42498b36064402e861b094e18c460f894f035e06b427980990dca1cea043c6210282092403382ab04be098c0eb8287010e02fc00340878282092403382ab04be0994043859b0322017414b80031a8634ec890804d071e43aa14bc0031a91092600182491aad094e33b8098849305041244251884e1902124c59b032201740018d431ab635146a4804d017a109c1a881d3013219cc33b877b0eb61a4c35f86f304a6099413482671a5634fc03180450492438405f8d2f0102032c0ae814884930d440c880030c3634ec124838f087a14041bf8311090634ca0a1c0030c36350c6998d672086357c18881428493187430f85150006186c8218d5f1ab634ec2828bce82b7186c5998b2d07d62c9a0a0c14102af000c69b41418006354402e815b0282019c14f825f04ca394c13b81910006355c0018d67085e350c026815682b7050421d829f0b49055e0018d431ab634fc6958299006e103c058814d9d6601ca0a1c63116f105060a08e1d1c1105060a080112356176c2e8833b0006186c6a18d331aa2410c0a6414180222f6403d919881230b44053407b8006186c6a88d571ace0d442b58bd3226e410a036c4930391004e0018d3b0176356a008cd4500070044009807b055a0e1c1c5838d061a0cac001806d220e3ab40488435153501b603680038022050c899807b0022000c365814300ca0ab485683870c3a18841c5831f077606ec053843d0656004c6ee81971d51000e0a1801100f60ab41c5832b061a0e1c1c68e4b220e2a6c0018091087a05020a1c01100f60ab41c5832b1c96004c89191bf199901ee0a1807b00db00440368011056246d203dc07b028600440ab806c8007004c00180f71dc615ac82c4157802244ec158838707160b141c6830d22ca024630d806502b6031c856815d2276004c0488a23032e38d2048cdcd031a37b203dc1430026022c0498011000601246fc8dff00f6019c87d82a904c609941c3838b0396415a03dc01122c23332009c01100262eb403d80910cf21b2a048c01100262eb403d82ad07160cac1868387071a392c034861b220e0244856815b0c8a2a6c0ae80c7086e37dc14b8140812300445d682e700f7004c034861b028602440ad8025080e0294212843700f60de2048c013028600440018df91bfe0a341fa806c80272eb40088013055a0e2c195831f070e392c310861d05d2100c856911302ba055c1dd90f504a244cc048800301ee36b47408d7f005e04c41248d9884a337741458dd882af186c201806502b6031c856815d0022444c1c5830d070e0e3400180f70c42187c30e91071536055c6fb8185052e0944124814111fa22f421e807f0a2a23e4482916711fd100e8af8ccc85d3004400982ad07160c7c1c380490c42186c30e840300ca42b40ad9113018e19141dd81bb014e1094174809900be01842b242e980220ab41c5831f061a012433a876b0d020ba46cd811c85d30044156838b063e000c17446458c3601940ad80c7215a05740089113055a0e2c195830d070e0e347258049220e2a6c0ab8df7013e109402f91050132367c017871c8807004400982e7855a0e2c18f80031c05004e00885db0ba2004c173913b0e162c74850839d066d0b9e05a80b30022000c46f8df48027004430d85db0ba20b9c144838707160e34186840300ca44ec856815b058a0cdc0ae8023018e0e7413180131bed) (ReplayFast.packedGroup 6 0x19c6f9488d80c6019c0328f371f6605947b247cf8af61f3a437c14510dd1fbe3f7888d0af61fb23f7c56f0aea1fba6f9c2d3050521fe43f85770ae2223243fc87f0ade220a6f8c1fb050937ae2f98dea9bdb420c3c24de79bce0c626f5c3190c26379e32c8776979f17ac5e74de38aea207a6f0c06900ca117c2014ddd803e049a371c6e3023907860ef81e10bc5376626d8dd58c9a1d0c2844dd18a1e13fa6e6c40123a213240884dc980c210b434c41eb839a07aa6e2c5f50c6936fe06180a68eff1dfc3b64dbb881e102c7914db7962640a235ec6bd095536d605f8f268e1715ac3854dad894e0fc26d4c047021936962a7822e9b3f18e43174383813a0e0a6cdc497069936661f784449a3334640374d9580ce0aa40534d93819203347894d8d81c243326c3c4c30cbd360e02591dc84ab0a2c0e7826704a935fe2da82ca9af30bac1b283069ae30aa41c14d6f818202126b3d07d0df5358e26b807f0309357e38d8d5ba05e18ca6a2c44d1a89355e2728d51958235362848d498cee1e1a6a2cac108d61c7c3c24d4383f60c1269fc63b0c5d044622f84748217044400c810a9a77161c31a4d37887a169a699c07f050d34be2ef83ea9a57137c2844ccd88b20ee260fc36f06ad2f86272850897b30b7c1b88318979f0d743174bad89b242f25d3c6e920fa09aa5bcc4d908e92d460df83b4967f1d0c2834b3b835e1432593cb2705f52cb6291852100512c9e2e08612962722541c94aaf82060c2254dc671110f03d40b64885910e15bc4424a8785c20d6251bc1d704b923fe16983b291fb017402d81ab02d523e629c8612896f113c257448780c210bc34c437f80c602fc05341bd8872121c1bf84b7037a13e246fd0fd0cd1231e01988bd816a014a43bc4d1030921d606d812690db036c0a9437f896e0dfa420c38f0316013a41bc0d502e2054a419c0b10072104c039470b84ce073c385482d8cba014a1d4c0c3075243c23f4c03100a50ebe1d786d88f03009406b80d907c61df62a4854d0bc50ebe2bc844287530ea41d580c321c205dc021827d01061d5426985e9075d1dee26a862e878b0f141e185e28ef30d9418247738c9608621d7c3af075218ba3b5c10d09aa06023b4c5d307611d9e17583048ec710e41f1476188521a623afc02d0826014468c80708ebb02ac01680508eb7134c3174759818209f416d475786a206440a447558212044406b83048e8f10f43a34753851a15042d985988ea30ac482646518ca206d23a7c41300e11d3618683828e931a648de47478562169a39fc023041d1cf607c81f100511cee08f905b02951cae241812c8e5311dc29f83e283b30764107472180a6192c260471d8c92014a38cc5eb0bca0d32387c577118d1c3615880068e170a2c6f882548e13008c06e8307041d1c1e83a906a8ceb19d429d4703871a0e0a380c18702be00bc02746ff8d1e0e4a37ac1930d310e2615883888de719dc28346f1815e00dc13886f0867304a4304833286630cc42eb83388de3016c896414d80b60532377c04d21fd1b960268e508dbf02dc22146d988521fa2365c28f21f11afe02d8d988d73135c830407b831201ea35ac18923351ac60c491568d5f016c42040538092014a02ac04900a901460248050829301740a44217809a085a039c05b00e5095602f8254829701740a5414f80ba053a037c05b00dd086e026821a843f013410f421d809a0872091c04b0245047e025811e8243012c090411d809604721f8c06107e101c602d807084b3017c12c43f780c20fda356c7730e511aa63b986de8d171dcc345469d8efa1a7200ac76b00291a8e3b5874e8d431dac35746998ef2464a349c7790ead1a463bc87088d1f1c0437f46818e021bba33fc7010db119f638086a28cf31c0434746778e921d1a33ac7490e5519ce3a487208ce31d2435040418ec20102335c7610ea919863b0874c89e71e0427946558dea1d7a323c6f50ea5191637a873e8c871bd438c46418dea1c1a30fc73d0eb9186639e87508b8b1d6c39d459b8eb61aa2261c77b098515963bd87028a7b1da42e2453b8ece1712279c7630b89010632a8040802b191c00a44c38c860052027c0b30092013a260c04d0d590b160c382c4897f019c83944bd80ce419225dc50f20bd0ffe03483fe8113018c044408580c60212184c5eb06111006034840084c7019c131425d80ce097212fc06704bd0986033826088eb186c25e44078c3612fa201c61b09810fd630d84ba8107018c041408180c602021f6c5e70a790fae2f3853a877317a423a43078bd60c1a185c5eb06150c162f583048763179430c437f80ca40aa0aac06502a9054e032815285d3186c26140038006357a173c0031ac5013e708804e858b0174065815f02910a5e31f862e84af19843b586c7058615ec165417d8e5e2aba0bdc17d0c5a05ea128c36304fd09261d6862e83670a3c05c838f0585056e28781c482b313f427f845f0981050614c804d03220dfc0a090f282af189431683b282831ad43b586f081ef0ee431383b081331bd438740138ef21a42008c0130022000c6ab8061027e03dc89d8065000618842ed85d10c3a35446a48d3302820a3c0258195076e448469d8099071e14dc4198265067643ac1f6882c82830184856817102ba43d489d80031a9234cc6c18d2b1a5e0a3c0258195006a)) (q (ReplayFast.packedGroup 6 0x42f2426c12f0a1120fe329826a907b00cc028883187a2159432f44698c0a0d0c234482da1c60b1a414c12f1df1208e4118133026a3d7a411cf6d02623e4240ccd5b0e811bce3798786902b0dc484c88098722201634787888fff0d9c6b147f9a1720bea3fbc7e520f11fc6265862e8fdb082469783048fcb1c943a047e1889a1f7484090788fbb03c485a47d9851a1bba3ead09507251f3e22187cb8e3a1c523e2c09f03911efe15691d88b53027c04e85a88f7b129c0a747b9831e033409147b78972411210fc293043d122606f848902551ed60ca81228e77063c066815f025e1cea3d8c1af0f5b2c4c30a47a9973215cc5a747a7977215cc5f847a598be160453f479f8ae624823cbc7970f3622b407889d08f3703ac07a892a8f2f236c4c980ed15b51cb6094801f014d05ae255872d02d51e4e30485e28f2318f4829478f8b7e1704701478b89a214523b9c34b08d114ee28f906a899b0dc41c944878c0211a631d83b0883f018c033820905090fa60fd830a87cf1dcc02943a781da42d21bbc35d06090ba6073846a849b40bc31a424b8a7619cc234424989ae107a123c5810fe105ee12687e081e7208c1a582e901e605ec6f987d9068e092412384d50495091e3ea878f05ca1f94078824684930d1c3ea878f05ca17cc12487e5050303c41364249868e17a4125836104921daa125c3470faa1e3c172824b0f6109b68bd82fa849b15cc3f6417b81e60d2c174806300ce20543ee85f3107a05ec3b786110ab60b4c41881ff050105ee07987dd06960ba440a817b0f7242e41a387970ff206a616f80eb05f505ee6fd81e302f6039c18187f905be391c17e417b86be018c033806502f60eac14140f386960ba40798815068e1e5c3fc82df03521ee4125c0eb048f391c17d41a98ff20b7c3cb806300ca0d84814876f21720bec07380f10306135441440f386960ba46ee806300ce01941a380f306c21dac1d5839f0496378c0d4834706c21dac1d5839f04960284034806300b2019c010824704da09341bb82711e620c447a043779f320c447ef424d849a08ba136c06300ce3fcc1388f46849b14fc0c8837706f609b47a48f311e8a3d2c779804b016a153c7a685b3049909b613880371f323c0c7fa804b0156153c7fb848710590936217859d0c3e1012123c3470aea091a125c063049a09b41a8886f049509b6126885d0497207c123c8091c8e45ca079c3471046377404d801f002e041c07983ab073e0e9c0e287cf048e092c446879f0bd21334124424b803e005c0838063028a0d441258f2104d23e02123c09b038a0e9c1cf83ab003e005c083806700ca091c3fb879301d6369c7b28145103213141244247803e005c083806300ce01940d4814510e6092c78d8271048d092e3cf87bd0f4a03ac40242478f5a3df47b8831104663dd20d4cf371f1a3f047e1831104e23ef41198fb881e7007c00b8347020e0d2c1748ddd01e61edc3c581a9048e09343e542478f6a091c723826a848f1e2c051806900ce1e7c3de87c5048e3e3c08d848f0f7d091e0978f9b094e3e74247849909f106a603380650f9609347c68f65025e3eca079c01f002e0d1c0838ddd00c6019441f824d01e622341368f2f1e6604bc3d440f3868e03cc00f8017020e20fc12681a900d201946f08403080e1ef4432844b09b2215c40f880f0f5106a600f8017020e20fc12687fe81e7007c00b8107107e092c123824d1bba213400f8017020e20fc034806300b20194446879f099a134c1368f3b1e5e3ccc6c9804b031204bc3d3879b0f2206a407983e70f7a1e921f3c3e707d24152136c26904da05947da82371f61223603180651e2609a41368f67046e3d8a426c7ff09921604426487380c6019c7a281631ef121be13682671e9d21a63b790b922e52176031806504da099c79c483f80ce223441f816102c63daa41fc88d00c6019c78d815f1e79208e0508069071600423ffc86f0f951fc62ba884c8fa3113c23547bd80d201942638dfe8f5b1eb43e8839f1ec11e7e3de87f10f2203d43cf47f181da03ac3ff47bd8f161ed407887bc8fa33d6478881611eb51eb67ae83511eb10eb62ff908a85d320fc41187f1075a1f440a288730f5a131c42e8df905ca01a403280f505f61b3c36b902f0ce642d4434845f11360ba41bd8df48f5b20fc3f883ad0fa20514439882300d201946f08407080621a426c844b08b2217440787ac9c0f1b5c33990b4901f17fc08d80ed08fa420423543ad90460b941b0806900c6007c00b8065068e1eb4407876b073e0eb40088e07030604342f4862e9c0f1354265885d10e6381622780f11c0711ac6fbc2fb112319fc391476b80c6007c00b80650ed51fc6031801f002e01946fb87d106c20d1c7018dfb0fe222441d5876b8ed605ea448c06300ce01947028891049a3cdc1388fc09c0b018c03380651e6a3ee41348fba9c070d1c407882305ca078c11b91730d9e15141ac8e030fe209344484e0386c2018c03382829bff11642014dfb86c2018c03382849bef37dc6fd815d00c6007c00b806700ca0d1c3d68107101e03ac7898f6304da3d926fdc15d00c6007c00b806700ca08dc1a387ad020e203c0758f131ece09a47b24df78fe2018c0338df70fe20d7c0318067046e0a0a6fcc347101d37de16982809be30d8c6f84df589b242626f9c35f00c6) (ReplayFast.packedGroup 6 0x44c68988aff09b62bca898c4e509be2b9a3b5c09b03921daa897c09f09f144b603280630305449e0e48180a24b05fc0c180bf039143fe14f825ca1a308141f54a4d8bda09b2437c58710dd1e963d285730aea15bc5264a6194c2337c2ba8a6294c315bc5305065a1fe15d48684a4f949e4192891c5750ade28c2890c57b145d447627286f310dd446e303822b0a3e154a857c44b0b8642ba404c8090c69445e7b583711011444e2728e38a15f42bc1dc4a6d8aea15bc536510f833605fa884c60d141641846905107987244162bd8a42a20713948624a4b8e621ab483c47a58f4a15e42bd8a4aa1ff34842bd8a80a1f71ab43984a618af6298287cd0f90aee15ec53850f99a1615fc53f4fc19f820bfa7dcc4df1f713d3e07581a31e9d43d602180c1010143ce27584df194943c616f826ca1df039c7f950ed89d6327a875c6c50c2507ce29181f307d5439e303822b0675439602383b8a1bf41bc3605087856a421a815d02b0c1d4376078846aa1b315d450d50d78b1e17d431950d585be1d9485b50c981e21e3a85dc0ed11c942ae6fb846ea14313943194a418ae2290284fc2df0bfa13ca529ca53213e15fc63f509f8aea294e529857114a9425662a8273072122462268891211941368269028948315d4520508f80d605ba845cdf70fb9421e0cd8396a107046c3918679026d42060d581a311b141ce1a283b0a0db079c62ac2df05f1293e2b98575149d29265248c550afe15f45254c5594e2160462a5065950216046304a498ae615c42ba8a48a0c303d43c74c478ae615c46234e8d856a09fa3c7c78f1d193d3e1b88f4ea0bf0f24294505b8ba641aa82cc4e5213d415e1e0843308011bfe37f8788a0a707fc13f504d85be4612824c56f10a9410e2b787cca06f42e47fb502b8ede193480f4ff784d60bec16f8b309feb06ac0d189509df30d7c77c4ff3911a184a7efc0fb00513f0e34e816e9f8342ec30a4fbd8ade2bba768ced1138522c60d588b09f771424836860e9f73139464c4fb583463e3a7d9c6e91f6317b447c4f9d86820cc27cdc35f1a7d3b5e76b8e849f330dac6db4f8f86e236da7c6c023004a098c05291d09f0307ac1cb4f7d804a00740864f798ade33927bac5711a250bf616f82fc9b3f17946cf4f718aee337a721ce430c253dae2fc83710c693d9e1e491d09ecb0b846b1c51b0bde358a7b1c26b21761b02746c6130ede42e41598e8c912322442354f61a03e421c85a4f5d8ade2a727acd1850c293d3e329908c9e9b17d42c686329e9715c45864f499e92323a61acc390b1a30d27a4c58d190d3d1e2b78c949e8b161c2c78cf69e83161c2c78c889e7b03d407888b69e7715bc590488d911a1dba79cc0f501e2229279bcd67072d3cd605e87489e6715c46024f318ae23082368c0ed0da13cbe2e3862e9ddb11347764f038ade2f9a69fc5e51a7d2a1e543908f22e532362c28c8c8adb146c2c7856c9aa313941b781ab1aa13be616982869de7044c23e4ed78ae23b5a776c5f121913bae2b8856f19593b9e65585771975369e6d390289b8b16346e24ee38ade2f7276fc56f15c13b760ff83ec9daf15bc6884ed583fe0faa768c1a512213b364b0857112dd3b262bb8c8e9d8f06ac0b44ec3835e227a759ce9514153aa67548c389d6315bc756c57718593aa62b88c2e9d4b15c43cb4ea18ae215bc6174e9d927615dc49f4e958ade15c44fe4e938ade15c46774e8f8ade15c46404e8da15611aa744c5390d3d3a1669085771a192c2e7418b0b0ade2c32741c5770ae22c6a3e7c0b70f9d1cf6100873c8e13034c3844dcd886e37326bfc0bd1afd1e0621d87809ca717c47294687806e1a1a3dec1930f791d3e058874e9c6b0a8c6df480f889a203a3afc0b10ebd1c0609a87008db302ec36c46cb81721b2a056c4271c6900d601a80ac90cb135c4324e8181b6363a6d2c2af1b4939f61b8909880f7012c03d46af81561aba73cc05d0c360184898441f86c6107a73ac045041d39c602e805f150d39b604e809f04ba009c2004e69887a0aac05346578be2195c3ee478b837e1e2a036c39f00d9021e21b8086843f074c10f4e6186d606ac7b74be38ab615645f14e5d8ab615646824c5f9cb6317c2bc857718a9317e72d8d0b0afa317a72dc56f0ae615c462b4e5794aa15ec6474e53889a11fa728c5fb0be217dc68f4e4792be24841e589308d7f00b435f4e3f839a0a6410b4e3b88b211d2293c527005138e62f690d70c6538d61df840b07e112fe0ee84be9c67036c81b47ed86c61fb22d0c1d5045d167e2cf80a50b4138be0e2879103851a8626b818483db19b435081ec8cb7196c3194e2989720552712c1890172360a378c5e70f2107ae33b86fc80df09c40e6828d0de201bc1c6866d0d4238f40f5821705ee0c341a6406f84e201ba710c1970239387615e83969c33065444d4e0b831202cc70540ad82ca02b40384e13a0d638462ee83b89c1b0c443584e0b82661944028468784e201ca322c4f10c8a1a1a704c2b308d9380e0e682169bff16341b88dc49bf71c8c33f82fe9bf3074c3774df58526456a3bfc77f0d8137ce13890e89bc717cc16b908c9bc345ec1354ddd8ca2458a6d3c76f217242326b1c60f09e61db26adc51f07d5226e14c8ed0911b42e417f487389a60ee2437c5ed0c65219603f842290bb07343ec485786de))) (q (q (ReplayFast.packedGroup 6 0x15642ad8c7ca4a3179c2f4924f9902155c6444a07940e1554508516981e225ca4a7d169129e2562746c607067509161b590230722091474643c7878e12d48e8408980860222926c043005203ec04451e3887a478a839c60520e50b8e17182fa9def063c0c38ef6a49714140db52498516094a871d0e322c5491e2ad89f8859317dc1648636a48b11342fb8ac109ca0b22921c43d2365490626a83b88ecf0cfc3b3523f8c5618a40bf523d85320872418c033077e1044418923b8156014a91cc2ab04c520161a0822b047513362e1847e84e3201426641ed806e09c40f686868d9306dc2cd86c8a46f008c0835235819a047a919c0cd029548c61b08180a45f078412e522d831204cc027522b84d20a2c16150e3a1c60b0a914c2e506a9265e0c48997023930a606d8128938310cc1e083e2915327040d781ab1151270648681a5138122de45b8c29123606944e548b7916e27dc0d18958916f06bc0d588b6a44f10c42158506a44b012c026831aa447034c095522181e21fe290fc0b5105a014a697c42708891da61a482031a5e0c14313876907d54876076846ea27f040c6bc43c98bba11d420183c9227d0ffe21a83fe8e7313c40a591110e71486e2698422a42f0d7490b521993e615bc4f850b3a2f20d2c234902104750cf619e90b2a42f0cf43b34ded8bf237b484c4683817a1a0a8c3c049230d1b3605e82c7088a190c3665215805e032c0af80b302964764028439b874a0e6c3175209a4121be271dc4c71c751dee1b085e90ef51b16362902ca42717c46f052118cc60142907c5f71bda2b02906c8052379482e1b59202a4131b9c9015207828a2e72902c0f52119480e1708354a403113423d51ff827e45ba8fec12f072547ee17084f29b0f361c0294e119c220faa8fcc1e104c535fe1488d7ea3eb04bc8fa514586ca45123c5c63d0f151a1e0578686905313144144151899605428fbc0d3025101be055806ea233012c88c4ddd816637728fac18923953cde79b826a9bef1f741708df6a3cb068c8f24d4386c6350a8f9c0f504d547c61b1862ea16f17c485b51ef8b720e5a8f6d0c123d741fc1354b13962618428f4c2e123cf03ac13651e5889e03b423590892181478e1528dbe9acf359c8de50d18a3e0f5c86891aea3c34784690857918c147862b7857318c5477e26f9098a24f019403191268843018c0348420a3bb148483551db8bbe174c19a51d9a222197a43bc361037e21da473c36f11cd475e22c845d219907de29181f707d546fe04e81c8a1e706140c080d51b5118268798609199539468df8c429973394465c4efb912a0e52414c4f50221208e4118efb10523bd28eac2670721474e22d83b8a24f026c89351cf86e20dbc512479386de0d52231c36b153d05460a8846284bf0a7c12f474f88be1e4a0acc159080d098601c874e83af075c13051cb8192047a8e4c2a904c5471e8e98010a38b0f1c1ff51c382520cda329c65305f112963738765094a0d528e0d13708052f662fc8bd8a37f2fec1b58ba2a37b0dbc1c9433986720cc26f3c5ed1bce42a28d5c607235e178a64ed1ab193946ee1b58bf4a3730cdc8dbc0df0bc546d604e8386a3630fac2ef85210a460c2407cc0f900510bbe17682ef005146be17882f3005140ce2f690328cb717b432d4c9d97620dec5a3460989ca3272230c60908c20bcc2f1424980fe0922484c36b121145a68b4894509d624e24a7c94f235b136c4a14ba5974a0dec59e51ab86e20dbc59b51a98d521e126cfc4d11b3d469e06b80d90bc5292e09f8a4aa0b303c482c51a585e60cca8d1c8690d8146861b78dc488c7118c23a4cb98bde32e28cfca8d06f62a82393c01f0e4d46765a18915023630428cdc5ed0be233028ccc5ed0be62e8258ac5570ab62c5283bc4eb20ed326e227844d193543ee1b88390a0ef114c83b4727802e043489646338bee0b2431942e9889a17fc08d90fb08fa04fc393817f05660ba28cbc8050c6946561b886ff1ed53a1e74387128d7b17dc27584530d7a18ca8c9c09f0a01149e2928526a32317dc08d8e7d05930b2423e4fb195823ec43c2518f83e20804014518d94ea15d4686518b81ce42d28c4c66f088529fe2bf85770ae229fa334c6910cd12a062bf85711501461605e85b5052243a286ac5f321a9460e392876ca1f717fc08d90faa303114c87dd0fb0955171612985c509e145fe2fb845309d61af431b4f458f060acc85a4cf99e8a33e4680517d85be03c417d517b827e05fa6a6cd4d0c6d1cfe023873ea2f30d2c2434dd59baa407a87cc2bd227529ce87c856f0aea15c453948198bee161c40c8508a2ef137c2728c9aa12339f48488c54a2eb17dc2fc8a92a2d3137c2728936a2cf425c6b3cd6705f5459685c8688a1f743ec23e516189b61422525c45309b6292c5ce515f878a0f8a6fbc0f11bed45760bf818122b7010c0864e0585be38128abc09f09fd40ce81986128fef1fdc283514fa1f6407a8a5c20307d5451607f820d061145062728f4ca0f3114c26d9078a11703c484542b785760adc1294cf98b0a33e289fc4350801443e09f910ea27b03c43e8513b835e0e5a837d06f0c25395e10283ec94af395c2b7857514ad44e616f85f3062d1a86073819b0d4144de21a84fe998f33242b78cc68fc313943f04c7798f215bc63b51358ab2358a899c56f12e5) (ReplayFast.packedGroup 6 0x3746b58d690ef9053e04c82531e3a0a7c1508f1b1e32053c35982590a7e37d212cc09904a63c741508f19009a072c06d8f1300ba4a9c0a7906325563a620a7c0db1e2602641298f1d05463c8414f8f1b06a20a8478c81d30396029495380c7004a454c8888259029e15ac957425384a63c6404c80a5004a08a424283e284a74a841298f2908623bc40e5838b89623caa129c6ef25423bc40e580db1e2601749538099014a009424583e30a7e33720e5c099014a027406d8f13003e02540c981911e523c843a88f2d1de204962a48f2a8133007c2a88f19013210f479681251e4a10bc78a8dbf1e3a072c1e48f2a8397007c04c80a7085e3c546da843d1e5a36fc78e85b5085602a41298f210aa23c6406d8f1300ba0e2c0e5442f887a3cb437780db1e26061c1c5801f0132029c05485511e324a9c0118df925510e2e0928f250a7e12144e0412584a63c842178125071510be21e8f2d085e0f9400f8099014e02a41298f210aa23c6406d8f1301be4a9c01283e30a7e10dc2628f28887b02642d2443780ba064c75a86e48133154478c92ab14763c6c212804d01b63c4c02e92a7087210cc21d8f291e4a3cb40c984a70ad619ec04c842507ee0efc791425381b63c4c0638023239e094c34b85a3087a10dc9568f288b47473c06f80dd1ad635a43be85a2a55f128c8e88f248b47168c8e752ad9e4a1ef41a892a88803474420084c908e937366e6870c8d6f122c3864253a39e036c789819100ba4a9c2a88f19009a4aac12984250d6e008c2d1853f1bea4aa28e7d1cf25574a8c79351cf9e5a154478c91cf0a823caa831c0dd01b610c42178f291e4a418c4e051cf81b63c4c0c885511e324a9c01182631e361bbc6fc4551a39e037c06e80231ad635a4117854b8a9615442f152a984c63c6a953d2a725523cb4148929aa55310ec953828922554a9e78c82931e360a2451dc02304c519560cc8a3b06423c821f9c18d07e513a62a0829b04321aec321865509d14a96215829d22994a8e05b8ef089630a6c258471d8e3a1b1a950c0b51de11d4e1488752a53f02dc94ec429230d4a6e78e87d9846a3c7a3a9c5b3059516660198f228a9349fc0538d95055a0a8c78d8f191e3a017c0e98599016a1d4c3ec44e98536109421c84330b3a3ca47938f25016e152427484469b2702dc8c3470d88760f8a318c0bd0b7a34ba2ccd27f0a821c347964501854e3c6c02f82a11e3a0abc796804b0512029405e842b0b6a19ec74c8655222216642ce856b0c623c947948501094612e47898d9306a2053a94cc4811e513cd62da8f3486573c441958f20a36f03748db464b8c96014a94bc39d07114a5609990e3824e3c42381c28b04ce1c0c87143f388520fca262c4c50a014a4e78f82331e2d4a460ae8152a51f017c14a914ca51b192c10e4c0b884e10a47928f2918162702945c64b22d54a260189287816e014a1bcc0bd06f148f613382c6a39f0c9478f51ab863e3c7a6fcc05f1bf139466b88f1a93a712e482e47538a8237d435d86550ea615ac1e48f248ea71d4c377c42b1e4d072e146804d0dde43a40e581d304ca12f478d44b18a820f9c4e943c9a0ba12c41e48f20896306640c88f2909723c4a1e4cf270782150404a927f051a35ac6b48e511e26063c0c98f111e52122c25a84b1138204a40968019061a46ac10e86bb0792190c20486829ca312e479481971e2238cc78f44899e4e14fc14683e724fe0ad46b58d6919ba10ac2148f2d1e52302c78a80c50ea23c8470684891e210f9e000800d07cd1526030842719b912261eb83dd24fe152429f8489061a48f488a865d00a600ac09480df2355302e1ee84391ba11226095848901ba1df2523c2331e3d28ee09380db025a3c4c0c984831e511b260d9838f03161b2251ac36700ee0612519cb8f18660dac5f54a17942e2d041bd8ba8942f0dc41b78b30939327245138a3506f6291a4e4d1cf14660dac51d490991ce242448d45a18b42090a473c8e711e925de64e8e50926b40a45c748c19816272407a8ac491732cbc49a489d913a22e44bd80f112ed22e607580ed142d2276460889d01ea22e23e5c0b70f9634ba85dc13302413cf6021810e9a5f102c69749d385363372337c66f088923a614a8748915f22bc4e980f11329239e47388e8965f3cf485d899c89fb0dbc1b88b2e814713f405180a6a50b03840a9528396be2f141b58c0c9f0306bc7c08508979f2f3c1b0810aa50306ac860512d820644b293fc87f1dba1fba93ec22b048144b61b284d5225949ee1018d5a9be3018c0338df0a4f3134c210427183c6356a0acc2711cf9028e30d80a300d201940ac52779fa204cc7cf4d6785c2359a262c4ff098a100a47fc35f11fd03ce1a080f29c23134c7085275850a0304041519786de465c8de520986de48248de51698bca17a42f58b1f22d2324a475c8cf11d603d445052738c56019c03182830fdd49c6076898ca4df155c4b3526d962a2c242ac8b0ca4d703240cb811ea4d312e427c5267816e02d47515265a39a154a10dc1cd04350b5e2f982d718a9498e4b1857712e949862bb893aa4bf02f4161525d98d215dc635525b8aee24c292cc1cd24af0a3410c52558a2e427a88fc0b7223d2c4e2f98b12a4a7179c2f285e91905322e2ac895e93b32764078899a9907320c6498555191549462f385e924a2)) (q (ReplayFast.packedGroup 6 0x95c03240e5801a02668da800680cb001c054916b1de1003e00680a11e22001c0548ef101863c540c4800f1e3e0c341ce805700be394202bc0a11e22001c0618f15031200ae0548ef10092015a006c0a11e22001c0548ef11e4206540068f1d01863c5409980992536003601580a11e223c840ca8ef10092001c054800d0d3219747918ef100660392006c02b1e4202847888001001a019478b8f2301ca197488a80db148e3c62072c00701523bc404581d500a236d40e94065856a078c11e80071e4200ac0328f151b6a3bc402f8f1b000202a4810853f1e5616f4029865d0cca1a4c32786190a9e0b2c2b08f2d0b3a3e3c41040659de20174789800101423c44045813325222102015cf211e4600ac0058001061a02847888195000e02a477880651e3a030c78a81330dc60142032c02b00ba3c4c0308f2500be3c6c005830d01423c440038ef1011601946da8f15071e4a445114065800e02a403286650cce193c3218f2b0b7a1114163840904ca39b2032c1d51de100ae0508f11032a001c0548ef100921a6432e821f1e4d001e003802b0872048c794402b9de2001c0508f11032a3c84072818f1e2601940cb8f290ea2049479640079e4e0394003802b1e320a3477892a10116095478d8f23006607548c3865d00c2003488a8f25042e10cc1868d95029e3c8212ac0e5000e00ac78c828d1de24a84024805f229a3bc47938649043f3c8c0eac033250d047e0c48f1481cb039479484291e4d03962408f271de20254003802b1e32109c79280e5138102860458d8e8057047c1578f2d000e3c9c2da842b054e3c6c02f82ad1e420a2405092a11de2022c12a8f1703aa00ac79481170a7e0f74116812b1e220654280402b9de201240458199253a1a640158711043d095602f80490062099c0e780530cba19946ba864f04aa2b7c1c582c306da162434c411f823e3c9a091c3891e3d047e00382b51e5649fc05381231de2001c045854f087210cc1f08f2d1e523c94115812b06a2047a1c5c28b24790e2632a8351832e3c42129c0330f95001e78e80071e55074e94a8f14800f094c0e9927f0a82001c796432b8062192a0e9c25306563cb40e98ed31e364aac6fa91150cba3bc42cc805283a73bc479385b109d2074c78d8277039a3c5a195d27f000f0a94003421f80520f047918d2f1e490876148914c829f0c4487141239e3a16f4950843b08663cb4792812303aa077478b870b1e35048e2198f2508723ca421d8f2d045e048c08f8ef08247065c0cc832a823f01240308291084a36ec79a411789023c8c4e080331e4a3cac3ec8f1d0b7a1f2a072d2a10911038e0c68dc88133226c78c408d886a49a2045c0991e22012c9538d6b1ad2048c0a7853f011a022c78c854f1e5a3cac0718f1300ba063c95584050c9e187c0728f210fb23c742d9875306e21672072c14f01163c641148eb50245038e07080e30a95022e778814f0a7e048c18680991e220c440728f211e3e022c0c481171e2a0e7c6b88f1b251637d2072c0991e22048c1888f21254e053c29f808d061a3c7c0728f1d073a3c9c9518df91ca10396778808d029e14fc95392a107ce3372046cef102460c3404c8f110046023409986ef1e3e3c547968da51e320c441c48f20811b0394046916a81cb02542128123061a026478880c70cba43f488a811f08ee3c9c213842b18163c9479680e51e320c4410e8f211e3e4a5c062421d829e14fc09180991e220c446fa8f211b2a3c6a0a7cf27004a08741f1929925460264788819708523bc4012821d07c611dc04c8f11254e031c0a7811f06a2360a0a7c123061a026478881331e3e3c547918033043e3c64188814f1e423cb41c4c39f0711087e95390211e36017c8c3421d82460c3404c8f11004602942128439087608bc7948f271e5a3c640cb92a3029f0e2c778412381323c4402592a70246109421c843308763ca47928f271e5a065c03092a30cf6190c7918f2b0b6234ba091c123209e198c778821d1e32053c78e88c71e45039604c8023085610a47968f291b4a0bcc4e983c701c9053e0a782a10dde087a10ecef10246413c331868522024a9c12c821d1e3a02340a7421da54e08740294259917a0876002821682470264788842f1e42048c0458095032e063c7948f1301c2038c12c8f1909023c9c0a78f1d254e00946b58d6907c614fc3be821d1e5a1aec2da8643088e140c27f4259855a0962091c42f1e42026478892a7018e009400f8123023a11dc1f18ef10a7e04cc78a8f1f1e463c9c7958e3500664a8c6058f1d079216f478c9187063e2082217c0991e224a9c0638025032a1ed408e847707c614fc77881331e2a3c8c7938f2b181600cc951814f07923c7478c85bd230e08ac41043c987ce1b920a7c0991e22012c95380c7004a0f2415082a3053e3c647908f1b032a017c0a792ab22990f2604c8f11254e031c00f80a70152030c7788f150266062408e911906a3413c000921084b3007c05380991e2200946b58d69032e06240c78f291e2a3c4c0de80e10a9612041f142538fb23c6210fd12b1e59072e0618f150266003a0a7d1291c7a048c394821e81b70c4410b4099a54e031c01280db1e26017404c81cb029e3cb415282b105560abc78e8f211e363c649508351009a094c35b8f291b9a3c943de842d2215094e0a78f2d01be) (ReplayFast.packedGroup 6 0xd9c247835f0056128c27a890e936f03d4452490f89b211dc1b3835f121e31042b78c3c921f0b841bd90990f061b9c8b790990f0e19dc3c190b91bda0bec258873b0a12243a48cc385069a24646218c9d1971261e6198571187923067988c228b3b0d7c247836706c623045a382e10c5a044409f90cb24510c4e189899f20c22cf2189c5f30c2637843b7876d0b3a1b9c817837b22de2c6c84c402b8c5a120c0158bb3164a17e455089af05be23dc8f38497176100ae1c2831300562ad44c38aab154a2a2c1b881ab0216071c46889b181da3dba015c10b11f6366c01544fd835e068c4db402b838e0e147b68f83116e00ac0d784fc86270e1424a834d06262a2c5948b3711f61e3a189c313156a261c5598fb511a10c4e08582df11f63d7c7c1831306e22abc5fd48fb91f626c407888a291f703d407588fa9a3f2f044dd80f5156115261b582e50a9239f2681cf751a4533a65c5857117311a168a3868499c715dc2b78be5185a2a246874c5198a2257c2b8896c99bb15dc4b64cb99f063f440978f9e98a315dc2b7895c93e324742bb892092a717b48f3429585320a547f047618ec2308c4f881a312a5302e4aa8917035622ca5d1c15f23792de68848c8e94670dbc863486d93fa2c3464090611a21120e241886d0221285e50b8a3296a327f45f38c2f161a344c6408cef06de0b8407a916712bd2cb64fd86e31a1a418463f4b1b827e2de2589c36f24052b7e2eb85cf0bb617848fc412b81ba04aa0f0c5df0bae176c2f081e11c9648e42a94aaf84da2ad2523c45309d611ea51dc37b158128de1bd9098946b17cc2f68b6e944718246744a1f835e1d4a25ec1870979036e14c80da9397062485d49c58bee4282484c0af24551a0e21586828ed744b43b548e7a4a2494a46ec02d24751f6630687d8878f05dc1e348b182e20f22457c43b0c3641748d9801091370d948d8486985e646e2420c42b23091fc62fb90768e130064384474f8c361d3a3ecc5ed197101d603a84228c8b19148e545a18b4209023e5c047214d1ef60c792348f6b02bc6f942ab855628da293c10101f6149a3d6c4cf08351e4e0988efc8ec31d840d281af13891d8645889148ea746f444a90a88e9b0dac37747298b5a437a381c11b0e051c2e2258ef3029d1c0e1bd82e5241d1bbe17283ac8dcb039c8bd46e3963615ec5858edd143d1aee1158f9c8d6f03b47764693834640b444a91bc8cf70d7c16990528cab03d40b4464b8c96346c2c78d208c97161c2c68d168c3f347c69385851a49168e93b8f048b3b303407a89ca8b33017c76d4589867e042a2b5c61b0fe1154610882b504750e6e0d2811b0735152e7e68f9702663c02156c2ad045d04ee17287648097012c024813a8a9337b43c1878921721b9c347826b237a1cec3c9453d90d242a2294c0990aa514061b78ac089d30b641dd44c5831206d225ec135242912ce2ef906a896303ac07889be89170954294907b0036041a244c5170bf614f221ec7830dce193486141098036008c0844437813a070a217c3031b511016457840501da03d446e4405925a03ac56e43e7885a36b21f0c181008605fa1e4c0d502a90f1e05f80838086020a1cdc0eb026e4594846438b993a2e8a1c4c6091a050e0e2ad903486db0dac0d18b1286a341ac72b8b2c867b18942114323834603ac79b431d8aee3312161c1a30f590ac630a81370d1a1dd2157c56f19c50a9e1b181fb0ecd095e2b7857918a10956012801d020d087e07680f11321087610e80ed01e2266210ec9d701d62b8210dc21b139e03ac56b421b81da03c44c7421789b637520eecfa31f0a04c478441d389b633020e5ccc922ee339a0dec577196106ee82884fe829f17542f08334824b18f41b08b50824717ac8f8412186ca2aba08fcee317b5045e1bd82e50236379a072c51921a9028616f9221216d02662ef85d3066502560ff8d5a811f10a40cc869881170ac405340658216208a02bc0b9043900ae473890906e20dec47b400f86c20eda006c0bb0ec1002e1ae833c800f001c78c87d90019001e78f800b05323c8414d8f2d051a3c7494b800b01423c44778800f1e2a04cc00380a900563c5c8b1865d222a43f414c8f210126027c6b58d69061a0c8c18e8121043611dc29f915e8057002c14682371e39003e00380c3001b3c74005828f1e420a2c78d82911e5a0a3478c91ab2071002e003800b001a36d460584292531003600680c5000d0036007800b012a0284788800701523bc406186ef1e4e3c54796800d02663c6478f929711363c82007c00b012a0284788800701523bc4186800f1e32072c0058f2708523ca400380c50902302a007cf27001b3bc4214842b1e523cb42a781168017003c78c800d01423c440038ef1001604cc78f8f15063e0e7c1c1400b81423c44015811f005600340078f1900160c9c0038db501423c440cb8f29031e3c4c7788d6b1ad2045c0de854a8017001c01580a11e22063c789800d001e3c6400580571e3a02a404e8ef10116019478d8703252501960a981bb1ae100ae006800f1e32002c015800680170284788800701520274778808b1ad635a402f806100ba023c000800b1e363c94789805103ba054c32e84bd219a43f4259811d146a0e6c3a6400f801a3bc40508f11001e3c7c0998f15073e0262007c0070152003c78e80e5071a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e437c89cf08be31d2057c02b06be0d9c01b81a1001205f4247878f04d61b3c2a2908505c2300c4df814506a500de76e81a1001205f4249802b06ce0d7c01b8c2113de33140a2826b0d9e15145898cf2806f15c42bb849319f50026249811f034205f41af8009006e369c592403786ce05f40d0835f001226bc23b8265061a00dc5d585ef1fe6184c3b787750d3a1a3433b807391ee069409e813702d205bc28680b700621ee420a8072806f0d7c0048037012a2ea201bc577175d00260158367092606840be8009136a00dc27e88a2806f00dc13685ed137900de2e086130eea19dc69589bc801306840be81ab00120e5c72186f90b821fe2004c0370b7200247f985ed17f100262dc81ab0e9e0a3c29980af0c26170417d86d70ce219dc0b4816f11fa42942868191085210543da800903d902be3b787750d3a42e433b816f05c6143420a81ec806f06ac3a7828f04ca18547e0876f0eea1a7433b816902de42942868191006e02bc21485bb082a20e40a641a18342124c015836306be05f41aa88d111ae236446981451d8e19c437e845f11c90d561b1835f092600ac1b3835515562a8455484fd081a1d146958ab4881b0d8c1aa802b155205f438f87d1091e2a921aac1a1092600ac1b1835f02fa0d5455e8af50346430433886fd237a2c1a1aac1a100560d8c1af817d06aa2aec50f8afe86ab06940a290c10d3e1a6c33e85390d1642142a2874b0c261854025813d218a14342df85c10b6e02dc27084dd095e0d541ac8061081a23a20d0c36306ce26641b188ec82fb123c0d0802b06ce0d8c0be84a5043f086c4c7417d86c60d9c24981a1091e087c0be835f156e235450f8ae4894b0d8c1b384930342123c10f802b02fa0d7c25288d3113e276c34244a583420d8c1b38493091e087c0be835f01da26244ed899c843f2b6410f88d88343123c0d0435386b2139c25284ac83430d7c0d0835306ce12c448544e78ad2301a252c4df18190d4e1af8367034203d425888a48343068424780f501d63b7492d879a83a30dbc44a41b193ae15bc4ea41a182fa0b84249802b06ce09940d081b10f8e27dc1b785ed0ea628cc854903309da14f418981870ede1ddc37384a50d1e0d4c0e8856315120a2c05c859883630d9c015849302fa06844ed81b10c2617bc504853b135906c61b3817d0056124c0d089db0eea1ddc33b868f036214341cb85bb142506c61b3849306be22da0d0c2e10f821f0c4f289ed06de1d4c51990a909ce0c4c0d081b10ede1ddc065814b0dce1a3c34b835324922a22506c9e90ade27aa4edc4df146505f6247836306ce347c1b183670ade05f24ecc9af154203ac47b49b1938e2b0c07589168e770dac17290291b6e37ac3b78777025e063406491f50dce1a3c894902324520e44353805f0516057c39d80b91c4a13740da49ad942615dc50049198ade283244ac393112a1b02487c5790aee316a47dc56f0ae62b3a476c56f0dc522e659788b913b603ac57248df97d215c45f948b58ade301a414c1ef03fa00a210dc21b124e03d446b47938f2623ec468479381d603b4552474f87261be437d90b90a722c9a342caff23ca2392322d0bf0fa116762ce89d901da03ac571459d926622d407a88e28a930dc41b78a8a88c7118c55a407391be01ca27acfa71f2a14d47d0448386d648a222fc1ab23790e2e0d18d668057125c01584f506ce123c1b1835f1dba054c5858b510ae2282c64790611d090c4e7d98b1282a715dc2b78b2c805700ac22f83670c5a04441fa862b250a054c3a780231dba0f7482f402b891e0d9c1b1835f00560c4c241854906d60dbc4d6928301ea1e3c24b838a8a9318b4313859d0336152427a85148a9316741af8367116e1674241831306be0d8c1b3848f0056117c25184770c5a19140d581af036206843429203027e11d426c854911411a16132835f06c60d9c247802b09060b84189847711421b9c37c86810f121ba4354907d17b241a47b582fb0722472c14d85af0d09191617084a308ee1e4c2a484d9031a044409f920b0dd21a0483e86a90f120bec5ec8f6b025e10c43224793934a068c476459d86be0d8c1b3848f0056120c170831308be128c23b862d07261be437e90b90dce19dc17d9203027e20a423a84d90a12167407a89f70a9226922cecc7b0a922d5a241c31306be0d8c1b3848f00560e142418a9f130a0dbc2ce8a9703562614548810b119e071c4d8459d930a2a4424a810b069a1674467448386260d7c1b18367091e00ac1b584831b6e24644ce81a311c9120e189835f06c60d9c247802b06d60e140858483092a238c4cd890f15c5120e1b18367091e042c189835f00560dac1c281c70906236456c89910346087c7b7448386c60d9c247810b06260d7c01583850c5a120c5578793166e125c4714b3781da125c5714793955e0dac44f81af0f263e4a557c36b1ede3984761431386be0d8c1b3848f00560e141898ac7151a262455b837b155e2b1424a810b11a6071c55e80ed034a3dba557c36306be0c4c5468ac706ce123c01589198bf20dec31690c70c2613643b781110dce47fa487c34d0b3b03b47c1431386be0d8c1b3848f0056117c316831306be167424b8b468b3b0d7c1b18367091e00ac4878919092a310c64e859c923318b41b18367091e042c1af8483038e125c48c490f86c6) (ReplayFast.packedGroup 6 0x14f401f81390932301209cc53d007e04e424c88e5177d04e64878865123100fe29e927f0e7a1d9c2df803f157e195c607403f8b7e08ac303889511ca42a43bb868f0eea1a343b687250ede0acc2f6882f155a2f240789221089a26fc1608ff308da0b741b4837306ea00fc19d811308fa04e4277918691cb0dbc4df4895a1922c4239ec53d24fe1cf43b3c341024a1d6c15182d907b6029a39ec91112c626fc1b789008a7b14f4385c9bd19dd14f64a9853c8b7f181c1b282eb24fe05f42df833f0ece08ac39e833707be04a229ec53d161a22544af88e90a7a341c2f7895f0c261db4392876f0566239465687dd17ce32046f080e7136e30bc1a08d1309ba3ec41b4870b248126de68385ef0c261dbc5f38de101ce0acc3ee8c810eea19dc0d79161136e334a44ac22b0a7a2c3444a83411a262f9c2f6895f0e9e284c640848f1959225629e8c2f12be2254474d0c9091e320244ac53d12be32b4816876f21722f9c8b981e313b114f6472853d06ca156493f817d054e1d9c39e83d709d114f62ac853d17c62c24684895b0bda1d3c63e848f12ae32a229ec3dd112a08ac1a089d519622bac5e488e90a7927564ea89571621284e3038a1293ab08ac303834113aa2fac509c4e50cb6431c2c183690a5127562f8822b0682184c3b790b922e623a60f1823e912b15644748be3161230ac4ad81af112a32a4509826b01e22752509c1af21721be48f74a0981f6142a4ecc5f1045606bc72182b5047923a647289f70bda27644748ba9157e244460b874f1bc2301407389b788b24902474c5ed11d20dbc4db890093ef15bc68749ed84560cc430391a507ba04a24edc36f206527662f684df0cb616c483749b7835e081a474c9b7035e23a24eac48f18f926fe85487770d1e40cc2d98390936f40cc85485b31df523a64b18fb107ba24ea472c8e51d2a27ea472c8e911ca23de2b78e5c91d323dc472c95317ce239458682e1091e32b42f888e891ef23dc4a9c2a714e523de47b89b70ade16e45858c51064630b247bc34112a62f9c115860724fe0f5c00588f71a25254e1a0822b0c0e49fc1eb800b12a526f62b78cec92a7254c4dbc56f17c9254e585856f18a20b844a98d0e91f32c7493e400b85d6002c47c89af81a60cda4d6c2d314e521a643491c292af16dc2d5911c923315ec53b48f9a31e485a402c829100923de58685ed05c223a68f3895e91cb27f46409061161913a62bd8a6e8383070427448df8b7216ac88b48d98c960ad487d443d86f6477c26f81450879235e0af90b4829b44b40a648d58236483a468c34707d1231e2678122916f00c470548a5835e3e62451c11b1f4d227e0d18e1c912b17c4103c5b91c8507d61b183b90d0a117422d820703ea00a216ac2cf05a9070e04f81c2881f225444f840f08163d4244fd00308263d4a44acf5520161044802483fa19a060a3ead0cd24611bbe1b581af0faa1bba41cc7ff210e192a3e0c3670f81100643a912487fb0424184409185b202421fdc3fb07fa1002416cdfb0fb901f603e82848e8b45843a285f111f11fe60d180eb107d14b6190812c849714b4298824a8f8f19fc24447c385a6192a3e0c07f05091ee606082da8f6b427428640f981fe03e23cdd1b702511d6e31e836122b11d3e0788de08d0b1a141844121820604842f092408e9704cc0978d2c8dff040c92046f5898e333234bd1150cba22f2345d0e90b021d22342c5e1077119f60d786c48cf30b7c845465586d64754811464b86ce34ca30fc3711aad07ae0f5839487a315dc1e842a985522b7a2e0c4d31c2516fe012817d0e7a1d9a2ccc62702fd15a6725827e881b44c42068af4886b12d421a91c48ac705148bf45398be228d2285d027077113f62b78d0c89db392c14144e797ce30bc42b8d1289bb33bc65684e51a250fa61b183e8896333e467d406780ce39a2256c05d0de9129602e910c882b02d441688c6881b2c1c2758ae8872f43b467943558bd21d6a1a9d02920623daa171c21d116603d447041ed94fa2a142aa8a74839f017c145914c8363192c30f417d867e35e20a6c5e108b611748c7812080e71bfc6e240378bae177c2a9402b95024632004c49706ce00240158a110012125c1b389190057124c004802b092e01cc0a6803717be05f4075895682fb332c13586d70ce243040d18956806f00dc0048497005602be7bc8ce0806f00dc0a2849700123b7446f4037829a00dc07a80730356002401584970caa1a7c83e871f0fa247cc5eb403780e600240158497029a123c6398bc3006e002424b8932806f03ac01b40738012124c1af8073092e309a039c02b06be00240398497183901ce004835f00e630fc1af8009015e01ce039835f092222d41af807309223022039c26506be0d8c1b3814d00e63ce4322407388ee27643e88723056619e43a188f71c0a01ca0b5c1cf0b3101ce0b587230cfa19fc79c826b05fe01cc4d7416ba27a26dc3e8414d892e124c015836306ce00241af862d029a2c7c559899b15fa05145628b05035605f43a1850b08822b442478ae3089e05ac0d0c06b084505f6559899b15fa0514326909b091e2b8a0a6c363092600240158afd160a137c59140af8ade30ea01bd1eb2501002624781a102fa0024057826b0dae19c401b802b06ce06c4940814c836305f40d083670f1e06c20a6c78f04d6)) (q (ReplayFast.packedGroup 6 0xcfe2f3927f0a3e08ac88d88af0876434419f45239dba1e92277c2d30eb5139e2b78c8687bf15bc4b243bb80160f7c10183bb0dc615bc81243bb80160f7c0ff846d00160eec2ac84e38ade15ec53c446d80160f7c0ff8a57219211864b6857511950f862b7857918b90f7e1f6800a8777179c28f911b07be22bc230927f1ab607cc102802881fb148429180fc872f34542ba8a7a867f181c8d9879b1d1900fe8ee85e724fe41ac2ee85d90ba600fa19ac5730dc50c4e44e85750ee1093683d91a68497184c3bb868f0eea19dc0d790c50a1a390c1c98429017a0664147868a845b0da45d64085803202120f4c397198907961f08085246104163038333066a08b439640fd820a03f20becfa302663c2201fc7cb0771002e0be803f0016155c2ad81e5091e32220f2c55b0aae259c864833e82fb0f7400540158ae2323a005c03f0aae156c005833f007e156c005855702fa32d44b380ef09323222005c03f0ab6005432b817d09320054005803f0ab6254c2744015807e156c0be919b05ee005424c8526802b002c01f855b2336093401f855b120a0b840be919b04961264498400b8456181c0be803f0ab649fc00a8341062607940f4899907ae002a189c76713c1079600a803f0ab605f40f281e9a4fe1d9a00ac17d007e156c00a89e10ab624fc2df8aef233607a424c8c6a83d303c43098ff304da1dbc29a85c31c1100560be803f0ab600540f483bb133107a62ad81e5916603bc24c89d6802b00542df8b0a802b05f401f84990ab6005448b8c0901df113407885f1205a1dbc159846c802b156c189801517821d4c64a40158ab60c4c42d8859126232545e0819f205a1ddc347876d205e1dbc85c85f11bc245cc42b836f151207a407780e903ca13bc31a805708aa0052236c46d1fe50c4e816876f05660c4a0f4d1730a5e47ea0bec03f0ab6155c0f48cb50be2259c0be824d067d05f601f85570ab607a4502803f0aae156c0f48cb5007e156c2ab902d0ede0acc2718b1502fa039c08190b51911138e01f85570ab640b43b790b909ce2fba1b9c2a5014d0cfe58a82a70afe29ea126c0eb0ac507a601f855b049a181c93f822b07ae0dcc65189550be207a41a0800b17ba47a458141e98be2156c4aa8c25205a068c3ba87771c861a34347839306d20a3c4f6833f160603ac7f9813d03d2079c90f4373807e138c1b9465795de0a9c2bf8a5c86e7156c1b944e3849a0f5c115803f0ab6181c93f85f109c60d040058c51034a195c59084e51a9a15fc1b48a21234a0b4c40246578be247a45098bf889c7093401f855b09c6254c47081a50d8a139459044e38be205742ad82f709c626c42b1c5331fe5138e2f881ab205a390c36287750eee138c33b868f0a1a1b4c147857f0afa1b32274cae10d6e2382189c53120cd093601f855b045613a41268341062627cc50989e08627156c189424b889a092a189d27f0682181c11583d70016158c2f483130b0622bc81983690d7602643cd45638bda149c5098b0318f225543a78bdc8a4f31ac577893f0e9e2f2a126c4e9007e156c12689f313c222cc4e384e50cf909362df803f0ab642a43b6902f049a0c4c2c18563184a271460943138456181c93f85530bba149c920424d807e156c85487750cee09345618b0315de238427290a2849b00fc2ad90a90ede0acc126891718261f74604424d807e156c189824d18f111b629a846c86270c4c4988a1f1781158e819865b06de2f742728bca89d300fc2ad84e91d6514f60f190ee89d300fc2ad85bf23362c845fc86130ede42e4273c53322e50dce2b88cba86272c2c126d0c918a104e68648974807f00fc249853c807f04e4656803f0a7a257c4fe86b706e503f607e80288273156409c8d090ab204e401f89f90a7a1564654895b21521dbc15983a70625081e0d182068273181c29e927f09ce04e4658822b06820f5c2f68bc9001624ec575874f093231a209cc4e7007e14f41a0822b0c0e49fc1eb800b049a13a439e813915ee2ab40a2865682731e3c1b4856302722f422b1c5f105c2479c2b189468f1f0d0411585f10c0e1aec199811305ba479c4a3890109d605148c0473d8be22c444b191e917d513a63038a0113ce13ac294865b0b0600da126d27f0682181c11583d7001617c424c879709d21cf43ec83690f1e236c56d83a70e3616ac126478f8f1e484c5df47d98c360d0411586070d760ccc04c85cf0f351cf64e88993115a1d3c4dc44e9962232144b1874f17d5139e273853d007e0eec24c8aeb09d231a232bc5ab0d7914a6275845306660cdc1b48113059113a623382f70f2e1e3a1bac60706e9139e1158607007e14f41dd84e709322b6c602892b0f2e274464281a3205a29344df877505ba0da4346833b022604da273c4670f2e3bb21ddc33f11f227b21bac2a3054a14a21b9c49919010c4e24c8c7c807f00fc29e87d906e632b4689831306c218f40df8341076a0da43c584d90fe642f2189cd130a7a0c4c669902d0eda1c94523431392be40b43b782b306262c340be833f227e039c85a8c80862740b43b6902f09a24324640845906250dce2ac8d0906e60d8431e81bf06820eec16984e886e7156461588e517c500fe01f895f0b7e2c3429e849921923202189cc2f1a262f9c2738b1b06250b062b78c7e807f14f493f8767007d04e627590c6807f) (ReplayFast.packedGroup 6 0x33a42bb820681d301f42f7804b0c2a1ddc347850d01d2369c8268c5f14e6083407381e310723ac22f7c53b161503a6138904c807700ec36d82df244a03a2286c07d0a1a18341a6810b00963e243b8853b0c1a0d340858ea51f1114763cb85710ee1143603e860d069a012c24c81c71fb214ec266c7610ae211be2378ff51da22302237c9c3115a06bc4f742e7934a06bc450425b9d862642128c0eb18a108a611482cf047104261438109050907863e0864b02130b3c131407d88de1d4c1ee846f054e14e40fd8363099a37c403e830905ce0254025860f0eee1a3c08487c104a20ad4671868a8213042412d81e08213098c432810880fb0f5c03e41e184c60b3c2f7407d86c617ac0f0807d05dd0b9e237875308de012c30684cd093218fc26982e70245133633e846fa4f629ca161c3710585097e12f823a88ab012c1b8857b13020b0c46443bb857a0e4487d91ba8637046c26683ac85b307fc1698242843306fc268887701aa48c207acd0b185e32041dd8b0c8097012c2ac82d901ea012c2ad800b040f15bc5c440e981d2086207ac46f0096156c10380f5063617cc309856f0eea16dc62f8a73161633b433b850d06ce01fc3508da686371264103846f0096156c39642198db6046c1d6831b039a0a6410c86b30986147422a84f28e5b15bc6288b0b050231fa103c46f0096156c103856f0e5a30b446f8d0e840f1ea4237804b0be6156c2b789fb12ba081c3c78c2c8f53012c47b846f8096156416cc53b1dba0cfa106ca7318be01fc2f98613209a43c43bb81e301ce1a3c77c88391d5103be0fd8a72809703bc0258c5f03f3219453940ef809603bc005803f0f5249fc02580ef01fe048601f83971b4e413407381e3248217741f540ff82060484920820d03f103be07f84e901fe002c0778ce905b23142077c0ff001633a407f8c510be6012c07f80ef20521dbc3bb82b30d1e11bc396cc5f14e607ec3e1446f98be29cc75481fb1072192c07382b508de390c29881af19dd03be07f84e9092603ba174cd0b1a0e344c116c58f06a503be07f800b045a03bc479896d12be24fc07288e081df08b407f80ef05b30a0458540ef80162a745c580ef16d502860508ac2845b03fc62880ff001633a402580ff05d249fc814876d205e08b43bb868f14e63aa40fd88d91a0508b61a3812505b208b43c542e981fe317a16cc36509a20d1c0df875b024a1e2c15182d909b2029c27b8ce705d2330207fc72d0096002c07f83ed03c62014479904d11c1201686490248e5b002c5ae90410e5a2b82050c0a1182503fe3f9914501fd1fce2ef914a8fb3046c5ec427d84fa35ba396d04d07f7078c1f6404b81ea4104759872d0932002c67485f307f631440258e9319f5012e30987750d1a1dbc34e81a500963aa447e824a87f73acc396849907f51d9e656855719690fee07a83470e5a1fcc3ec8767100a40a43ba8677218a136462f8a731a06134c2478d43083645dc2f0928507f52016937895e8fe703d43c7ca730ea70d1c1ae85eb03f60b4c6a181e104fd1cb639680f5068e0d7453981fb11a23be402187548e5b03d40058a7306c607ec345cc511d523acc0d18ce90be6080407684e99d1e323a100c6131c861dbc15a869d211e0a1a07ac2010dc615bc10080f509322664274849315dd139e3c78559248d080607a849904021a2c2ac84e70ab243241ef468b84021a2c644855719023b7452b468b8d160b8c6d3468b8016432447943e198a615cc66f42018a761cb407a800b09261a2c5c58c8112be028465640f5840203d42ac87f30ea620141f047f38a761d4e10080f5091e156c2b78ced0ab615bc2db85ab0ea5080607a88ed01ea1564100856f0fe5080607a855b0a7608023f9cc8720c2280a0a9cc5f012a1e9207ac15301ea1fcc402c48f0a76270483847f38a46054a07ac15301ea40941f640f582a614ec76e80f482a7054c58547d999de155c67b415382a6123c005868b0e9d1e3e502855713f903d6005833f0ab203d23bcc53b14e51d9e0058b8b0aae2e4a07acb7901ea15d44c140f594ae15d407a8da714611d4e687911d19551d3e6778cad161a27f45c5839b12bd1cf60d2850c8e5b156c100c56f04011a2e005868a8da717c42f98b648d8b161c68446bb989e15cc65d415380161834585815310da1a2e2998571209a2e6233ec09518bd07d626a810303e9195e146921e83d33ee40f445ef8ad208f22e0c6190ab9080663f906113f507c62f785c081ff49fc101889a81f303fc10081f101f10c1e37181e7209a45cc59940ff86ca1de418580ff05dd03e61b280f905de0c1a1fec2ed07f918d644d83eb0bbe45122e0c5f10be62d9a2b1c0f5215507e60fc90268a7b20e462f44e381ea381a072c44d01c90eee16f85f320524184826826d0eee27f40f180e70d1e20e472d42818be60b7c1404185808a011c0c2439791f61b8a19fc4e3072d0c7e121831f0479002e00583bb0a7a4104247833f0ac6156458c8aed0932255c58045638016410429e85628b7f2ac459089db158514f6005853d0ab216fc76e833f09c514f600583bb0b7e3b748cd87a507da14f42e0403f89aa17041f680fb007d16fe24783ba88db03ec1a843bb8776002c820800b08da158e3718edd0a5f15d4510446d88da0eee1dd855900163b7427145278ade32ca1ddc3bb0016))) (q (q (ReplayFast.packedGroup 6 0xec004811900fa07ec050824504b6323c4b680fd1415046601d80e901ea012c2f9860f0ede42e4371908d091e1cba074c20d01ea012c2f9860f0eee1a3c3b6902f007603a408c807d029a07d4090822d043a0eec1b58a791b8a2a0a116c50302ba012c2f9860f0eda1b6c817876f05661b9c23b8d1517e2348c172836b090639f41a983190e76165406687d10cf907d602585f30c1e1ddc347822d03ea0dac2bd88c90f6229aa116c96d17e2229467d421d8af628e20faca39120643e45ed411981d2083407a804b0be6183c3b6902f0ede42e401d86e3091e046483681f5045a04848be896512da37fc4b840e9843a03a4125425b97da37fc5fa424b843a07ec03e803b0012083407a804b0be6183c3bb868f0eda40bc3b786e7049609142bb8bf08497342c6828dff1a1d087676e804b0be603d4307876f2172083437187770d1e096a106c0f51872441407a8c391dba3ab208cc8c922fa295207ac0f520820462100c2e3043a24c208cc20100760464106422d84e23152106c04b0be6183c3b790b9041a15d452b856f08c245f4510420d891a012c2f9860f0eee1a3c2b7857508c229b44e490968403046409dc56f0aea291208ccedd01eb29cc07a81fb0ae23a8481487770d1e1dbc373803b0012091478140f58ae20464233856f01e9046608c80a100fa3ccc2b88c7d045a321208cc1190142294a08cc04b0be6183c3bb868f0ede42e40508f330ae22b6c62a908d03c6039c3cb8839188d0286247803b814200ec08c8edd0a410466103803b8232410401d4121990e323c6ff8c9080770284773803b0142046403e804b03e2183c090876f089a08044b2895d0a2e04ec48142018076028408c807d009607c430781210eda1c9408d8e5282433b2463f4119814200ec371812101421b8c02585f30c1e1dbc85c8c5503c60fb4050803b02320834371804b0be6183c3b790b914fe07d663f917d12b9046605086e300760464090cb5b219223c208cc04b014218543bb868f0ede42e4371803b05be04647ac908d03c6039c29e872e822b10dc1bf40a18c1a00ec05080ff9dba12843d2853b01cb27043d640a1840e028407285710aea24ec76e88c281fb03b40d1820081cb028407290411dd503a6101841f0c69039605090290ede42e4072917d1f790396050803b0ade31aa050c0e50142410462840a181fa028407486b720521db436d874d0ade26ea07ec0a120521db436d874d01ca01f41b280fd0ade2fba07ec0e9089a0394814876f0566012c6b180fd05ba080c8c5830881fb028403e856f0ae20ba2074c0e50076410474740e581ca113407480fd0ade238486a85190a76257a07ec04b0ade259c47082df1ac503a6306834d0236012c0968fa681cb028401d80e50ade24c2072d0290eda1b6c2b7811b15c22f6464a40a1814215bc5a240a1807603a403e80fd007603a403e853b0142242c46980e5122102862b780a081d303a48208ea081d3012c01d860d069a04b47d380e901fb30044868281157103a608d80e88143028460440e99216234c48b844d05be44d4489403b807603a40f8804b0c1e1ddc34780fd09323b7407f881d103e206c4788b4316d22dfc51781af0e8a38745ba824b0dea11b44d340ff81fa3b74306804b093200ec09080ff038e18fc17381a30aea22ea07fc0e903e2012c307876f007603f476e90b909aa03fc08a90af0aea28b47b28a24824315d451340fd840e00ee07e803b01fe048201dc0fd01d2012c24c803b060e29040f883670ed607d426a860f0ae22afc3428c2a860f00ec24c80fd01d207c4025860f0ede42e4616836d14860534183436d908e467426a804b0c1a0d9c0fa8401069a3e9a01dc0fd01d207c4025860f06da053401d851b09aa1432342c51b0d9114363648b0a86db03f407481f10096183c3bb868f0ede1b9c85c836d029a1b8c53f8c550a1a29c20a6c14d0dfd0db624c80fd01d207c4025860f0eee1a3c3b790b906ce1dac0fa86e304b7315484681e301ce14f207ec04b06da3b7424c80fd04b61cb42ba9041147e25e445f839b1429096e3068499038e41041f6834d03c63f64826908104b518fe7ec9041069903f6025836d0c1a12640e38edd0ec23f6407e834c86db29cc346804b01d20db431f84990ade1d3a31fcea103f60d8c0f8863f0ae21d4c4568573123a134c34280e7093211bc10047538c1e1db436d874d1e0518fe0f8860f0eda40bc2b8863e86db1a341b64521945e15ec5cc41f383e614840808fde8e5b15d451e403b8096183c3b6872d0ae222144ad803b16111ce6464857b12d91cb62b88ca88d931dbc85c876d215e427a01dd04d0076369a07ec2030fde1e941f580fd1c210b9e173899e8d43271c0d789f28d1b15c462885771872282c7da8d028c7f32a46568dff19610db602589fb12ba30b41b68be486eb0a841ba46218c4218fa158c0bb056103fe89680fe82570ca4095445b88b621ca345c0491b0d01be016806e8cfb064c39c4259851a0962006c18d0019192e05c86c88c7f189c5e745ef80c64932158c18d24950466603922112290456306834d0096126430a87750cee2a3454988cf152e06bc8b08a9508b249047ec86150eea1a340ae80e702ee05c4158813d1eae3f2408a811911ba47640a5450d8caa2f92200d223080108365c4857f145d03a6074853b040f) (ReplayFast.packedGroup 6 0x178c7228d4b1c4622dc6ef414d8b3a25a4499890712c2238c4a0844d05c21f1c13540ef81de0d043df822b0a0611a41c6830d029a002c0a783a31f123c347d3901110463f6406480b7132d053e3ad83691f121e5c45c820109160e0a0a6c7bf029a0e8c4118ecc829b1d6c2ce8f850b3a3dfc7c485bd1d9a2c7c5fb8cbf1bee324a077c63d068223fc5394037893200661a080ef0c0e08ac93e841f05a60b4411f820f0032470c01b83db0b4903be4d6834101de090207bc5d508d903be23484a101ee0cb419382230bd2053c0a6810101f603ba0a6c14f01ee0cb4193814c829f03dc0a787bf044e0d8426a817f23ae4902113c341071a1bd4532852082af167c27d82ad05cd05362f4814c829f03dc1d2832d064e1dec2f4905122bd03de1a0824108d212842b4835f0682089c07b814f02ae05dc183828282af414412a83e2829f0d040ab853d029e0ee22b4c34102ae14f40a782230a1a090a29ec46909420d040ab80df8252037c8fb83b88a6f08e4094852f80460064107448b840222e42c68404829b122c0a6452189f6208c4a78f0b1fae3f1c3808f868a3f1ca4889451b8c3613247cd4519a20635248a045138c7241ca072c51308d2039452745138bce181c868822b0a3e446c45788688a0f141c6a48f4c827704ec883440d89b205442064511957e06bc46d450da1ca083a27ec0f1190113de87b91f702fd131e2c68d0e890741fc0b7447d9bb22e72239c7e508f9116e12a845a88c31d6c230809088db17742f0886888b32c7c2aa8b168587131c22c82c288c313dc3c54455808e083a21bc52b0aee3aa220fc02305e2088c8e143f387de45aa0fed0b90dce0fca0f7c1ef03fa282441443e982120fa44328a7e8803174479743fd81a645721f9c26b0dca480a1f4c52b18bd079680d8e3302fd021604281e487af1b4447041098096042429585771a050dde2bb857f144104262b880750dc61b043b790b90aee0dda041c08302110f16251904487771b7485c853318a90ece2bd8a1a8543002c15043898a46317a1bbc96d141606a45cc436d81e220b21b5c62d0c410c6e2ff831a820b0bcc08241d980ea07621b2c537245d0d8e05d83f286bb05743c9421b82ba086a1a9c95d219231fa1a4c91d139a440c625430b86c215aa041c0430105087610e87a683e717740f9924086131aec2bc856f18990c1e7258adf04c6008c19c4085a19a021410c41e5837e13441b081e4843306fc26882190fa908762b78579176d020e10e8083013a098a182c56f19b10b6e7a38c9084fb11842b78738845b17fc1164045808a09f2167c57717f90a9e0738120845b19d483c420384062db42fd8b94840717f42ff8cb682431bd40904075840601d4153822c840741041018ed6848f42241d342038406091c15380088103108c02180810836027c7b342a1971615645c34271835e1ed203ad0410406002403a834904e2080c03a834900120a5e2bb84fc850b44cc4b741e1971e15dc5d041db83c2258a07cc823061101d603a876901f101d6101807506c60d4a07cc07506c629ca077c3c503b6457a03ac0f90ed201d46a18a7280eb03bc03a80f90bb6367a07cc0f90b3e080c0048385050903e603a83d724fe03e20f0c57f119903be03a820303c203e489384d701dd092e3e28dd083c3092c03a802703c2091e8208a7283f7091c7a08f4883c307ec0f0424b8496080c00491e081df37c4077424b8ed2317a123cc95191a324210ed27504fd05ee9278c9282474a0c5d2836f06e22ca2077c24702f501d603a849f052e03bc0fd83e90fda0874021904b061201d424f80ef07d2350c10184932446176c1c281230496168a091c5130a22048a125c075093e03bc10183e9052e07ec10e804320961fb4183422f84961c3c46542298aaa25ca077c20306a501d6077829706160c141fe821d008601d4121823f059e08a4117425b84b615e42bb8c5880eb090c11f82a1045e0f74121823f0542080c2ef914b0bae12841d8862505b601d452442978406127414b81fb06a7002483242978bd60c142ed830b08e6127424c8203052d0d1e479857711dd0c264f885790afa257a183ca170aee15f45a78c6506f62ee2142c97703624002114cd4305da07ec114826305090ba687f84bf04810b9e0d8901685c72e6c66b42dd8b0a1b12161d1c108e9096e631857d1a2109164b5893d1a8a24b211dc57b0afe3442101c23b01df080c077423b848a0d1c1ae825b0ad208ea156c6090712288c26d8cc2850315ec0e5425b868e096c1bb42719a2215c4690425b8fe629ca125c57b0afe257a122c34706ee1fcc4d6411797ce344c4af8b8b022e32b2055cd93230e02ac7aa422d8ed229ca10ec7550615083604e81c483a7090415683b2838318f40e041cb83a6072a105c3a72126440a0e5cca31a0213ac0e541d3a2ee074c0e541f78fca41e20fac3550f49053623885e28243384493c84d323a6108c022850b03ee020404f91d120e104665898ba304d503f64e0841a81eb3dac2d790fa81d338440fb820b0a1502862b7852e80fb15bc3cf403b83461a82004c00900fa2e6401d912080fb0024891803b9dba081c004c0f5041a03a4004804b0be6183c3bb868f007611545418a0f113e25c201dc04b12da282c1618d22801303a410680f5009617cc30787770d1e1db4817876f0dce)) (q (ReplayFast.packedGroup 6 0xf9c34a42ef81863f8c7808001250a0f240b886bf02623dda129c0791fda00040c9819703323efc7cb8fe5065221d20c5c00d1e863fac03c8fed085202a428281559fce03de209918904c1037606e8d8e801b3fac03c8fed0852000405480c1017e3c047f18fcd009214140c680e101ee3f941c7828f05621a9439b84ad09e200347df40f781ba0ca409340e19fd601e47f680bf1f9a14140548f970a9613143538649074901e60008feb015212042088fcd03163f9c780842501ee00cc32e865f0cc6004c8a4859b01c23efc03c8261009e06d47a18503018244bc7f184a3071e052c7f280cd086901e6240919304a63d0c2088fcd01c23efc0af8f770086000406b8fe7084a3c0407b865d0d2201e47f5809b094602b47f483c105de041a070cfe70822109478080f70cba1a4403c80011fd603840aa8e2907a5094e7f38411084a3c0407b865d0d2201e47e680011fd605841298fbf1fd203840aa812b894602b203cc0791f7e05747f38001090210447e6818b1fd602a4780842501ee00cc3af865d0cc6013c7a180130b3603040da8fe30a060e3c8978fe5094604ac0a580cd1f2d01e60ae8fe7000212042088fcd0316175c2f08feb015202747318f01084a012407b875f0c923d0c060807700f23f8c1b287b71fc23fa421381ce8317062c0c48fe5086b04ac7cb425382ca094a212c411090200042ef85d71cc639943cd854a8823120404f8dd087a7128c1e943c98002175c2f0809d1cc6099413483c887a702b47f443c986ca3f821d2d16d1e01043e0ae8075021d094e1d28f76818b0f247df40358af61112000c0011e8603041204001813e00047f78fe709023fac0548413018a3f8c0618f01006a0a0c7f88253208d0a0e215828284a73f9c7f5841300d600040548e631cca1df41298fe9084e110c2819156806b3f3438a87130c92452401a4253896a10d4825912e818b00047f38feb082601ac7328e63013e3fbc24082b50b7a3c0406284110a1e13e4129842b1fd23fc44e084b50ef900067f5809f013a3fb421480010a0a3f341bf80c31e023d0c7f183d308233fac0548fef11ba16f46cc43d38002027404f8feb1fda14147e6837f07a63d0a049d0571fd101461e98fea801b11dc61440019fd63fb421480011e8603047808fe308221c54324800c80033fb40008f0101263fac21480a9084a3f8c0618fcd00a23ddc09a81650ca21d72212c4110e2a0f9e32488dc80a33fac21480a900a2199c32183e680a301443ae4035806a1d74200cf7700a3152c24291f6801b07547f340019fd63fb421484011e86030405f8fe308223c040248fcd1fd610a40548711000212b42a58e811f7d000602487150e221924006800100a110467f5837986f23fba200cfeb1fda10a4780802d07a61f3a1f3c44307a7104c7f343a582ba05847df80d51c510e8e7e68f010a9604d48698f76873324a40d588a68707370c6e0862e870317f41b8858d10110dae31d87068673167c80c432f80161dfa0fec783033607f201dc03b18150cb62ec8ed4864f03ac0d481a509050c4e68b856f1a350c1e3cb83e90b390bce4bb83e9142d0bc627289570a3d0ba627286f313890b9e03a86e285c712e41ff42d9877e10441f3866900e10b4605086e2857f1164587401b803648da149c00b07d10a0e2d8844484bf2e7c1f48b8a84ab128c27d42278202409a111c1e30aa108662fc831723524262102c2df06e2459a0fac1af20b1075e85c82b303ad07a6906850083b703ac0d291ec83af0bec2e190dc82331a3c33f8681023107060648e20829f0a34701403b8d42069401d8c2481df03bc0f48cb0829b11342fa84e5138a1e14356847a8283139422689c50c661e0c3c382b30cee213485a4125870a004207fc42708161b7a07bc03300a2447c0598fce81df07a417140e58b52072205ac639118d021612a8107235e26ba022ceff0a6a3c1a01bc037010a02d431e8edd01ca002c1a08fef0bce0c34120823f1e1a09dc7fc84c1222a197446e8f57057e40f402240e58682039205ac0f7068214ac18684671dba02d407f800b07da3fbc8048ff909821acc88a85650cba0904786803311ba0f547ab8409008902d60eb825e810b00dc23485e7068203bc16c80b502160dac250863d08c2070481d8084816b0d0416c82230a560e3423382e901fe002c1f68f0d1ff2402411880331ff602d4029865f0cca159432783d507a6242420483bd0bde3d5a07fc46920c903be01b80ef08d203fa07bc469094103be01b834105b2088c03282050a16189431681f480cb384429140378682006431e803701de0194085836b08c213440df84f70432456c1798401066d01961a080ef006e0064234812506d2050416983a30732019423084d10f1613dc26c88231d9a002c3bf81da80cb006401b80ef024a0504048839907460b4c1c0834108d2019400583131f110196212859d1b5e3ddc77a8f851eda03dc0a7806507b605320a7cdaf18520cbc09487091ed248bc7b9805d030e3dec01882931b2505060778341048104961a0863d071a049419888ff1852053c1138313061a3ddc7c18f6902823dea113c63d068223fc87f802305e20ce20a7c63d068223fc29b833081df00dc00c85030682088c11580ef02163df41b5815d09de118426881bf024a115423284f7064e0cb410c915b20f6) (ReplayFast.packedGroup 6 0x7fc859410591da2c0a07fc8ed00f103a626980e881ef0db463b40b1816203da070c00b003e035c18980f10125035e0058c8281ab05cc08a40c583ee4582056d14f20f102ae0f180e700c902866288edd04f9027647688e08137139440c408d80ea2a4a041c0ed01d62a4203cc6e300f22b840418afb164217b447d807107ae2662041c08d0a462c8404d8b0300f2012c30a876f00e226643ba86770d3a13242f6808321d62f8426c8aef022204fc100816881371b8c03c8ab1009618543b780711332028415986e70992023430d84a30bce2b84405880d0a061e445618b210b7e28cc0e8836f0b22164c2b381a7033a0d5c46b85c4811b3a0c5864079872e2c2c038809b011a1b8c26985e90c3602843c8807881370234246919b0096026c744860e81372bec09080e71332134c211806b02da0514558408d8242039c025899909a62c0c47081a50c2a1dbc34e81a102dd022e2f8804b20560f948384083834a238203ccac3164226642468aef11c21a4c55840718dc621940504069808603540ba8106809f013c2b782e6809f15bc2bb8352807b009c00e820e803f49b415f400d813a0a949324001809e3ddc780802f007a3f3400f8fe900c200340008feb1fde3f9c05b911f00f2102c93f83bf107a197433385350d22190c7ee80ad0c620a0c2518fe31fe209dc25d843b01163fb47f284e1015500f601e8feb0a0a007c7f4800d1fce01e4780403d9fda007c7f48061009e3ddc00684811fce00f41df8feb0176109c2058f011fde01e488f883d0a061974333853500261a443218fdd00e218c47df8fe304ee032c0c382c522861a2c1278fe0803f01a47f5801f1f9a02347f68505085202ec204844301063c02046c01f1f9a013c7bb89d31f7e3c0425e84a320b901a6034801f1f9a013c7bb90450f6e128c7df84bd1e0101a600f8fcd1fd602ec7f684290a0a3c0404183ae803f000400680691fd6031421989c1011a3e5c7f38f01223e19247f58f01016e0124000801f1fca0654120809b1da64a3c7f0408d825a023405340c59fce003406b865d0189035e87e84811fda013c7bb800d08ee12149358f96811b0dd41204079a23e0fbc07f404f809e126403c804f0a0600340ae808d1e8605dc0ba8fcd1f7e061c7f38feb017606d43538649018b447c780408d9fce05740068f010ebe3faa041c0bb001a0fca038c439011a3fa409584f8809f3fac0418f01018a00347f3911f0cce190c331859b0cba004c87e8fcd017601c4073815d0ebe3d0c0ba8fbf00ba061c0da85051fda12048fb8f970f7a48cc02789311a5e3d82062c07100f1020e7f58fe71e0200040e2800d02ba05dc3af8f42809f02ec0068f01009200cc88f804f0cba198c1c6859b036a10fc34c828905723f8c3ac823e80e33fac23384711fce123c038840901063c02049c09319162582049c5570451020e0068e631cca02dc019911f0cbe199c2b28643079e0f541de83bf1fd23fbc03489c1050614d47f88fdd0f0215343e540719fd612747f38467001a3c047f78033223e197c2b280710816024a038c00d12460f542ad8920801b00347f5403580961582006c00d01063f3401a8f77078e43840bb80011cc6399403884191c5d02ae14a929e80e30f1c35c841a806b3c047f380b702623e5c2428129185200947df8fef006a1d8c4e0870d1fda3fa47f884a7081602b47438282806b020c7e68f0102623e5c242812d02520034031800107b6041400fce35048100360068fe6802f02c43378070801b3d0c20980390156003401a80691fd210741df83cf00ea119c00f80170ff604340788f76806b3c0420980b101063f3404d81d50cbe199c8a48643006a1aba006cf011e86190400640ab9e023f8c7a183e7082619b438a86af0d0e1a0c13282691fba3fc41558fe0813710ac2148ff123c63fb2041c0831e01022614f808584f20972041c19b026a100203cc075021501462048388801b199c46e4001813600042eb80831f9a01447a18f0101120574006813507463ddc1758043010900360288f431e0201240608fe300f23fb40418fcd031a3fac282800d08520004054916d0cba198c333859b0c8636340dc86d91f7e0ae4256409f8092063421481cf0c9245b2044c0511e8603047f180791fda020c7e68feb0a0a10a404486ab0c860de2044c0511e8603840608fe300f23fb40418fcd031a3fac282800101520ac40da838f1fca0ca41d1405180f23fb40418fcd1fd6141421480a900a2110c3899149011201c40168f00811302247bb80831f9a00340ae8161018902267f580791fda020c7e68505085202a40b281548107000404f809d06fe030c7a18fe3010609941348fe103be0972041c0830cda027404f837f1e863fac4198fe68107020c7bb809d013e0dfc7a18f01000219243ae813101ba3e5a041c00d00f23fb44588fbf0326000404e809f06fe3d0c02d8f01005a030c7f18feb00f23fb421480ab051e0a2c7f282a91fc10036251800d03163efc0418f4302c2058c7e68f7701860224023823881130004251800d03163efc0418f4302c63ddc06b80791c76043a041c07900021784251818b08ea13243168e3b1f7e00340ae80bf1f9a057c7bb80d701123cf418082ed0105062e006815d250a0002006c001001a3d0c0c58fcd1e02094c06e8f9706ca48cc1778fbe86cb)))) (q (q (q (ReplayFast.packedGroup 6 0x17c0fb80a500b2016c17b81670fd606ac3c681c701d60c9c3eb834500ba016c79f8fb700d23db20b3c0b500be07dc052849b092a062c3f140b58af61eac03a880d00c2068c05a805d00b603ac0b3869f0ce241f437e82ff10f609cc89d40b5847e07c403081f700ba016c0d180eb0af6059c34f907d0352144c4104061814a018202fc05f0405018682187c880bf02d444580b500b2018402e805f1076307c4244061816a018402f86eb0cd615c42b6888503be20340e8883a83bf077c44041d19102017402f8d5b03c62a1a05ac0a5016a07442b787c883a3017402f81d111fa1a6c2a2856f183e20d20e8c059045102d62b7805903ee02940e8805d00b6017c3e48835108a21e460f86ed0ce215e442580b50dc6221c24d885483bf08246ad40a583ee016405281de849303c4102424781e231da0efc24f03be017403a8249048e1f6c3e98253241109260ef822c848f077c123824f03be096c37c824910760af489d879484b7017402f86e70af6307c41d424986de0922129c7eb0fbe06bc3c6424980ba017c1ab86e70df246f41c881af0491093e0ef87f50af62262124c78d0f320af43d542478fd615ec43d422d8fbe15ec42442298ade2112101c2491131077e43281df0af215cc44541df909e15bc42540a583be0d9c6cf806100b6017c30d8e79014a35ec1018d88814b39e41a7861b00fe45548e482630022029476041df80b201d431c849b092a077c11687fc83bf08a40ef87d28453091c07882290fb615ec41d42478f1a08fe2bd87aa845b210c3ce8851104e39c437486a90e9a41cc40b405980b2127c0fb42039f1a433a0c5c05d00b61ebc3c6818b0fcd07468568e788317091c4434059831601640fb8075040608b411f824f093a125c0e8424f8e6a1a04738849d104d08fe24e87fc845b0174030805f096e1ccc335822d0dc615c440888070ada14ec442422d80c2017425b87350d021cc438f913d1ce21e52101c203092e217a114cba71ce1080e3d188030406127442942039bee20aa0e8c05d00c212dc80f88508317016443e886b092e2184229805d00c201d425781050e6a1a04738811e80b307dc03a820300b215ec2bc87db0a36209202cc2030c76179402c830b03a2041424b818a83a3017402d8e710dda19c444381d080b3080c02c8229045a412473886810f12124411f82498ade224a11fc56f103a28ec431422d8c761794116405980b2080a116c7fd0922062a02cc56f0c3601641168854845315bc43c41d18af615e40e8418b90222004185818b0f65080e31d85e50c36016444c887b1076080c41080750452216c116c491006d08a602e805b101a39c418586ed15361f32101c05d00be0b941bd835b0d021e24560849710cd07de44b856f111d07c603a81df8af620320e8c7bb0a361eba0e7c09d04d60592062c0c5020907167e98fd90a6a3f2a0e1c8ed027d06e652b90c904f9069e6d78db10c5d06861cd867918ed020e4758083134203c44c2417b8af628620a6c57715d5035e2c6814c818b09ac08f40198096039c0498075003e03ac0d081a701ce024c03a801f01e2035c075804b0342123c18981b9018a070c2aa8caf02362e3400c8c3102f6123c1898555195e024c37a8cf119aa136c2dc8f808387024c0738075003e03ac07881b90096035c0d0848f197e05ec67f86f519ca085c1f2825b049200aa00cc3410031031606b81a101260c4c03a801f038603146888517093213542478cbf05be33fc1dc86f5089608b467240c58626035c24780930aaa32bc0bd8cf10dea031466a41c381ae070c0e2817b19e1071618981a109aa123c65785fb07721bd42258cd509b611cc8b041c381ae06841898555173e070c1a080d702f60c4c2aa848f0f8a33fc65f84d507721bd422e84f919ca04a426d85311f5d070e0d084d5091e32fc00c849919fe1f141dc86f508ba13e4672812909b63e9200cc075037e006430d81568373024c03a801f01e2035c07580e7093206e4273819b0016123c0f880930dea070c2ab8559054233bc3b38cd30c26460c83c41c38dea002c0e184d5091e024c411800b012605a41498361054233ac6548ccf149605fa0e1c48f025906e60d0819b034f00ac3ff825a8343281c4ff417b8932035e06b817b19060fa42ac8c7c8127024c4b3895b0ab60c4a0c9c193079611ba0c9c3991215062e2bc856f0326062c272857719a2051490386bd0c9a16b459f41938aee062c0c982f1052e15bc6a88c2d0a3629ca0c5c193031612740d081a70b1a45043c38677220605340dac56f125d069e29d81a7138a1e1c33b910307bd069e29d85871aa230d428d833e8343062c29d81a1060a051421e917f0d7a0dbc2c38c3508d22e420d0c18b093a16348a087830c9a15bc903814d18dd06762b78ce0831714ec178818b0625064e0ce819302ba139423b81a1034e28dc3c385770cee0d220d3c57708d22d2a0d0c1a10a020b3a0d0c7890aee1a3c22f8bfc833b064c272818b0a7606746a88bfe833b12746248469123e203c5a6419385e2248c63081a50135062e8a087870cee440c050416d99f233d2036c06d0a59035606a8173038505a603a834c82cb24142b7890282c706bc0f44161831e48ca074d27901d105560f88202827f01e458f412b91aa170c8c8411580621a5c0a7411180161852087c2d30cf6) (ReplayFast.packedGroup 6 0x17942f3800d1a8e35642de80511a21001e04280070112153c7708eef016239541198ebc816300c42da829104e6487a044c0071ac10216003800d1d55001e042800d000e08cc74b4085810a00340038d471d4614fc72092890cca186401a4085801a001c2db8ea2800f001c2d985bd0a9e3b92003c0850a7e001c1488089046600d400692670c8e199c3f4854f1cb1022600382910a9e3afa003c53f010a1794112822b0bd604fc00692670bce022404880a7048602c435186470d8e199c163928711ba09940178006816314fc01a40a7801a499c2f280350d461b1c165838d02d1024672782331d6d022601888bd243e19940f385c0810b08ac2f285eb1ab216f409f80bd0a7e08442f3808523320fa42ae8b8b1a261a8c30986c70eda1ddc81786db04c644e414782ca810b35642de85e70bca34446a5823300a334f429a8d52809f0a3494688bc801b49fc0064023809e0a12006c2770c52179c31185e50bd217ac0068091046a08dc02880a70046042c0528da11b4636746968031016604cc02982d50cba14b425091151b6638fc186872b0a29008e006809100a209dc31486230bca17a40ae80231a7202146148d310e9605d42508d292096140c6a98d590a2a02c43db84271aa902160488235001a09dc31485cb0b8e18ac31185e50bd217ac91f81811efa030425085150ec6154c21c8372804700340488051014e08dc11a82770c5218ac2f485eb010a385470b8149016a372c0bf915d0302008c04480b71c61022601881cd0bca1fa432e911501b6389c1ce8169061a1c840448e1a82ff09dc2f285e9094217ac7be86290c4605d46b9904b1c5614d44188e2d05c614520a4c6290c5636740bf81311852372a042c00d0122014413b86290c5604cc09a808502fe30a46cb4085801a024402881330166057411b823504ee17942f480b51b9e128401887e90a06197c33191490b3602140ba8d6d1bca09846f440859ba602cc0ae86290b8e173c31585e50bd217ac8ae81811b8e008c0c381b7071a05a4186833b0e420a8c0428dd6816b18a431585e90bd630a41fe40a784ee18a431586230bd217ac71b8d6105ba04d46f783831852029a028c5eb04ee18a42f3862b0c4617a405a82d71c6e358417680b322da140c333864302920574085805107061e5c77085770891052617685030062382c6ee8def030e30a470740b58bca0a142f3800b0e320b4c11740a781a6062a048c00d0bca3af413b80b51c4618a431586231a960a7c09a91f7034d003606182791d7a012c00683db04f23af46a582770c52179c31585c90c4617942f485eb003e006447381a7075220dc8fb810b1b0238046ef815d031e033446e865d002605243228160801b172c2e38091014e473400681b084f3179413c85e71dad09e611a85e5075605a4186819b056a179c00581111cee1ddc3478ee104f20a6414d83952066261a176c5e50bd21282175c2ad07d203ba14fc29f1bbd0b760998d6085ab179c2f285e90bd637bc0528d9684ef0f7413b42a58b3e0b520d8c5c70b9e179415182a5066625dc0d88ece85ab06c475f429f9a9604cc711427784ee0bac1ec82d484ef179c2f28277005509e616b8e031ac24454018865d250d09de2f385eb0096167c77782ed04ee0a7c72a82dd05de0fa41868ebd0afa15c437181e7046a0d0473b8d610536380c35991490d5e364413c87b885df0bbc2c785851a250b76025859f1dde179c17b82dd1a090bde2b882f685db17a4025859f1dde07ec2f38e9105da159c8a842f78aee345216ec2dd1a0d0bb60258e910ace179c17682ef898e342a176c5eb0dc6432466e42eb8bce21fa16bce55046e3af202dc58d0bea016a08cd1a102321e2202dc36f00b64682055c2d70156378a172d06111d903fe03a80fe802b15dc00a42cf80ea18340e1804f18a2432427442c580ea0eca160c725023611fa0dcc07500f1001e73a8455000d020630681b9038501961f584d301020192158c6d30c261dbc81b82b081e70b04640400f86c2003c1da80f301210afe3e280a6828b06940a2847c84c73dac73e843106e20b7c347867f0cb20e441c98c5520d202e40c682628573149c65a42b7916a3022158c377143a15ec03c42af899e0cb437842ab8ade3242154c56f12e101664b885751199015e02c8056811f016404742a780b21712150c05925490a5e02c8362852b016482a428980b2461a141c059108109a602c82b684c7016442e425d80b2360a12dc0590e91094e02c84c2849f0164874421f89c64812041c083043d08fe0168656845b27ac114d06118e108862b88cde843727a48308c6e841318443b790b904360bfc1538208843718443b790b922e626d48308bbc8413012c308876f217245cc5e985731769080e514897d0be60b7c8f380a083fb15fc57b41f78cf22dc2041c21b010607c44ee8679115507c64938b55139e068463341df855e339a0ebc0f103ad074e21785e90f950746311862b076e1c620c5d15d0215059e21783030e7d02d60258284814b1674005830680c311a4243863b06be0b4c2d081d30442090202fcc450af231c202dc1fd232d016602d80590c2a012c02c405d80ea070a02dc05b107601d43b786e71ce201e402c405b80ea15bc371876f0dce39c441a405980b2016c02f822c80b7017c05a805b00ea1f4a02dc0b500c2)) (q (ReplayFast.packedGroup 6 0x6601e801700a2001c2f285e90bd6011c73780191b72042c027815d02ee393c0378d8a8033007c02385e70bca0064770401f800e011c737803d002e01442f285e90a7e0f7400f804f1b7200bc250404f801a499c2f385e90bd6042c0b3815d02ee09940368d8a805f179c2f285e90bd600bc027830d02d206fc183404780a216ec002403d80a200142dd8eb6800b00340038241007a17942f5813f001a005c9338051000e179c3158623008e0a34033838d06820edc165825f06d21b1c16f86491c7a1fa40298005005e00cc92b82fd0bfa1b3c36d831922e238aa033c051000e005c01e8047051a17942f5813f0bd21c64186811500ce021c0428c3f056e245c08880f11119021e2f385e91c2a38dc00591691b3a059c13284151c5502162f285eb027e0c3414680490bd20a5c358838f010a0cbc09c8c94810b17942f48c93050a06bc67f8493197e11341648d2680cf0c342f28e310d6237a4770832100163b141c78c3e808f00349338e6f1c2e019c02380530cba199487e864f0d96399c2f285eb027e1c6418683211ba60624099807b13960a1408e85f1019e09b2033ce17001a18ac311838d076e49cc02380530cca199c3278643059635fc36c80971cf639cc22387510e8e140c1ee9156808f00cc735403d801a005c9338051000e179c2f28047007a0e341a0839f04be021c13280851cce0a3c16586c70c922374029802f00cd02162f385eb051a0b2c36386491c7a1fa446e8053000a00bc0428da11b6614bc18881271b2d021e006926700920b3436386c30c9238f446e8053000a00bc033828d010a36e46d98311011e365c3958dbc810b17a42f5810b21a605dc6b680db1b09019e2f485eb1aee019c6d1403d801a001c11e8047000e179c2f4803d1cee0214132871902ce002c8b48da2810b011c003803d1cee003400b92670bd217ac38c800b22d2368c085815d02ee35dc036c02d1a32237201ec047001a005c9338051051a00f416386c70c9238f40438258807b0144023819b0bca005c2f3803d04760a342f3800b014e0a4c2a08c2f1a2646545c5403d8bce17ac132852f007a179409f86290b8e18ac2e486230bd217342bf8c811106074c4af80f10705011e006801700a2001c11c80010bca17ac09f86290bce18ac31185e9008e069c01786570afe13f44af40478bce17a42f58047021a042c297817704ca08fc6c04017810a34b40368d5300a2001c6a0828d009a356405e85e90bd63df4085815d002e35740488d6508560224204840b0826355469483ff05c6456c0bb84a31a6a031c0698ef7094902466ac80071a820134028828d1aa601b40428d2d0bd217ac08580171aba05746a5800d0bce1794240823d0942059c281850f04ca34e432592431a9d02266a580851a5a01b402880071a820a346ac80bd0bce17a4366844504ca1c5438b81671c7a193c69e82cb029e0e34043c30d0e31005e0ae8429052e34e40bb8d29082600e400b40858bca17ac036813f00a2001c6a0828d009a356405e85e922d2021c0428429011240cc0cc825b0b02093a044c0070bce172c2e385e50b06154c04440858bca179c042808980323582043c97501e23252042c06d22d2001c2f385cb0b8e154c6b085830cb60a4c689406d80a216ec6ac406782ee042a028c00d1d46351c93380071cbe021402880e7047a179414285eb013a00342f381e31d56024c00583dd0a723fca028c00d1d46351c0038e5f24ce02142f385e50bd217ac6d58051010e00346be815d0ebe3a7a028c00d1d46351c0038e5f24ce00346d580850bce17a42f5851d001a36ac02886630b36197400990fd0c9201240338ddb1c323a6c03687bd23ea37f40b98e1e80db00340ae85e90bca0a1474b84770be2128428184c51c3e390c0b9839f0a1e246c6fe8ea709d60582033ce8102ba003474b8dab002637f491f80cb017e01b474d82990322023c3ab82a11d4e39fc0338eae810b014432f91490cba012400686290c563a5c0428dab026a04c470f8ddb1d02022405f806d1d360a640478ea70e56056c2878341224902260068dab0c52179c31585e50bd217ac0c18087814a3aaa042c00d0bd217ac085815d010a35f41308e9e810b17a42f5810b001a456c0bb80d31c3e04cc6ed4051801a075474f401f800e00346ac8e6f1d46393c933832b24b1001e003800d0bce17942f580851d463b8400f804b0112024402881e704ce344474582bd20420d046184051801a014493380070bce17940428ee1011202443f486650c9e08cc751862b0bd217ac05a828704fe408418f80e11d8a36e40d9810b02ee38c2042c085010e099425f82650bce1794058804b005502c60068eab1caa099c748408781120214006805124ce001c3158087071a0d04810827f016a3aac72a8e9100620a2c38e925e810f0224042800d00a2001c2f3862b0bca17a42f580b120420c7c1928087009602d40708093050e03042de80b7187e3684724838f0b1205dc70a40c1801a17a46d58ddb0b1205dc0998e1e816f179c2f285bd0a663442043c00d24ce01247558e551d9637bc018828f032a0a0c77780871db2109c14440b1801a001c315808504fe02d40588050816b179c2f2804b03d902c60068eab1caa02c42cf8eee811300341218085800e08cc75e804b0bca0a92028c0510466352a028cd610096) (ReplayFast.packedGroup 6 0x148af4009800a18ba001c49d0036123c01b800b000612640048075001e14ec02581550c1e1dbc85c812101ce031404581c31b4e3784595400f8036123c24c800907d21b4c001803700ea002c26982eb0c261dbc3268046801301d4007853b091e006c0aa80370016000c24c8285001200444fa8b83194a06a422982c10d9d004624780370016000c142801b09a600bc00883e5083500460568217034a26aa007c48f003612641428003008600dc005857717ee284467f8145197d0026082899b156605145784003893200fc26980030772117422580a10036123c01b800b09f60bac0048361107e01fc01583e9002e1dbc3b687750c9a1c9433b800f193e2dec3f88cf2801f12ac8878508800700dc00d848f09f600fc17580090006040c073801b091e003c00883e905610046001802b001f009c01084d300fe07bc77c4009870a003a001d21b020203ec03180290206089c00d82f501ce00dc247800900060e140f9852520ea0e8401e81568013001401b848f00fe05e40bb80630036002430e80110bc607cc5394011820601fc073801b091e00dc305853b007a14ec015400f82d20bcc7ff400986aa004427d83f9001e05a400480308007040c03180fb00fe089c00d82f5006e123c27d8385009e1dec00182ad07d200fc077404f800a006c247861d0bc61de4305403d87d203bc01e404788360f94254901d0b862bac4ef91e71275010e5878b8d19e232bc1cd89fe807b012c1f48615022e1dbc3b690b9205e3fdc371886f162100de2478499243601d437a8069058500be57889e303b62f3200dc49900a2039c027848f09a61084017803702221dbc85c869d093a01d400d8edd243601ac01e800b018a070c266826b0e8a05bc4d9403d80ea014490d8069091e0b0a00dc01b00ea013c22d84d30842123c90d804701be439c01e401ba43601d402784d30086014406c801b21ea0c7c01e853b0a19010e027807500a2041c021921a80a3134c37a905d0835013e01f81f8806f01d41a08143006d011e2f091af008621ca01ec4d3091e03f2018c2ad1d7500be0178edd093a3b5a017c49d20c9006603a8080802f42a449a400d8c0a0ec2005c01700160034531886507c1005e530800b10ca095a006c26514c1002e005894d0ade252a005c00d0932005c017800b2192017a005ca0d005e0064005800d002e077c0d190c91e9e2d54088904b0ede01ac7e1402f81fe005e006849f015d002e00580171835008e05c824e801b003403a8afb17aa002c60d89eb03be0dbc3fc894c801b002c00b81df001a01d44c78aa9004615dc57b81ab06de01cc57c809507650036011800d0aee077c0d5856f17a60b841b781190ff2194c0f189471ab62522011ccc9063a33244a2800b182a01d408289e5023e0c8c15e8edd14bd005e2b78c18801b15bc4f4400b94c200f4018804f002e00bc05781df001a002c011403d844200c60188017802e0abc1c440318aee003401780af03be002c03a8af700472f444f382511ec5005e663800d005e02bc088876d205e077c0118031007a435c00b8cdb0a76334a018c0470046140c0e5800d005e02bc00581df1c720cbc14e803104ca008c08887750cee1dbc37385ed00ea2bec5ea89eb10e20b847b191a306fa437c7dd922702be02ec0b58358807b011c0118503039500c6028807500a600f40184053a1b21b8a028c02300ea01445318047001a00bc05781110eea19dc3b786e703be002c2bf8bd113ce32641708f6323462f840af826f06b101460fe8a1a809f00bc0dc80ae808f008c01780af00ea01e42478030807b00bc05781df0bda0034005820903c601941c44031804600bc11680ae804700bc0578031001a002c0ef804f2346078c1c48f6301ce011c2b78577007a3844011404f808e00bc05781df05e22f1a023c0310ade123c01ec02f043602ba018c05d005f11a4006401f83ae1d0a00cc0eb01e2273a006c019001a067400f801900ea00bc4c782e515ad00be00f80190ade086a00fc02f003e0064025838901d20abc073856f0062378c5ba403183be01d408282f1091e2b9a017c019058a15ec101401f8212007c5b9402385e2326200fc04b00ea2bdc4f38de301d6251a00cc00d003233940848cd280330034672801916ee27ac02580ab0451006603a8afa801b01d424e849f092e077c041800d03e2007c00c844d08d61c6c39285f709ca480200fc01f04ca127424f8497001a07c403a808316c2325c4ee893705be0c9c0d281d70352158c34486d7082e00e409e86730d5e11ac336845119361c141e8401f893a127c24b800d03e2077c27d80750106042c1a5801f14b20a047c3401f803213947c34019a43200644a2400d83be01d4006898e8033082c0fb40178ae23dc2006c49d093e125c04e8ad7020a082c5734007817206341274005800a005c02885e70bca17a400c80070b7638c409a8022800f006401e8005001a005c9338051000e17942f485eb003e00bc7378e311b7236a40698de90d620c3c18a8133050a09b404e402f8c52179c31586230bd217ac2de85b51c6e0e0c73b8eef021636a40b3872721e6034c13d80771bde3a447068133013e3b2c3a88ee8803f006401e8005002e014400385bb001a18a431585e50bd217ac7378e311b72393c0858031022a0574186816903a20e340f2922d1bd1))) (q (q (ReplayFast.packedGroup 6 0x3401840b7801246fa05ac009024902ce00480d48163002407240af80121442056c009027502ae0048436815300241c340a780123aa2052c0091639028e0048122814341cc018409f801222a204bc0092249024e0048c34812300243e2408f8c0a00c2045c009185902260048b4280430024010408780120ada041c009131101e600481c680d3002448840678012245a02ec009158d01560048c3880a30024615404f80122d02025c009168901260048b48808f00246194039801230f201ac617006100ce0618014805f0024125402d80120e1200ac0090391004e0048549233d003e00a898a801715bc5b44003801644dc02740018062002424f849700261274784800f200a00cc02a865d0d2200041d885d50ba618044e0900b077e000c807802f085a012c1f8906b038e064c7ea40038062127c24b843909fd0006018849f092e18940009157087242c405140018062125c0078f09200a00cc02a86650c32404400089c10a7e00d42bb8002800300c4004900f0c4a003c784849f092e004c802803300aa197434890fd0cbe127402480752016106c028802f077e10b461485dd07e20fdc7d1906b081e391c03480d51f0a3f5406481c10166038c129858b0426404c72680008027003c033805c801f002401880751e123ae424b849f24fe01e40e387c509fe0574023900f001e3e8c0ee819702e205dc7e28f55093a03340168f7d200a48ec1f180390cba180480580130762052c19e83c4801f002401891bf0f8a04b46df860524fa037400740798062125c03a8f091faa04d40be80791f0a30a424e907301a6042c312862722b9011e0048f09015202cc0238fd480f300c409a817d1f0a125c91140599a0215bc67e4027893600c200ac07900b2002403a802715c2020415b8c77035601e400a8477038e04b4085809d02363d6c2bd889d0aee3b740794027810200540d080268103127c01840798062127c00482b718ee06ac03c800900620d1403a810b038e22e47b64079801200c415b8c7703560d1403a801503d2002408581c706ba3db2030c577005500560048015056e018c63480750a7631ac56a82b918da04645dd405996ba15bc5ad403b892a00c201bc345006100ae004820100750026018834b006201d4015803700f2125c3b985d301060164004857b0aee41ac040400980b2020c01b80090af6231202cc061006100260188083092e00240439260801300c4044802b00ea01dc03c808b0012113404788b911ea25ac85a871b24aa258c0878058811f00c43b985d3092e022c015807500ee18ec0478405048a0da483588ff045d023e018808901061dcc2e98077005601d48a085770f060acc8358797216902260418077011215dc043892a811300c403b808300560184044857b12f5022603b8075005600dc63b80830216022c00480eb034a3e247b69051041a169c2d58f8a810700c424b8079006e00ac0048077010631dc4988c6b16ba0e6c4eb40838062020c24b80790056002403a8077040224fc44888f2810700c424b8079006e02240418b811742082c5b540838062022403080770012125c01b81a114ba15fc0414089806200ac00480f1092e01e44d4889113c1020e01580790012021c4fe8b8b043e32b203cc469006100f62c6803c807f17d42fb82b8805700c4041836100c234fc26b87a4801300c403a80770056127c082809d001200fc5648ad3028201e42438acd0b1a2b3a03cc03100ea00fc015809d093e04140048ad3068601965478703154500fe03a8334801300c403a807701122b540158acb00120f2c03c8aea801300c403a808915de45e404482b90062022403a809d093e041403b8ad500562b2c220803f131a18ec0418af30a0e137c004402b80ea1b8c2b7803100ea00ac371836b1e9500ae0328087006201d404e849f020a022403b8aeb15b6264c0d2802b08d22a62045d1790061021e0188079a0b61dca032c031011201d403b849f020a02740328aef15c226640d2802b08d22a72032c08b010e00c42438075013a01dc085849f020a0224032898d132a15547c4899d09160502032c031090e01d404e80770216127c08280890c7606940768f6d20e63e2409681bb0aaa3d7c7c3807900c9022e018807500ee262c1a5803100ea01dc0448ad5013a127c082848715ba146457240898062180c3b94087869600c2042c2470209020e01885d10ee502065348a1d145625fc1cd8a5a80f3046c15c4077893a00c201dc075038e00ec0858f6c80e32bbc5618b2100a62a72037c06f056e37dc5d7406f86da32540b18bc080db32046568c2f161a07d4689406b9a3a30dc15c816317dd019e02f91ad12b1017e275805e80cb0ae45be84e5172d018e24b803080bf137c49c405d84aa403a01ec5f71abe42d2004c3610096002201bc49f007a127c01b405389ca0dc4095400b88ea002a028c4070015013e201800a8097132c0054047a37e0afa021c071072d00e601c82d8807f1cf4849921c8007000c2af4037800600dc1578ed6807b000c8324031800600c476e9064806f000c8f0403180063b5a014ceeb195500660a8800a800700a400c80030a4500a6014801980323b74167402f87ea002a015c0ed21060e9a014c00318bd009e0da89308043304c2b78c10800b0014126401b800a076200bc0050f350046002903e801f) (ReplayFast.packedGroup 6 0x76006801d000a37dc59c401d801a00145b7401b801a0014024400d801a02b476e80ab014e15bc045400d80ee423485c86f90d9e40bc006801b003a3dac102837118ee0e4401d85af18d5007603b800d0036423485c86f90dae19dc64a8c6d0076017c63b401b80ee423436786db02361d345ec8bc4801b423436b867321721be433b86cf205e1f740318081001a44ec1248b3b0b763302006c30d194e03d40064019809615bc0444017835e07ac59d4007800e00142c6858f1731001e003858f05cd001e0118017009a009400e851705be16542c685970bea0dc40038bd9003e006c37c876508f2018c00c4017803a0b7c01190690776005a012c57f003b0074011c58d0b1e015200ec58f0b1a14fc00e802312da014c8be80c3004e07ea00ec2df0d9e41f436d801d20d1008e4b68cbb22fa123c0fd401d8bea165c2ca801d009a150c10a802317b20dc416f86fb0f0a0e4c1c88e7d031a0aec1348057209e1c142c0827304ea0be436a86cf09e611e4068825d23ea1ad484b82a7089e115c1e680410529008e1b886dd0d5242e437d9094803b163c2c680550b1a163c00e80631975006e1c9801b0721007616f858f0b2a16342cb85f50039007e0ac801b102900761b8896d1112001c1d640198b1a006200dc1890045001e32c86a90f121bec31b8393000e0e4200bc51705be0dc42fa83170dc219842a3401185be1e0c3c2878921721aa434782fb23fa2f62000c001010201e2000c081000100365c08679194500063bc8153000200d40088001012202dc01b80b514ce0f048e3400b8c3e09240bd80c4800b00dc0004003800214ac01b8206800302040058001045649f40a180a50016023c1988099090a005a000c0630036007c001800509ea07140c48003003600140e2800b003e13d4000830d00ea0074099916b0cba43f44e5807b023a034406781cf0cfe15dc24480be8003006c0018001000b002c05086270c4a1874047841f0036007c03b80030a5601d4006818521e6083c03f80f9000a456a000c1c50176000200ec0451e19006e019809107c6002c05086270c4a02dc00f807100f201dc001852b00ea3df404b801d00160284313861d011e02cc12183c309da006a00fc0251852007c005807700ea0284312862707fa00a2012c091025200941f140298c4a166200fc00300ee003603a80608007000c014801f00ea01dc006802b006200bc4b6827d10ca01f2017c07700ea00bc59083fb00d900be017808700aa163c0a0402f89ca01d40b181af0a121d0c1598bc10fba2ac2006c077000600a403a800d005e00e40d7809b0dc600e427281f503f63e042dd82e88073021c0a08587012500be03b81b50ade035c4b2400d8552007c001802900ea003402e8b19102606bc2cf86e30b0a3f6c03c802f202e10341a8400d80ee0aac006856f007100363ee82b30e861c8c347805e800700340018058801b00a400f895500ea041403b83fb01ed000e014801f00160034312859f01860ce425983ed20d6000c11885b91ff9000e2ee800b011e0cdc2948c29000500a600f8029194615bc6504029805233042b78cbc805301dc01f82b90042002c03a800d0c4a189c014809d127e00f404f805b02c900f62c6919702c900a601f82b9004206bc01e802918d616348cb8bba807b00fc15c802100ea2bbc2c69197154d00a601081af001603c40eb86890df204dc1c9811306d2476c835401f8052014403b804f00ea136401780bd007a258c679804701e6007c588403d80ea00f403391410b1a1e0c7ed82b3015e01ac06b892a80d71f74060405180a213744fb84e50e1500f663b8951010a00f4677406780d6257a028c00b1382003480a900d0002401c312840b083616dc62b404f80ea0ae45848ceb00a234244ad81f500ee31f2005c147009e019c0ff827d009e01dc005806703fe01d40f182d106da295a033c3ed009d002e033804f0a76002c03182b88017020403a800b00c62bcc6538cc100ee250c636806983ae1be43a1805fa27616ec59d400b80c6002a00cc58f1975002e040807700de002c63b893919462d8c0eb87831bfd002e03b800b124a2d4c0348c6a801701d400580c5127d002e037804f0102002c1b880c9049201cc26c805f0f42027c00c835080df01d4040810515de023404e806987020dc42dd827080cf018c010404f80ea018c03b8067009e01a402e8021010e19e40244069809e019c03180c7015207840d7808100ee046c7d38f91016e024400a8f9f0b4a3ea403486790b563252034c07500dd013e033807500ee018c063804f00d2497406280b900ea09240a640c596d609240044069835e01d402984e50a121d0c3a082b3205e271403480090fba2d72034c0530b0e2d6c03a81f50dc5013e033807700c6031c03a8021010e13940a08069018a15dc02740c580ee021c22680c50b621fda034c02100961f84004406780c6031c93180cb00d2019a065c075013a3a74272834701930b7c1b89091102a088c10c40659596019456940c781023a4c676857719f5031603188a30041007e00f90a2818705b42c684b0818306bc04340698aee01a205fc03119ed02f68588d36817315dc5b240a9837a3302038c0a90661005686d8014806300c44b34013802601be231805c80130024038406d801201ba035c00900d900c6004806a801b)) (q (ReplayFast.packedGroup 4 0x19545e0400980ee001c000800301e2021c04080850af6425c0d786f700e615dc8178ac100c6003415c809514a1001e03b8001000603c40514001803602040058013061a018c09680010006041400a80b10012006400780171f56046c57980070571003e186812d1f5a04c4787400b80c601dc00980030102041400c800b1172003c0299270801701dc186800901ce00640d7801d15e62b5400587ff0af2019200ec0530dde2ad200cc077010e01740109245025e355a009c6e3000a3d72001c0770006001403a86e3003200ec0098f3b22ea007454e8a9115263d1469d401d80ee01d400186e31dbe01d400280030026007485a871b0db61c9418d401d803200ec03a80031f7a1b8a00cc003003201d400dc0050025006600c80050059005e2d985b1002d00660018075008601dc082810b00f23dbc0d781a50105003603b808716b2014c63440038006003400280188007000c00f800d000a15ec2b78a2e8007000c432801d003637dc10e401b80c60c22001c06300360034001800516560e2c4d14003803a003400280031bee3b74598401f803a018c006800516d637dc59a401d80c6006c006800500ee2d745a985f700ee028c594826b0d9e40bc69d8b5a803701dc006801d0076006c0028b5f174201a45c2401d80ee003400e800516bd) (ReplayFast.packedGroup 2 0x3000209f2001cedd18a2000603a800500ee000c00080f105b601dc000800301e2021c003800916ba002c3ec806318d5002e03b8003000203c404380111ed6426421882df10b21b7435490b90dce1bec17c83930722067c0d68291049e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29986 : (runProg 6 (evenMask 217) (s29986,get4 s29986 0) p29986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h79 h84 h93 h99 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u108 (R u100 (R u99 Z1846 99) 100) 108)
  have u104 := (R u108 (R u100 (R u99 Z1849 99) 100) 108)
  have u116 := (R u108 (R u100 (R u99 Z1852 99) 100) 108)
  have u68 := (R u108 (R u100 (R u99 Z1853 99) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4279,(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5046 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u117 117),Z5608,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z6254 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R Z4683 u120 120),Z294,Z294⟩,⟨(R Z1125 u118 118),(R Z5308 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5776 u120 120),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3425,Z6452,Z3425,Z3425⟩⟩,⟨⟨Z484,(R (R Z4820 u76 76) u93 93),Z484,Z484⟩,⟨Z1322,Z5398,Z1322,Z1322⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5851 u120 120) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3620,(R (R Z6808 u28 28) u68 68),Z3620,Z3620⟩⟩,⟨⟨Z702,(R Z4933 u117 117),Z702,Z702⟩,⟨Z1584,(R Z5491 u120 120),Z1584,Z1584⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6062 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3881,Z7119,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4359 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R Z5205 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5632,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u126 Z3199 126),Z6308,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4736 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5327 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5798 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3456,Z6512,Z3456,Z3456⟩⟩,⟨⟨Z518,(R (R Z4856 u76 76) u120 120),Z518,Z518⟩,⟨Z1373,(R (R Z5416 u120 120) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R (R Z5869 u117 117) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z6892,Z3713,Z3713⟩⟩,⟨⟨Z768,Z4956,Z768,Z768⟩,⟨Z1639,(R (R Z5507 u120 120) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6114,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4016 u76 76),(R (R Z7249 u28 28) u98 98),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z4420 u93 93) u127 127),Z61,Z61⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5241,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z2044,(R (R Z5651 u120 120) u127 127),Z2044,Z2044⟩,⟨Z3318,Z6358,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R Z4774 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,(R Z5348 u117 117),Z1202,Z1202⟩,⟨Z2346,(R (R Z5815 u120 120) u127 127),Z2346,Z2346⟩,⟨Z3521,(R Z6568 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z602,(R Z4874 u76 76),Z602,Z602⟩,⟨(R u84 Z1425 84),Z5437,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2620,(R Z5978 u68 68),Z2620,Z2620⟩,⟨Z3758,Z6959,Z3758,Z3758⟩⟩,⟨⟨Z804,Z4982,Z804,Z804⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5548 u93 93) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2941 57),(R Z6162 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4089,Z7332,Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4595,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5288 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z5748 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z6408,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4796 u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5379 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2405,(R Z5833 u117 117),Z2405,Z2405⟩,⟨Z3577,(R (R Z6682 u104 104) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z654,(R Z4892 u76 76),Z654,Z654⟩,⟨(R u126 Z1542 126),Z5473,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z6022 u68 68) u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3830,Z7044,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z856 65),(R Z5026 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1808 99),(R (R Z5571 u93 93) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2963 121),(R Z6196 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4212,(R Z7568 u28 28),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4300 u117 117),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u1 Z10 1)⟩,⟨Z908,(R Z5050 u127 127),Z908,Z908⟩,⟨Z1924,(R Z5614 u120 120),Z1924,Z1924⟩,⟨(R u121 Z3060 121),Z6272,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z298,(R (R Z4709 u117 117) u120 120),Z298,Z298⟩,⟨Z1129,(R Z5312 u127 127),Z1129,Z1129⟩,⟨(R u99 Z2230 99),(R Z5780 u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3433,Z6472,Z3433,Z3433⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1339,Z5403,Z1339,Z1339⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5856 u127 127),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3661,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),Z4939,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5495 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2828,Z6080,Z2828,Z2828⟩,⟨Z3886,(R (R Z7135 u28 28) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4384 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z950 84),Z5214,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z5637 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),Z6316,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,(R Z4742 u76 76),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5332 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5802,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z6524,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4861 u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1379,(R Z5421 u93 93),Z1379,Z1379⟩,⟨(R Z2556 u117 117),(R Z5954 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,Z6898,Z3719,Z3719⟩⟩,⟨⟨Z773,(R Z4963 u120 120),Z773,Z773⟩,⟨Z1646,(R Z5515 u93 93),Z1646,Z1646⟩,⟨(R (R Z2877 u117 117) u127 127),Z6124,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7256 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4459 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,Z5262,Z1027,Z1027⟩,⟨(R Z2056 u36 36),Z5712,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3322,Z6366,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4780 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,Z5363,Z1206,Z1206⟩,⟨(R u126 Z2382 126),(R Z5820 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,Z6592,Z3548,Z3548⟩⟩,⟨⟨Z620,(R Z4878 u76 76),Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z5442 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u99 Z2651 99),(R Z5988 u68 68),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3763,Z6976,Z3763,Z3763⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4989,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5553 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2950 121),Z6172,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4107 u117 117),(R (R Z7360 u28 28) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4616,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5755,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3372,Z6416,Z3372,Z3372⟩⟩,⟨⟨Z443,(R Z4800 u76 76),Z443,Z443⟩,⟨(R u57 Z1254 57),Z5383,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2411,(R Z5837 u127 127),Z2411,Z2411⟩,⟨Z3593,(R Z6702 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4896 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5477 u117 117),Z1553,Z1553⟩,⟨(R u54 Z2729 54),Z6030,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3841,(R Z7058 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z884,(R Z5032 u117 117),Z884,Z884⟩,⟨Z1876,(R Z5575 u93 93),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6214 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4221,(R Z7591 u28 28),Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4311 u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z917,(R Z5054 u120 120),Z917,Z917⟩,⟨Z1931,(R Z5621 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6288 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4716 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5317,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2271 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3441,(R Z6486 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z492 u76 76),(R Z4832 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1358,(R Z5407 u127 127),Z1358,Z1358⟩,⟨(R u108 Z2493 108),(R Z5860 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3689,Z6884,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),Z4945,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5499 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2839,(R Z6094 u116 116),Z2839,Z2839⟩,⟨(R Z3988 u76 76),(R Z7192 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4400 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z5219 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z5641,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z6330 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4747 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5337 u93 93) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2323,(R Z5806 u127 127),Z2323,Z2323⟩,⟨Z3498,Z6532,Z3498,Z3498⟩⟩,⟨⟨Z548,(R (R Z4865 u76 76) u120 120),Z548,Z548⟩,⟨Z1388,(R Z5425 u93 93),Z1388,Z1388⟩,⟨(R u54 Z2572 54),(R Z5962 u68 68),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3737,Z6905,Z3737,Z3737⟩⟩,⟨⟨Z778,(R Z4969 u93 93),Z778,Z778⟩,⟨Z1653,(R Z5519 u93 93),Z1653,Z1653⟩,⟨Z2884,(R Z6132 u28 28),Z2884,Z2884⟩,⟨Z4056,Z7293,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4555,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1038,Z5268,Z1038,Z1038⟩,⟨(R u57 Z2091 57),(R Z5728 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3331,(R Z6384 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4785 u76 76) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),Z5371,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2390 126),(R Z5824 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z6600,Z3564,Z3564⟩⟩,⟨⟨Z632,(R Z4883 u76 76),Z632,Z632⟩,⟨Z1461,(R Z5463 u127 127),Z1461,Z1461⟩,⟨(R u99 Z2659 99),(R Z5996 u68 68),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3799,(R (R Z6993 u28 28) u98 98),Z3799,Z3799⟩⟩,⟨⟨(R u1 Z821 1),Z5015,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1735 u36 36),(R Z5560 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4116,(R Z7444 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z269,(R Z4637 u120 120),Z269,Z269⟩,⟨Z1088,(R Z5299 u117 117),Z1088,Z1088⟩,⟨(R u108 Z2166 108),(R Z5765 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3382,(R Z6432 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z456,(R (R Z4809 u76 76) u117 117),Z456,Z456⟩,⟨(R u121 Z1276 121),Z5388,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z5841,Z2423,Z2423⟩,⟨Z3609,(R Z6713 u68 68),Z3609,Z3609⟩⟩,⟨⟨Z679,(R (R (R Z4900 u76 76) u117 117) u127 127),Z679,Z679⟩,⟨Z1560,Z5481,Z1560,Z1560⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6040,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3860,Z7083,Z3860,Z3860⟩⟩,⟨⟨(R u84 Z892 84),(R Z5038 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1893,Z1893⟩,⟨(R u57 Z3021 57),(R Z6228 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4248,(R Z7596 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R (R Z7768 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5199,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1959,(R Z5628 u117 117),Z1959,Z1959⟩,⟨(R Z3119 u116 116),Z6300,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4727 u120 120) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5321,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5790,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3449,(R Z6496 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z500,(R Z4836 u76 76),Z500,Z500⟩,⟨(R Z1364 u28 28),(R Z5411 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z6888,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R Z4949 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R (R Z5503 u117 117) u120 120),Z1634,Z1634⟩,⟨Z2848,Z6104,Z2848,Z2848⟩,⟨(R Z3999 u76 76),Z7227,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4409 u93 93) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5231 u93 93) u117 117),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5647 u117 117) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3302 126),(R Z6344 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4768 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5343,Z1191,Z1191⟩,⟨Z2336,(R Z5810 u127 127),Z2336,Z2336⟩,⟨Z3505,(R (R Z6552 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4869 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1392,(R (R Z5430 u93 93) u127 127),Z1392,Z1392⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5970 u68 68),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3752,Z6921,Z3752,Z3752⟩⟩,⟨⟨Z783,(R Z4973 u93 93),Z783,Z783⟩,⟨Z1657,(R (R Z5539 u93 93) u120 120),Z1657,Z1657⟩,⟨(R u54 Z2891 54),(R Z6150 u104 104),(R u54 Z2891 54),(R u54 Z2891 54)⟩,⟨(R Z4068 u93 93),Z7308,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R Z4577 u120 120),Z194,Z194⟩,⟨Z1049,Z5277,Z1049,Z1049⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z6398,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4792 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5375,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,(R Z5828 u117 117),Z2401,Z2401⟩,⟨Z3570,(R Z6666 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4888 u76 76) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5467,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2671,(R (R Z6010 u68 68) u104 104),Z2671,Z2671⟩,⟨Z3821,Z7037,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 (R u99 Z1796 99) 100),(R (R Z5565 u93 93) u127 127),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4196,(R (R Z7451 u28 28) u116 116),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z288,(R Z4659 u117 117),Z288,Z288⟩,⟨Z1105,(R Z5303 u117 117),Z1105,Z1105⟩,⟨Z2202,(R Z5771 u120 120),Z2202,Z2202⟩,⟨Z3388,(R Z6444 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z472,(R (R Z4815 u76 76) u93 93),Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5392,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u79 79),(R Z5846 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3615,(R (R Z6754 u28 28) u68 68),Z3615,Z3615⟩⟩,⟨⟨Z695,Z4924,Z695,Z695⟩,⟨Z1565,(R Z5487 u127 127),Z1565,Z1565⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6052,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z3866,Z7107,Z3866,Z3866⟩⟩,⟨⟨Z899,Z5042,Z899,Z899⟩,⟨Z1898,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1898,Z1898⟩,⟨(R u57 Z3031 57),Z6244,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4260 u93 93),(R (R Z7650 u28 28) u116 116),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4283,(R (R Z7742 u28 28) u98 98),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5047 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u117 117),Z5609,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3047 121),(R Z6256 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R Z4684 u120 120),Z295,Z295⟩,⟨(R Z1126 u118 118),(R (R Z5309 u117 117) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2222 108),Z5777,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3427,(R Z6456 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z485,(R (R (R Z4822 u76 76) u93 93) u117 117),Z485,Z485⟩,⟨Z1328,(R Z5400 u120 120),Z1328,Z1328⟩,⟨Z2454,(R Z5852 u127 127),Z2454,Z2454⟩,⟨Z3633,(R Z6818 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z703,(R Z4934 u120 120),Z703,Z703⟩,⟨(R (R Z1600 u79 79) u93 93),Z5492,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2825,(R Z6064 u28 28),Z2825,Z2825⟩,⟨Z3882,(R Z7128 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5207 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5634 u117 117),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u126 Z3200 126),(R Z6310 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4737 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5329 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,(R Z5799 u120 120),Z2295,Z2295⟩,⟨Z3458,(R Z6514 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z519,(R Z4857 u76 76),Z519,Z519⟩,⟨Z1374,(R Z5417 u127 127),Z1374,Z1374⟩,⟨(R u121 Z2542 121),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z6893 u98 98),Z3715,Z3715⟩⟩,⟨⟨Z770,Z4957,Z770,Z770⟩,⟨Z1640,(R Z5508 u127 127),Z1640,Z1640⟩,⟨(R (R Z2874 u117 117) u120 120),Z6118,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4019 u76 76),(R (R Z7252 u28 28) u104 104),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5243 u117 117),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z2052 u36 36),(R Z5652 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3319,Z6360,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z368 71),(R Z4775 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5349 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2347,(R Z5816 u127 127),Z2347,Z2347⟩,⟨Z3545,Z6580,Z3545,Z3545⟩⟩,⟨⟨Z606,(R (R Z4875 u76 76) u127 127),Z606,Z606⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨Z2626,(R Z5980 u68 68),Z2626,Z2626⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4985,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5549 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2947 57),(R Z6164 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4091,Z7334,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4607 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5289 u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R Z5750 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z6410 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R Z4797 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2406,(R (R Z5834 u117 117) u127 127),Z2406,Z2406⟩,⟨Z3579,(R (R Z6684 u104 104) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z657,(R (R Z4893 u76 76) u127 127),Z657,Z657⟩,⟨(R u126 Z1544 126),Z5474,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2720 54),(R (R Z6024 u68 68) u116 116),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3833,Z7054,Z3833,Z3833⟩⟩,⟨⟨Z864,Z5027,Z864,Z864⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5572 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2964 121),Z6200,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4215,(R Z7578 u28 28),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4301 u120 120),(R (R Z7754 u28 28) u104 104),(R u1 Z12 1)⟩,⟨Z909,(R (R Z5051 u117 117) u120 120),Z909,Z909⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨(R Z3069 u127 127),(R Z6276 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4711 u117 117) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5313 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2233 99),Z5781,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3434,(R Z6474 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z489 u76 76),(R Z4828 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1340,(R Z5404 u117 117),Z1340,Z1340⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5857 u117 117) u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3663,(R (R Z6845 u28 28) u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),Z4942,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5496 u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2829,(R Z6082 u104 104),Z2829,Z2829⟩,⟨(R Z3976 u76 76),(R Z7136 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4391 u93 93),Z35,Z35⟩,⟨(R u84 Z952 84),Z5216,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z5638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R Z6318 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4743 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5333 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5803 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,(R Z6526 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4862 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1384,(R Z5422 u93 93),Z1384,Z1384⟩,⟨Z2560,(R Z5956 u68 68),Z2560,Z2560⟩,⟨Z3722,(R Z6899 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z774,Z4964,Z774,Z774⟩,⟨Z1649,(R Z5516 u93 93),Z1649,Z1649⟩,⟨(R u54 Z2879 54),Z6126,(R u54 Z2879 54),(R u54 Z2879 54)⟩,⟨(R (R Z4039 u76 76) u120 120),(R Z7263 u116 116),(R (R Z4039 u76 76) u120 120),(R (R Z4039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,(R Z5264 u117 117),Z1028,Z1028⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨Z3324,Z6368,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4781 u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),Z5364,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2384 126),Z5821,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,(R Z6594 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z621,(R (R Z4879 u76 76) u117 117),Z621,Z621⟩,⟨(R u84 Z1438 84),Z5458,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u99 Z2655 99),(R (R Z5990 u28 28) u68 68),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3764,(R Z6980 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z811,(R Z4990 u127 127),Z811,Z811⟩,⟨Z1729,(R (R Z5556 u93 93) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2951 121),Z6174,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4108 u117 117),(R Z7401 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z4623,Z247,Z247⟩,⟨(R u54 Z1080 54),(R Z5294 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5758 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3373,(R Z6418 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z4803 u76 76),Z452,Z452⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2413,Z5838,Z2413,Z2413⟩,⟨Z3594,(R Z6704 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4897 u76 76) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z5478 u120 120),Z1554,Z1554⟩,⟨Z2735,Z6032,Z2735,Z2735⟩,⟨Z3854,Z7070,Z3854,Z3854⟩⟩,⟨⟨(R Z885 u20 20),(R Z5033 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R (R Z5576 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6216 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4227,(R (R Z7592 u28 28) u104 104),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4312 u127 127),(R (R Z7762 u28 28) u104 104),(R u1 Z17 1)⟩,⟨Z928,(R (R Z5055 u120 120) u127 127),Z928,Z928⟩,⟨Z1937,(R Z5622 u120 120),Z1937,Z1937⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6292,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4719 u117 117) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5786 u120 120),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3443,(R Z6488 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z493,(R Z4833 u76 76),Z493,Z493⟩,⟨Z1360,(R Z5408 u117 117),Z1360,Z1360⟩,⟨(R u108 Z2499 108),(R (R Z5861 u120 120) u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3690,Z6885,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),Z4946,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5500 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2840,(R Z6096 u116 116),Z2840,Z2840⟩,⟨(R Z3992 u76 76),Z7193,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4405 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z5221 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5642 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6332 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4748 u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R Z5338 u93 93),Z1177,Z1177⟩,⟨Z2330,(R Z5807 u117 117),Z2330,Z2330⟩,⟨Z3500,(R Z6536 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z551,(R Z4866 u76 76),Z551,Z551⟩,⟨Z1389,(R (R Z5427 u93 93) u117 117),Z1389,Z1389⟩,⟨(R u54 Z2573 54),(R Z5964 u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3738,Z6917,Z3738,Z3738⟩⟩,⟨⟨Z779,(R Z4970 u93 93),Z779,Z779⟩,⟨Z1654,(R (R Z5520 u93 93) u127 127),Z1654,Z1654⟩,⟨Z2885,Z6134,Z2885,Z2885⟩,⟨Z4059,Z7295,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4559,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R Z5729 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z6392,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R Z4786 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z5372 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2391 126),(R Z5825 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R Z6628 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4885 u76 76) u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5464,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R (R Z5998 u68 68) u98 98),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,(R Z6995 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u1 Z823 1),Z5016,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),(R (R Z5562 u93 93) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2955 121),Z6182,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4191,(R (R Z7445 u28 28) u98 98),Z4191,Z4191⟩⟩⟩,⟨⟨⟨Z270,Z4644,Z270,Z270⟩,⟨(R u54 Z1089 54),(R Z5300 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z2175 108),Z5766,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3384,Z6438,Z3384,Z3384⟩⟩,⟨⟨Z457,(R (R Z4810 u76 76) u120 120),Z457,Z457⟩,⟨(R u121 Z1277 121),(R Z5389 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2425,(R Z5842 u127 127),Z2425,Z2425⟩,⟨Z3610,(R Z6719 u68 68),Z3610,Z3610⟩⟩,⟨⟨Z680,(R (R Z4901 u76 76) u120 120),Z680,Z680⟩,⟨Z1562,Z5482,Z1562,Z1562⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6042,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3861,(R Z7085 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z894 84),(R Z5039 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R (R Z5582 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u57 Z3022 57),Z6232,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4249 u127 127),Z7634,(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4353 u117 117),(R Z7852 u116 116),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5200,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5629 u120 120),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6302,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4732 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5323 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2280 108),(R Z5793 u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3451,Z6498,Z3451,Z3451⟩⟩,⟨⟨Z503,(R (R Z4837 u76 76) u127 127),Z503,Z503⟩,⟨(R Z1365 u28 28),(R (R Z5412 u117 117) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z5866 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z6889,Z3707,Z3707⟩⟩,⟨⟨Z758,Z4950,Z758,Z758⟩,⟨Z1635,(R Z5504 u117 117),Z1635,Z1635⟩,⟨Z2849,Z6108,Z2849,Z2849⟩,⟨(R Z4008 u76 76),Z7232,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4411 u93 93) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5234 u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5648 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3303 126),Z6348,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4769 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,Z5344,Z1196,Z1196⟩,⟨Z2342,(R (R Z5811 u117 117) u120 120),Z2342,Z2342⟩,⟨Z3506,(R Z6560 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4870 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨(R (R Z2611 u98 98) u118 118),(R Z5972 u68 68),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,⟨Z3754,Z6926,Z3754,Z3754⟩⟩,⟨⟨Z798,(R (R Z4976 u93 93) u120 120),Z798,Z798⟩,⟨Z1658,(R Z5542 u93 93),Z1658,Z1658⟩,⟨(R u54 Z2894 54),(R Z6152 u104 104),(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨Z4079,Z7309,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4579 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,Z5279,Z1050,Z1050⟩,⟨(R u121 Z2117 121),(R Z5742 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z6400,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4793 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z5376,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,(R Z5829 u120 120),Z2402,Z2402⟩,⟨Z3572,(R Z6668 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4889 u76 76),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1473 u61 61),(R Z5469 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2677,(R (R Z6012 u68 68) u104 104),Z2677,Z2677⟩,⟨Z3823,Z7038,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z847 65),(R Z5020 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R (R Z5568 u93 93) u117 117),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u121 Z2960 121),Z6190,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4199 u93 93),(R Z7452 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨Z289,(R Z4663 u120 120),Z289,Z289⟩,⟨Z1108,(R Z5304 u120 120),Z1108,Z1108⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5773 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3390,Z6446,Z3390,Z3390⟩⟩,⟨⟨Z473,(R (R Z4816 u76 76) u93 93),Z473,Z473⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5394 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5847 u117 117) u120 120),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3616,(R (R Z6783 u28 28) u68 68),Z3616,Z3616⟩⟩,⟨⟨Z699,Z4927,Z699,Z699⟩,⟨Z1566,Z5488,Z1566,Z1566⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6056,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z3868,(R Z7108 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z901 84),(R Z5043 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R (R Z5586 u93 93) u127 127),Z1899,Z1899⟩,⟨(R u57 Z3032 57),Z6248,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4272,(R (R Z7695 u28 28) u116 116),Z4272,Z4272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,(R (R (R Z7743 u28 28) u98 98) u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5048 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u117 117),Z5611,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3048 121),Z6260,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z4695 u117 117),Z296,Z296⟩,⟨(R Z1127 u118 118),(R Z5310 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5778 u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3428,Z6460,Z3428,Z3428⟩⟩,⟨⟨Z486,(R (R (R Z4823 u76 76) u93 93) u120 120),Z486,Z486⟩,⟨Z1336,Z5401,Z1336,Z1336⟩,⟨Z2463,(R Z5853 u117 117),Z2463,Z2463⟩,⟨Z3635,(R (R Z6839 u28 28) u68 68),Z3635,Z3635⟩⟩,⟨⟨Z704,Z4937,Z704,Z704⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5493 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2826,Z6066,Z2826,Z2826⟩,⟨Z3883,(R (R Z7132 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4379 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z5208 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R Z5635 u120 120),Z1977,Z1977⟩,⟨(R u126 Z3202 126),(R Z6312 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4738 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5330 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2308,Z5800,Z2308,Z2308⟩,⟨Z3469,(R Z6516 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z535,(R Z4859 u76 76),Z535,Z535⟩,⟨Z1375,(R Z5418 u93 93),Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z6895,Z3716,Z3716⟩⟩,⟨⟨Z771,Z4959,Z771,Z771⟩,⟨Z1642,(R Z5511 u93 93),Z1642,Z1642⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6120,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4020 u76 76),(R Z7254 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4455 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5244 u120 120),Z1023,Z1023⟩,⟨(R Z2053 u36 36),Z5709,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3320,(R Z6362 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4777 u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1204 u20 20),Z5350,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u126 Z2377 126),Z5817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z6582 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z609,(R Z4876 u76 76),Z609,Z609⟩,⟨(R u84 Z1429 84),(R Z5440 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2631,(R Z5984 u68 68),Z2631,Z2631⟩,⟨Z3760,Z6971,Z3760,Z3760⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4987 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5550 u93 93) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4092,(R (R Z7357 u28 28) u104 104),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4608 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨Z2131,(R (R Z5751 u120 120) u127 127),Z2131,Z2131⟩,⟨Z3357,(R Z6412 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R Z4798 u76 76) u127 127),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5381 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,(R Z5835 u120 120),Z2407,Z2407⟩,⟨Z3589,(R Z6686 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R Z4894 u76 76) u117 117),Z663,Z663⟩,⟨(R u126 Z1545 126),Z5475,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2722 54),(R Z6026 u68 68),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3835,Z7056,Z3835,Z3835⟩⟩,⟨⟨Z873,Z5029,Z873,Z873⟩,⟨Z1871,(R (R Z5573 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6202 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4216,(R Z7588 u28 28),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4303 u120 120),(R Z7756 u28 28),(R u1 Z13 1)⟩,⟨Z910,(R Z5052 u117 117),Z910,Z910⟩,⟨(R u54 Z1927 54),(R Z5616 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4712 u117 117) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5314,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2269 108),(R Z5782 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3437,(R Z6476 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z490 u76 76),(R Z4829 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R Z5405 u120 120),Z1341,Z1341⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5858 u117 117),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3668,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z714 7),Z4943,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨Z2830,(R Z6084 u104 104),Z2830,Z2830⟩,⟨(R Z3983 u76 76),Z7176,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z5217,Z961,Z961⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z6326,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4745 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5334 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5804 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,(R Z6528 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4863 u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1385,(R Z5423 u93 93),Z1385,Z1385⟩,⟨(R u54 Z2561 54),(R Z5958 u68 68),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3733,Z6900,Z3733,Z3733⟩⟩,⟨⟨Z775,(R Z4965 u127 127),Z775,Z775⟩,⟨Z1651,(R (R Z5517 u93 93) u117 117),Z1651,Z1651⟩,⟨(R u54 Z2881 54),Z6128,(R u54 Z2881 54),(R u54 Z2881 54)⟩,⟨(R Z4044 u76 76),Z7264,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5265 u120 120),Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z5721 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z6380,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4783 u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),Z5368,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u126 Z2386 126),(R Z5822 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3551,(R Z6596 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z623,(R (R Z4880 u76 76) u120 120),Z623,Z623⟩,⟨(R Z1443 u76 76),Z5459,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u99 Z2656 99),(R (R Z5992 u28 28) u68 68),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3789,Z6981,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),Z5006,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1733 u36 36),(R Z5557 u93 93),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2952 121),Z6176,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4111 u120 120),(R Z7413 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨Z267,(R Z4633 u117 117),Z267,Z267⟩,⟨Z1082,(R Z5295 u120 120),Z1082,Z1082⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5760 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3375,Z6428,Z3375,Z3375⟩⟩,⟨⟨Z453,(R Z4806 u76 76),Z453,Z453⟩,⟨(R u121 Z1270 121),Z5385,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2415,(R Z5839 u117 117),Z2415,Z2415⟩,⟨Z3595,Z6708,Z3595,Z3595⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1556,Z5479,Z1556,Z1556⟩,⟨(R Z2745 u61 61),Z6034,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,(R Z7072 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z887 u20 20),(R Z5035 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5577 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u57 Z3019 57),Z6224,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4240 u117 117),(R Z7594 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u93 93),(R (R Z7766 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z932,Z5195,Z932,Z932⟩,⟨(R u54 Z1940 54),Z5625,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6294,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4720 u117 117) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2274 108),(R (R Z5787 u120 120) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3445,Z6492,Z3445,Z3445⟩⟩,⟨⟨Z497,(R (R Z4834 u76 76) u117 117),Z497,Z497⟩,⟨Z1361,(R Z5409 u120 120),Z1361,Z1361⟩,⟨(R Z2504 u104 104),(R (R Z5863 u117 117) u120 120),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3691,Z6886,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),Z4947,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5501,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2842,Z6100,Z2842,Z2842⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7205 u28 28),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4407 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z5222 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),(R Z5643 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6340,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4749 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5339 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2332,(R Z5808 u120 120),Z2332,Z2332⟩,⟨Z3501,(R Z6548 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z557,(R (R Z4867 u76 76) u127 127),Z557,Z557⟩,⟨Z1390,(R (R Z5428 u93 93) u120 120),Z1390,Z1390⟩,⟨Z2576,(R Z5966 u68 68),Z2576,Z2576⟩,⟨Z3741,Z6918,Z3741,Z3741⟩⟩,⟨⟨Z780,(R Z4971 u93 93),Z780,Z780⟩,⟨Z1655,(R Z5534 u93 93),Z1655,Z1655⟩,⟨Z2888,Z6136,Z2888,Z2888⟩,⟨Z4060,Z7296,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4575 u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,(R Z5273 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2097 57),(R Z5739 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3334,(R Z6394 u116 116),Z3334,Z3334⟩⟩,⟨⟨(R u65 Z418 65),(R Z4789 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),Z5373,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2393 126),Z5826,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,(R Z6656 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4886 u76 76) u120 120),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5465,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2667,(R Z6006 u68 68),Z2667,Z2667⟩,⟨Z3806,(R (R Z6996 u28 28) u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z840 65),(R Z5017 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u36 36),(R (R Z5563 u93 93) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2956 121),Z6184,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4192,(R (R Z7448 u28 28) u104 104),Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z286,(R Z4645 u127 127),Z286,Z286⟩,⟨(R u54 Z1092 54),Z5301,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2187 u98 98),(R Z5767 u127 127),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩,⟨⟨Z459,(R (R Z4812 u76 76) u127 127),Z459,Z459⟩,⟨(R Z1282 u93 93),Z5390,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2428,(R Z5843 u117 117),Z2428,Z2428⟩,⟨Z3613,(R (R Z6738 u28 28) u68 68),Z3613,Z3613⟩⟩,⟨⟨Z683,(R (R (R Z4902 u76 76) u120 120) u127 127),Z683,Z683⟩,⟨Z1563,(R Z5484 u117 117),Z1563,Z1563⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6048,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3863,Z7095,Z3863,Z3863⟩⟩,⟨⟨Z895,Z5040,Z895,Z895⟩,⟨Z1895,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1895,Z1895⟩,⟨(R u57 Z3029 57),Z6236,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4251 u127 127),Z7637,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4355 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5202,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5630,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u126 Z3195 126),Z6304,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4734 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5324 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5794,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3452,Z6500,Z3452,Z3452⟩⟩,⟨⟨Z514,(R Z4853 u76 76),Z514,Z514⟩,⟨Z1368,(R (R Z5414 u117 117) u127 127),Z1368,Z1368⟩,⟨(R u57 Z2524 57),(R (R Z5867 u120 120) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,Z6890,Z3708,Z3708⟩⟩,⟨⟨Z761,(R Z4951 u127 127),Z761,Z761⟩,⟨Z1637,(R (R Z5505 u117 117) u127 127),Z1637,Z1637⟩,⟨Z2850,Z6110,Z2850,Z2850⟩,⟨(R Z4011 u76 76),Z7235,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4412 u93 93) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5238,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u71 Z2023 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),Z6352,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4770 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5345,Z1197,Z1197⟩,⟨Z2344,(R (R Z5813 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3517,(R (R Z6562 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4871 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1421,Z5433,Z1421,Z1421⟩,⟨(R (R (R Z2612 u98 98) u116 116) u118 118),(R Z5974 u68 68),(R (R (R Z2612 u98 98) u116 116) u118 118),(R (R (R Z2612 u98 98) u116 116) u118 118)⟩,⟨Z3756,Z6934,Z3756,Z3756⟩⟩,⟨⟨Z799,(R (R Z4978 u93 93) u127 127),Z799,Z799⟩,⟨Z1659,(R Z5543 u93 93),Z1659,Z1659⟩,⟨Z2897,Z6158,Z2897,Z2897⟩,⟨Z4084,Z7320,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5282 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5743 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z6404,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4794 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5377,Z1235,Z1235⟩,⟨Z2403,(R Z5831 u127 127),Z2403,Z2403⟩,⟨Z3574,Z6672,Z3574,Z3574⟩⟩,⟨⟨Z652,(R (R Z4890 u76 76) u117 117),Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5470 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6018 u68 68),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3824,Z7041,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z849 65),Z5021,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R (R Z5569 u93 93) u120 120),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R u121 Z2961 121),Z6192,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4200 u93 93),(R Z7491 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z292,Z4667,Z292,Z292⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R Z2212 u44 44),Z5774,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3413,Z6448,Z3413,Z3413⟩⟩,⟨⟨Z476,(R (R Z4818 u76 76) u93 93),Z476,Z476⟩,⟨(R (R Z1312 u28 28) u58 58),Z5395,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5849 u117 117) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3618,(R Z6784 u68 68),Z3618,Z3618⟩⟩,⟨⟨Z700,Z4929,Z700,Z700⟩,⟨Z1569,Z5489,Z1569,Z1569⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6058,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3875,Z7109,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z902 84),(R Z5044 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,Z5602,Z1902,Z1902⟩,⟨(R u57 Z3033 57),Z6250,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4275,(R Z7696 u28 28),Z4275,Z4275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4291,(R (R Z7745 u28 28) u98 98),(R u1 Z7 1)⟩,⟨Z907,Z5049,Z907,Z907⟩,⟨(R Z1923 u117 117),(R Z5613 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3059 121),(R Z6264 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z297,(R Z4699 u120 120),Z297,Z297⟩,⟨(R Z1128 u118 118),(R (R Z5311 u120 120) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 Z2226 99),(R Z5779 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3430,(R Z6464 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4824 u76 76) u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1337,(R Z5402 u127 127),Z1337,Z1337⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5854 u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3641,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z707 7),(R Z4938 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5494,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2827,Z6068,Z2827,Z2827⟩,⟨Z3885,(R Z7134 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4383 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),Z5209,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),Z5636,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3203 126),Z6314,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4741 u76 76),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1167 71),(R Z5331 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z5801 u127 127),Z2310,Z2310⟩,⟨Z3471,Z6522,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4860 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1378,(R Z5420 u93 93),Z1378,Z1378⟩,⟨(R u121 Z2548 121),(R (R Z5872 u120 120) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R Z6896 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z772,(R Z4962 u117 117),Z772,Z772⟩,⟨Z1644,(R Z5513 u93 93),Z1644,Z1644⟩,⟨(R (R Z2876 u120 120) u127 127),Z6122,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4024 u76 76),(R (R Z7255 u28 28) u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4456 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5246 u127 127),Z1025,Z1025⟩,⟨(R Z2055 u36 36),Z5711,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3321,(R Z6364 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z387,(R Z4778 u76 76),Z387,Z387⟩,⟨(R Z1205 u20 20),(R Z5351 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2380 126),(R Z5819 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z6584 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z615,(R Z4877 u76 76),Z615,Z615⟩,⟨(R u84 Z1431 84),Z5441,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2637 u35 35),(R Z5986 u68 68),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3762,Z6973,Z3762,Z3762⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4988 u120 120),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5551 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2949 121),Z6170,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4093,(R Z7359 u28 28),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4611 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5291 u127 127),Z1077,Z1077⟩,⟨Z2136,Z5753,Z2136,Z2136⟩,⟨Z3359,Z6414,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R Z4799 u76 76) u93 93),Z440,Z440⟩,⟨(R u57 Z1253 57),Z5382,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2409,(R (R Z5836 u120 120) u127 127),Z2409,Z2409⟩,⟨Z3591,(R Z6688 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4895 u76 76) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),Z5476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u54 Z2723 54),(R Z6028 u68 68),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3840,Z7057,Z3840,Z3840⟩⟩,⟨⟨Z882,Z5030,Z882,Z882⟩,⟨Z1873,(R (R Z5574 u93 93) u120 120),Z1873,Z1873⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6212,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4219,(R (R Z7589 u28 28) u98 98),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4308,(R (R Z7760 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5053 u117 117) u127 127),Z915,Z915⟩,⟨Z1928,Z5619,Z1928,Z1928⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6286 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4715 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5316,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5783 u117 117) u120 120),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3439,Z6484,Z3439,Z3439⟩⟩,⟨⟨Z491,(R Z4831 u76 76),Z491,Z491⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨(R u108 Z2487 108),(R (R Z5859 u117 117) u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3670,(R Z6855 u68 68),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z716 7),Z4944,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5498 u127 127),Z1614,Z1614⟩,⟨Z2836,Z6092,Z2836,Z2836⟩,⟨(R Z3984 u76 76),Z7190,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4399 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u67 67),(R Z5218 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),(R Z5640 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6328,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4746 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5805,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z6530,Z3491,Z3491⟩⟩,⟨⟨Z547,(R (R Z4864 u76 76) u117 117),Z547,Z547⟩,⟨Z1386,(R Z5424 u93 93),Z1386,Z1386⟩,⟨Z2564,(R Z5960 u68 68),Z2564,Z2564⟩,⟨Z3735,Z6901,Z3735,Z3735⟩⟩,⟨⟨Z777,(R Z4966 u93 93),Z777,Z777⟩,⟨Z1652,(R (R Z5518 u93 93) u120 120),Z1652,Z1652⟩,⟨(R u54 Z2882 54),(R Z6130 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨Z4055,(R Z7269 u98 98),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4543 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1034,Z5266,Z1034,Z1034⟩,⟨(R u57 Z2089 57),(R Z5722 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z6382 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z401 1),(R Z4784 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R Z5370 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2388 126),Z5823,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,Z6598,Z3563,Z3563⟩⟩,⟨⟨Z625,(R (R Z4882 u76 76) u127 127),Z625,Z625⟩,⟨Z1458,(R Z5461 u120 120),Z1458,Z1458⟩,⟨(R u99 Z2658 99),(R Z5994 u68 68),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3795,Z6983,Z3795,Z3795⟩⟩,⟨⟨(R u1 Z817 1),Z5013,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u36 36),(R Z5559 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2953 121),Z6178,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4112 u120 120),(R Z7418 u104 104),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨Z268,(R Z4636 u117 117),Z268,Z268⟩,⟨(R u54 Z1083 54),Z5298,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5764 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3380,(R Z6430 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z454,(R Z4807 u76 76),Z454,Z454⟩,⟨(R u121 Z1271 121),(R Z5387 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2418,(R Z5840 u120 120),Z2418,Z2418⟩,⟨Z3596,(R Z6710 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4899 u76 76) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1557,(R Z5480 u127 127),Z1557,Z1557⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6036,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z3859,Z7073,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z891 84),Z5036,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R (R Z5578 u93 93) u120 120),Z1888,Z1888⟩,⟨(R u57 Z3020 57),(R Z6226 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4244 u120 120),(R (R Z7595 u28 28) u116 116),(R Z4244 u120 120),(R Z4244 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4331,(R Z7767 u28 28),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z5198,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1943 54),Z5626,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u108 Z3116 108),Z6298,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4723 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5320,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5789,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3446,(R Z6494 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z499,(R (R Z4835 u76 76) u120 120),Z499,Z499⟩,⟨(R Z1363 u28 28),Z5410,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z5864 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,Z6887,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z723 7),(R Z4948 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2843,Z6102,Z2843,Z2843⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7217 u28 28),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4408 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z5227 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),(R Z5644 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6342 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4750 u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,Z5342,Z1184,Z1184⟩,⟨Z2334,Z5809,Z2334,Z2334⟩,⟨Z3503,(R (R Z6550 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4868 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R (R (R Z2607 u98 98) u116 116) u118 118),(R Z5968 u68 68),(R (R (R Z2607 u98 98) u116 116) u118 118),(R (R (R Z2607 u98 98) u116 116) u118 118)⟩,⟨Z3750,Z6920,Z3750,Z3750⟩⟩,⟨⟨Z782,(R Z4972 u93 93),Z782,Z782⟩,⟨Z1656,(R (R Z5538 u93 93) u117 117),Z1656,Z1656⟩,⟨(R u54 Z2890 54),Z6148,(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨Z4064,(R Z7297 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4576 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1047,(R Z5274 u120 120),Z1047,Z1047⟩,⟨(R u57 Z2100 57),(R Z5740 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,(R Z6396 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4791 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5374,Z1222,Z1222⟩,⟨(R u126 Z2394 126),(R Z5827 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z6664,Z3569,Z3569⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4887 u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5466,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2668,(R Z6008 u68 68),Z2668,Z2668⟩,⟨Z3818,(R (R Z6999 u28 28) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z843 65),(R Z5018 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u99 Z1794 99) 100),(R Z5564 u93 93),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R u121 Z2957 121),Z6186,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4195,(R Z7450 u28 28),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z287,(R Z4648 u127 127),Z287,Z287⟩,⟨Z1103,(R Z5302 u127 127),Z1103,Z1103⟩,⟨Z2189,(R Z5770 u117 117),Z2189,Z2189⟩,⟨Z3386,(R Z6442 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z461,(R (R Z4813 u76 76) u93 93),Z461,Z461⟩,⟨Z1288,Z5391,Z1288,Z1288⟩,⟨Z2429,(R Z5844 u120 120),Z2429,Z2429⟩,⟨Z3614,(R Z6749 u68 68),Z3614,Z3614⟩⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨Z1564,(R Z5485 u120 120),Z1564,Z1564⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6050,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z3864,(R Z7097 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z897,(R Z5041 u127 127),Z897,Z897⟩,⟨Z1897,(R (R Z5584 u93 93) u120 120),Z1897,Z1897⟩,⟨(R u57 Z3030 57),Z6240,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4256,Z7642,Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4356 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5204 u117 117),Z943,Z943⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5631 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 Z3198 126),Z6306,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4735 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5326 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5796,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3454,(R Z6502 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z515,(R Z4854 u76 76),Z515,Z515⟩,⟨Z1372,(R Z5415 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z5868 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,(R Z6891 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z764,Z4953,Z764,Z764⟩,⟨Z1638,(R Z5506 u120 120),Z1638,Z1638⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6112,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4012 u76 76),(R Z7248 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4416 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5240,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2038,(R Z5650 u120 120),Z2038,Z2038⟩,⟨(R (R Z3315 u120 120) u127 127),Z6356,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4771 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,Z5346,Z1198,Z1198⟩,⟨Z2345,(R Z5814 u120 120),Z2345,Z2345⟩,⟨Z3519,(R Z6566 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z599,(R (R Z4873 u76 76) u120 120),Z599,Z599⟩,⟨(R u84 Z1422 84),Z5435,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2613,(R Z5976 u68 68),Z2613,Z2613⟩,⟨Z3757,(R Z6936 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z800,Z4981,Z800,Z800⟩,⟨(R u1 Z1666 1),(R Z5545 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2940 57),Z6160,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4088,(R Z7322 u28 28),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4591,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5285,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R (R Z5747 u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z6406,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4795 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5378 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,(R (R Z5832 u117 117) u120 120),Z2404,Z2404⟩,⟨Z3575,(R Z6680 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z653,(R (R Z4891 u76 76) u120 120),Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z5472 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6020 u68 68),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3825,(R Z7043 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z854 65),Z5023,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1805 99),(R Z5570 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2962 121),(R Z6194 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4203,Z7567,Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z293,(R Z4680 u117 117),Z293,Z293⟩,⟨(R Z1124 u118 118),(R (R Z5307 u117 117) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5775 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3422,Z6450,Z3422,Z3422⟩⟩,⟨⟨Z483,(R (R Z4819 u76 76) u93 93),Z483,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5396 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5850 u120 120),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3619,(R (R Z6796 u28 28) u68 68),Z3619,Z3619⟩⟩,⟨⟨Z701,Z4931,Z701,Z701⟩,⟨Z1574,(R Z5490 u117 117),Z1574,Z1574⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6060,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3880,(R Z7118 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z903 84),Z5045,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,Z5603,Z1919,Z1919⟩,⟨(R u57 Z3034 57),Z6252,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4276,(R Z7738 u28 28),Z4276,Z4276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29986 ok29986)
