import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s32228 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868290979348504) (lf 90117) (lf 90117)) (node (lf 855771900802187414) (lf 819754091852234780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691389105) (lf 8043735284817523802176) (lf 106115691389105) (lf 106115691389105)) (node (lf 15973761226) (lf 828750301761896460) (lf 15973761226) (lf 15973761226))) (node (node (lf 10268778629) (lf 98962757812235) (lf 10268778629) (lf 10268778629)) (node (lf 819750800901554310) (lf 8053899292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 963882478497087564) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007229) (lf 828753600967917590) (lf 2007229) (lf 2007229))) (node (node (lf 11879456905) (lf 116556286296075) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 94566053888044) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 139646433280100) (lf 14027448525) (lf 14027448525)) (node (lf 3440925) (lf 7305703377987562766374) (lf 3440925) (lf 3440925))) (node (node (lf 7896026205551489900678) (lf 7896017195049270280216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967193) (lf 7453160220494521352200) (lf 8120967193) (lf 8120967193)) (lf 3260753))) (node (node (node (lf 1597573) (lf 116557561364508) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 981884780365135900) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 1008911876493148224) (lf 1597507) (lf 1597507)) (node (lf 17114718415) (lf 101164465766412) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 100063611633675) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 7822239236948668891180) (lf 1450121) (lf 1450121)) (node (lf 14698504387) (lf 963886875201421396) (lf 14698504387) (lf 14698504387)) (node (lf 17249067233) (lf 6272631660065350516762) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013723795) (lf 119854821228555) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 7896071253637961613364) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 7305793455477668479024) (lf 3244331) (lf 3244331))) (node (node (lf 88520954929289) (lf 7822284261949826400280) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719513) (lf 7822338321638029361206) (lf 106115288719513) (lf 106115288719513)) (node (lf 990912328639266970) (lf 828753600028393480) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 119852807815196) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 981901273039798344) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 1144019867797536832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 981879282807144492) (lf 3020251173) (lf 3020251173)) (node (lf 121510062301381) (lf 1144030862041202772) (lf 121510062301381) (lf 121510062301381)) (node (lf 3227913) (lf 855768597904474138) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190675) (lf 139647305891940) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 134702926594110) (lf 1761367) (lf 1761367)) (node (lf 3424567) (lf 7305793463174249873470) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 9371864807339775852568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9371909859828724056118) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 891787499318853640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391859))) (node (node (node (lf 73735) (lf 864790093830291508) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 1008923970718318620) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 123152013983816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 9060679752) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 8043744281021662281772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 1008926170010091610) (lf 7449731147) (lf 7449731147)) (node (lf 3178773) (lf 7674701306558673305632) (lf 3178773) (lf 3178773))) (node (node (lf 47832447049751) (lf 6641602569237720039448) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 9371909858729212428340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885333) (lf 7305541231908302716936) (lf 8120885333) (lf 8120885333)) (lf 3227973)) (node (node (lf 2214846491) (lf 1008889886126374936) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 963875879145504832) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 83570936971275) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 954862082686615580) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 954868682172563520) (lf 141300197744801) (lf 141300197744801)) (node (lf 827469) (lf 7010501415318493364236) (lf 827469) (lf 827469))) (node (node (lf 106507) (lf 1144013269854748683) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 810742495758942252) (lf 12416589991) (lf 12416589991)) (node (lf 50033081294923) (lf 9371927886321861476428) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826975227999) (lf 936849887629803542) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 819754093060210740) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 1103463281693196296) (lf 14027432081) (lf 14027432081)) (node (lf 3211553) (lf 909828290939273254) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 810731503863889944) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 8265006136212335362102) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449786056728) (lf 828747002958528520) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3178841))) (node (node (node (lf 1204363) (lf 119852807454727) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 1144014369366392860) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13356277955) (lf 1144019866924908608) (lf 13356277955) (lf 13356277955)) (node (lf 1958097) (lf 7674737324360576057356) (lf 1958097) (lf 1958097))) (node (node (lf 918813498284261508) (lf 105562444988480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154485291) (lf 864785691287486508) (lf 3154485291) (lf 3154485291)) (node (lf 5436448843) (lf 8265123246295321624660) (lf 5436448843) (lf 5436448843)) (node (lf 17248821441) (lf 6494019610548032061466) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 123154631262304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 864790092555223092) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1103490770423824406) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 909831590682116158) (lf 3211569) (lf 3211569))) (node (node (lf 101715631349909) (lf 918817891968155672) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 918834387595395126) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 882806691161735176) (lf 14832853197) (lf 14832853197)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 954857688331354156) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 139646433034268) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943859833552900) (lf 1144030862041055304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 116557292929096) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 1144008871808401452) (lf 3288702989) (lf 3288702989)) (node (lf 990906280989769924) (lf 981902374564741206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3178765) (lf 828753601639006240) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 774702701744455704) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 9371864822732938641460) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 134704134553680) (lf 5839052823) (lf 5839052823)) (node (lf 3440955) (lf 936853182406590526) (lf 3440955) (lf 3440955))) (node (node (lf 119857170497674) (lf 954846690597830680) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523358271) (lf 9371927874227233570870) (lf 8523358271) (lf 8523358271)) (node (lf 6510338081) (lf 8781587002582412951560) (lf 6510338081) (lf 6510338081)) (lf 3539315))) (node (node (node (lf 1122439) (lf 918833285130780683) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 1144031961552699420) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 8053882952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798679) (lf 7010555462912068419604) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 112158239719435) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 963864886311043116) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 119854821310554) (lf 14027448523) (lf 14027448523)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 7527046284777389129752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 9371927873127721943092) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 5682263782215928414216) (lf 6510272537) (lf 6510272537)) (lf 3211591)) (node (node (lf 2080595991) (lf 1143997876692353048) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287656606) (lf 105559961960512) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859747) (lf 5682272791614206427148) (lf 1859747) (lf 1859747)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 98959536390155) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 98962757812252) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 963875880085143616) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438291535) (lf 6494019602851450667020) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155211) (lf 100064886849590) (lf 1155211) (lf 1155211)) (node (lf 1368201) (lf 8043591158634331406380) (lf 1368201) (lf 1368201)) (node (lf 12175256455500821782538) (lf 9371954907919625748556) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1720444884563509310) (lf 7674737329858134196246) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812111379) (lf 117657073139798) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 8043600170231632674868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 1103478674856214536) (lf 5839167571) (lf 5839167571)) (node (lf 3309861) (lf 7231979452087373643814) (lf 3309861) (lf 3309861))) (node (node (lf 1677910025) (lf 7527091320773662916632) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 918834384642572342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 6051252706886319079432) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342681))) (node (node (node (lf 1597587) (lf 6711115787) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 981890277923356700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 963882476215304264) (lf 13624729795) (lf 13624729795)) (node (lf 1712305) (lf 6272568606372032331796) (lf 1712305) (lf 1712305))) (node (node (lf 139275) (lf 963875882702389312) (lf 139275) (lf 139275)) (node (lf 11611234467) (lf 8043645201829859950636) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 9371927890719907987540) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293443) (lf 7305703371390492999706) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 123153356161035) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 963869282075738164) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375413) (lf 909834889216999492) (lf 3375413) (lf 3375413))) (node (node (lf 828750302635278484) (lf 1008889885857742872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 172627486720042) (lf 8265096208204882935862) (lf 172627486720042) (lf 172627486720042)) (node (lf 1008927827197329612) (lf 7231979435594699227144) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 94567328940076) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1144026463994478620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 117654589980744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 117653516124171) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 918828890037256236) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989720716) (lf 1008923972329013334) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293453) (lf 882806692772347936) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 918817891967795224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347742228) (lf 954862083760619572) (lf 169328347742228) (lf 169328347742228)) (node (lf 135254360342726) (lf 1103490773510832196) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375425) (lf 8781587036667273412678) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 8265105198911463276568) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 9371954895824997842998) (lf 4228309023) (lf 4228309023)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (lf 3424633))) (node (node (node (lf 1122313) (lf 963869282075574283) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 1144034160575987740) (lf 56628540137507) (lf 56628540137507)) (node (lf 963883583311200390) (lf 139646433427528) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17114783927) (lf 7453340371076686266388) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 1008922871206674439) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 981879284820557868) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1144034160576233562) (lf 16040714443) (lf 16040714443)) (node (lf 3293463) (lf 7305703376888051138596) (lf 3293463) (lf 3293463))) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578662) (lf 9371954894725486215220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256201) (lf 7305577260705321746440) (lf 6510256201) (lf 6510256201)) (lf 3342663)) (node (node (lf 6375596055) (lf 94562832187420) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 6272586616372495335436) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 774702708119928856)))) (node (node (node (node (lf 1106053) (lf 4832067591) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 864791188308672540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545760) (lf 981890278594658368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13503584176538181550126) (lf 882806691430170636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 9371756731943835041836) (lf 1515685) (lf 1515685)) (node (lf 13758980291) (lf 1144026463994691660) (lf 13758980291) (lf 13758980291)) (node (lf 1153061708850118846) (lf 828750302701420570) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10403094675) (lf 1144031962157006934) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 3260711) (lf 891813893100847152) (lf 3260711) (lf 3260711))) (node (node (lf 2214797321) (lf 819738703118647320) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719541) (lf 1008906378532159542) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733373595) (lf 7305631303900850290696) (lf 121510733373595) (lf 121510733373595)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 9329115164) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 1144019866924613660) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 112157031759944) (lf 15235375299) (lf 15235375299)) (node (lf 974899) (lf 7305586274501646270484) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 105561169854471) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 9371810775139363586092) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 9371954912317672259668) (lf 121510062301387) (lf 121510062301387)) (node (lf 3547567) (lf 101165405290522) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 8053882887) (lf 46732801187861) (lf 46732801187861)) (node (lf 450611) (lf 1144013269854912564) (lf 450611) (lf 450611)) (node (lf 1098999269653364884) (lf 134702523875376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3506485) (lf 936857586492899398) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 7822338305145354944536) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 8265105215404137693238) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 7453367386077380771848) (lf 69825364451415) (lf 69825364451415)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 819754091852234763) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 116554944118812) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 119853479051336) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 123151745351691) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 8265096202707324796972) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1144031961552814166) (lf 6376005711) (lf 6376005711)) (node (lf 3244303) (lf 101165807943712) (lf 3244303) (lf 3244303))) (node (node (lf 954862087250813060) (lf 1008889885857382424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 8265105214304626065460) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254360244374) (lf 5682227753418909384712) (lf 135254360244374) (lf 135254360244374)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 8265123213309972791320) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372703) (lf 1144014369366786102) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589652128) (lf 828743704692031500) (lf 140752589652128) (lf 140752589652128)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 1008905281637974068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 1144037459110920220) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416071) (lf 9371900864724097204300) (lf 5436416071) (lf 5436416071)) (node (lf 2105589) (lf 6272586621870053474326) (lf 2105589) (lf 2105589))) (node (node (lf 10805715085) (lf 116554944118795) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1008900882584829996) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 123153356210272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277083) (lf 7231979450987862016036) (lf 3277083) (lf 3277083))) (node (node (lf 118209782210711) (lf 7084360455804573614104) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 98964100399156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704851481) (lf 5903633718300100444168) (lf 5704851481) (lf 5704851481)) (lf 3342667)) (node (node (lf 12819112095) (lf 1008900880973791260) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 918839883945574464) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400238163494748198) (lf 7453178237092054122508) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 918817896196046872))))) (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 864790088797028380) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8265096213702441074752) (lf 106115691389089) (lf 106115691389089)) (node (lf 15973761194) (lf 7010483400919983849484) (lf 15973761194) (lf 15973761194))) (node (node (lf 10268844169) (lf 98964099989511) (lf 10268844169) (lf 10268844169)) (node (lf 11879637157) (lf 139646433427484) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 9371909871923351961676) (lf 4899512329) (lf 4899512329)) (node (lf 1810621) (lf 7305703369191469744150) (lf 1810621) (lf 1810621))) (node (node (lf 14026940553) (lf 116557561659476) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1144008871808647212) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 139646433427556) (lf 15101206735) (lf 15101206735)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077))) (node (node (lf 7896026205551422750854) (lf 8043591147639215128600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120770585) (lf 7674521149379438624776) (lf 8120770585) (lf 8120770585)) (lf 3342673))) (node (node (node (lf 1204359) (lf 117656804573212) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 100062269456412) (lf 123705863905425) (lf 123705863905425)) (node (lf 4765294659) (lf 1008911877701107776) (lf 4765294659) (lf 4765294659)) (node (lf 17114718383) (lf 7231979437793722482700) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552868493) (lf 100064887242806) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 8264961094718503436332) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 963886875335639124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249067201) (lf 828752501724708890) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161207443) (lf 119856096542810) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8043645206227906461748) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1103475377126588436) (lf 14698602707) (lf 14698602707)) (node (lf 3260715) (lf 7674737344151785357360) (lf 3260715) (lf 3260715))) (node (node (lf 101715631349911) (lf 864774698050256920) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 8265060179407863906358) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 7305658325498614562824) (lf 120410617757850) (lf 120410617757850)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 94567060275244) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 123151745351708) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1008922871206674504) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 112155286896647) (lf 1187979) (lf 1187979)) (node (lf 3020251149) (lf 1008900880974020652) (lf 3020251149) (lf 3020251149)) (node (lf 114912724033677) (lf 1144030862041350228) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260681) (lf 7305793443383040573466) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235091) (lf 8053899275) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 918833286741590068) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 134703329247300) (lf 5839151175) (lf 5839151175)) (node (lf 3522871) (lf 7674728344649111994430) (lf 3522871) (lf 3522871))) (node (node (lf 120407194820755) (lf 7896161310237346398232) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592311) (lf 8265123229802647207990) (lf 4362592311) (lf 4362592311)) (node (lf 105785658223678075989245982) (lf 8781541966586139164680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424627))) (node (node (node (lf 188423) (lf 98965106786356) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 117654455762972) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 123152148201544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523800679) (lf 7305658332095684329492) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 139647305891912) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580074636) (lf 8265105209906579554348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 1008926170144309338) (lf 6375989319) (lf 6375989319)) (node (lf 3195157) (lf 855771896439357472) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 6715389545532692463640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 8265123228703135580212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167513) (lf 7453115184498247565320) (lf 5839167513) (lf 5839167513)) (lf 3293509)) (node (node (lf 2214846487) (lf 1008889887468552216) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 981890277923422272) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 7674512144379207122956) (lf 6913040483) (lf 6913040483)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 83572212826136) (lf 155659) (lf 155659)) (node (lf 35736342732817) (lf 963869282075574300) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 9371900858127027437632) (lf 106115557171361) (lf 106115557171361)) (node (lf 827437) (lf 828753600296828940) (lf 827437) (lf 827437))) (node (node (lf 221195) (lf 1144013270727770164) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 7527082324569524437036) (lf 11879637129) (lf 11879637129)) (node (lf 50032947060803) (lf 1008918473428697164) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438225983) (lf 7305766419586253045782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7674638256168252833928) (lf 117657073123414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 7527091336166825705524) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 1103464381204840456) (lf 15101206673) (lf 15101206673)) (node (lf 3244321) (lf 936849888703545382) (lf 3244321) (lf 3244321))) (node (node (lf 1677910037) (lf 9371756720948718764056) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 864791190724673590) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7010456377123196321800) (lf 1794139) (lf 1794139)) (lf 3211609))) (node (node (node (lf 1335435) (lf 119856096296988) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 105557948629020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 105561170165824) (lf 13624713411) (lf 13624713411)) (node (lf 1958065) (lf 891789698342109196) (lf 1958065) (lf 1958065))) (node (node (lf 7527046280383705464964) (lf 954868679756480519) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251171) (lf 7527136367765052981292) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921869) (lf 981901273710936148) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162371) (lf 828755800259641370) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 123152148201483) (lf 1220629) (lf 1220629)) (node (lf 1581233) (lf 9371810779537410097204) (lf 1581233) (lf 1581233)) (node (lf 14698569875) (lf 134702523695130) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 936853188446388286) (lf 3244337) (lf 3244337))) (node (node (lf 101715094446217) (lf 954846689523990552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 9371864823832450269238) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 963864887586111532) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1008918473160097820) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 981902372551442504) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 6272613642368306118676) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 116557561364552) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 7822338316140471222316) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 9371927891819419615318) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195149) (lf 828755800662294560) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 810731499300290584) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 7896161325630509187124) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470487) (lf 134706147819630) (lf 52232641470487) (lf 52232641470487)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))) (node (node (lf 981871590588432522) (lf 954846691940007960) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211743) (lf 1008906378800791606) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3252619))) (node (node (node (lf 1237127) (lf 954862082686615563) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 1008926169741606940) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263053914246) (lf 139646433263688) (lf 113263053914246) (lf 113263053914246)) (node (lf 7986798647) (lf 7305703368091958116372) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 963886877550231636) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 9371909854331165917228) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1144034160576069722) (lf 14027448519) (lf 14027448519)) (node (lf 3211543) (lf 7010528450110397169700) (lf 3211543) (lf 3211543))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 1008905279289163828) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120885321) (lf 5903624711100845686792) (lf 8120885321) (lf 8120885321)) (lf 3227975)) (node (node (lf 4228112411) (lf 83570937610264) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287591070) (lf 105561169920064) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6778806341) (lf 7305586270103599759372) (lf 6778806341) (lf 6778806341)) (lf 105562444922887)))) (node (node (node (node (lf 548883) (lf 98965375057948) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 98962892029980) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197630113) (lf 963875881427320896) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291503) (lf 828755799320117260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 8264952087519248678956) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 112158239916108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1720444884026638398) (lf 6051252716781923729434) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5570207763) (lf 117656804851798) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 8264961099116549947444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 7896026202248525037592) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 954863182198407222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 828750301493461000) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359067))) (node (node (node (lf 1597603) (lf 9328951324) (lf 1597603) (lf 1597603)) (node (lf 1008911880453030032) (lf 1008911876090232860) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161600707) (lf 981896874993221704) (lf 14161600707) (lf 14161600707)) (node (lf 140753461969072) (lf 828744804740546580) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 139271) (lf 981890281211904064) (lf 139271) (lf 139271)) (node (lf 11745452195) (lf 8265006130714777223212) (lf 11745452195) (lf 11745452195)) (node (lf 5436448781) (lf 1008922871475208276) (lf 5436448781) (lf 5436448781)) (node (lf 3318163) (lf 855785094605422618) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 123154631426144) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 1008905279020531764) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1103486373450989606) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391797) (lf 936856486981271620) (lf 3391797) (lf 3391797))) (node (node (lf 828746454143238280) (lf 83569595187224) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 172627486720026) (lf 954863183272247350) (lf 172627486720026) (lf 172627486720026)) (node (lf 53332690034775) (lf 7305766411889671651336) (lf 53332690034775) (lf 53332690034775)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 94567060668460) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 963886874261880860) (lf 1351717) (lf 1351717)) (node (lf 112163408068740) (lf 117655797940296) (lf 112163408068740) (lf 112163408068740)) (node (lf 1108019663920054450) (lf 7305631310497920057364) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302663) (lf 119856096297032) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 9371864818334892130348) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9371954913417183887446) (lf 1695823) (lf 1695823)) (node (lf 3326221) (lf 891813892027105312) (lf 3326221) (lf 3326221))) (node (node (lf 954862087250813074) (lf 954846689523630104) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995749) (lf 954862085102796852) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211594469526) (lf 1103496271069052996) (lf 118211594469526) (lf 118211594469526)) (lf 3408193)) (node (node (lf 18143888187405) (lf 963853889852588056) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341879) (lf 100063612010550) (lf 8523341879) (lf 8523341879)) (node (lf 141302345375905) (lf 6124985642184786214924) (lf 141302345375905) (lf 141302345375905)) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 981883680853491723) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 123152013983772) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7896161338824648720460) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577650871) (lf 7674728321559367811092) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 1008922873824018516) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 9371927868729675431980) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 123152148234336) (lf 16040714439) (lf 16040714439)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 774702705502683160) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578646) (lf 98962892423220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967253) (lf 7674512142180183867400) (lf 8120967253) (lf 8120967253)) (lf 3162443)) (node (node (lf 6375858207) (lf 918828887084204060) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 8043699256020504772672) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 828747003226963980) (lf 61029808136231) (lf 61029808136231)) (lf 810731505138958360)))) (node (node (node (node (lf 1138821) (lf 9060286492) (lf 1138821) (lf 1138821)) (node (lf 106113677910169) (lf 100060390408220) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 981890279936835648) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2089199) (lf 891813890684928012) (lf 2089199) (lf 2089199))) (node (node (lf 42334217805837) (lf 1008906381418037302) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351817) (lf 7084369473998944649260) (lf 1351817) (lf 1351817)) (node (lf 14698520779) (lf 1144026463994839116) (lf 14698520779) (lf 14698520779)) (node (lf 140754603131070) (lf 7010483408616565243930) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12013707411) (lf 1008926172627337306) (lf 12013707411) (lf 12013707411)) (node (lf 1450159) (lf 864790089333997620) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 134699301978120) (lf 14430150867) (lf 14430150867)) (node (lf 3309863) (lf 101166881685552) (lf 3309863) (lf 3309863))) (node (node (lf 88520954929301) (lf 9371765728147973521432) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 100062269603894) (lf 12416639157) (lf 12416639157)) (node (lf 120960977617098) (lf 7674566185375712411656) (lf 120960977617098) (lf 120960977617098)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 139647305891868) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 112155286896668) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 112158239719496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 105562176946240) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 918828887084433452) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 116556286427220) (lf 114912724082829) (lf 114912724082829)) (node (lf 3383707) (lf 7231979445490303877146) (lf 3383707) (lf 3383707))) (node (node (lf 83417800140907063963435012) (lf 9060679780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1103486374122078256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522869) (lf 108863999950918) (lf 3522869) (lf 3522869))) (node (node (lf 50029859676187) (lf 7896125281440327368728) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559213) (lf 963870382527004726) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 7674728314962298044424) (lf 69825364451407) (lf 69825364451407)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 819754097556504628) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 116556286296092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56629748359235) (lf 119853613269064) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 828752501322055700) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 9060515912) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 954857685714108460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 117655798071382) (lf 7449747535) (lf 7449747535)) (node (lf 3260687) (lf 1071957877122252832) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 83569594826776) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 963869283015376948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 5903588682303826657288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 981868288362102808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117047) (lf 1144014369366933558) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214430625952) (lf 7010429357724455305228) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3219847))) (node (node (node (lf 9740205143286557491204) (lf 1008905279020367883) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 6845923356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 8043744298613848326220) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105565) (lf 828747003898052630) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 116557561495636) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9371954890327439704108) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1144037459110969440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326235) (lf 7305766427282834440228) (lf 3326235) (lf 3326235))) (node (node (lf 6715326495144419672198) (lf 810731500642664472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 1144013269855158324) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 828744803935240200) (lf 8120868889) (lf 8120868889)) (lf 3178833)) (node (node (lf 10671579287) (lf 94564711235612) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 918839885153534016) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040878283) (lf 7674539165976971395084) (lf 16040878283) (lf 16040878283)) (lf 954846692946640920))))) (node (node (node (node (node (lf 286725) (lf 1008889888743620632) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 98960878764060) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744825) (lf 954868680830386240) (lf 141300197744825) (lf 141300197744825)) (node (lf 15973564586) (lf 7305631306099873546252) (lf 15973564586) (lf 15973564586))) (node (node (lf 684626317392527492) (lf 98964099989515) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416508069) (lf 6715425585324827770924) (lf 12416508069) (lf 12416508069)) (node (lf 5436416009) (lf 981896875664425036) (lf 5436416009) (lf 5436416009)) (node (lf 140753864720572) (lf 855785094336987158) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 11879587985) (lf 1144030862913814612) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1144008871808794668) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 139646433427558) (lf 15101206733) (lf 15101206733)) (node (lf 3522845) (lf 882806693175001126) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 7896071254737473241142) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792315561036808216) (lf 675614717204676616) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3391829))) (node (node (node (lf 1335431) (lf 117653515763723) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 100062403674140) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 9371954901322555981888) (lf 5033730115) (lf 5033730115)) (node (lf 17114718415) (lf 7453340366678639755276) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 1144014370239397942) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 819749698234925100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 963886876543598676) (lf 1679437) (lf 1679437)) (node (lf 2105569) (lf 6272640667264605274138) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 1144034161448697946) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8265006135112823734324) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 134702523645972) (lf 14430134467) (lf 14430134467)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462601) (lf 864774699392434200) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 918834386253217846) (lf 12953526453) (lf 12953526453)) (node (lf 15101305051) (lf 7674593206973476683784) (lf 15101305051) (lf 15101305051)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 94567328710700) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 6711476252) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 116554944118856) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 112159246352456) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 94564711465004) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 981902373222563926) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 9329115238) (lf 117110136283283) (lf 117110136283283)) (node (lf 819754100241744018) (lf 918833286875807796) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376054855) (lf 134703463465030) (lf 6376054855) (lf 6376054855)) (node (lf 3359035) (lf 8781532989073698357310) (lf 3359035) (lf 3359035))) (node (node (lf 86871821664394) (lf 8043735262827291246616) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592303) (lf 981884781036519478) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 7674755336560062316552) (lf 1843297) (lf 1843297)) (lf 3473779))) (node (node (node (lf 319495) (lf 98965375221812) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 117654589980700) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 123153356161096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800663) (lf 6494019607249497178132) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 112159514984524) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 963864884968865836) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1008926171352268890) (lf 7449731143) (lf 7449731143)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 7084324427007554584600) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 981883681524891700) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 7674476113383164837896) (lf 6510272585) (lf 6510272585)) (lf 3342661)) (node (node (lf 4228128799) (lf 9371954879332323426328) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 1008911876090298432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 666609716973174796) (lf 6778806339) (lf 6778806339)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1143997877564981272) (lf 286731) (lf 286731)) (node (lf 53328528777233) (lf 981883680853491740) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 8043744292016778559552) (lf 106115557105825) (lf 106115557105825)) (node (lf 630829) (lf 7305658327697637818380) (lf 630829) (lf 630829))) (node (node (lf 352267) (lf 864791193341919286) (lf 352267) (lf 352267)) (node (lf 1450151) (lf 7822230229749414133804) (lf 1450151) (lf 1450151)) (node (lf 99739700883462732043010058) (lf 1008918473562914892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1720444884563640414) (lf 7305793441184017317910) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1204243) (lf 117656804704342) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 1103469878763061256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 101166210596902) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 7084369463003828371480) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 864791192066850870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 7305604282303086018568) (lf 52232909905947) (lf 52232909905947)) (lf 3227993))) (node (node (node (lf 1597579) (lf 123154631229468) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 918839882200645660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161584323) (lf 1144019866925072448) (lf 14161584323) (lf 14161584323)) (node (lf 16040730801) (lf 5682272796012252938260) (lf 16040730801) (lf 16040730801))) (node (node (lf 918828891648401546) (lf 954868683447631936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 10994466657705893576714) (lf 7822284272944942678060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 981901273845153876) (lf 42336231399437) (lf 42336231399437)) (node (lf 3187075) (lf 7010528444612839030810) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 123153356161031) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450129) (lf 918833285130944564) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1103486373048336416) (lf 1744981) (lf 1744981)) (node (lf 3260721) (lf 104465953439806) (lf 3260721) (lf 3260721))) (node (node (lf 6789122479188201341064) (lf 963853888912949272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864792845495992472) (lf 7896161326730020814902) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 936849886690279432) (lf 15101305037) (lf 15101305037)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 981879286095626284) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 112156897542172) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1008923970718318664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 828750302298767380) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 117653516124167) (lf 1302667) (lf 1302667)) (node (lf 103915728511147) (lf 8043699245025388494892) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769868) (lf 1008923970986836054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3244301) (lf 828759099197227040) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283269) (lf 864774695634042904) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 8043735278220454035508) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1103489673596534846) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522875) (lf 891820484667686980) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236565) (lf 9371900836136794882072) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 1008906378935009334) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 5682263784414951669772) (lf 6510223393) (lf 6510223393)) (lf 3375481))) (node (node (node (lf 1368199) (lf 954862086377865268) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 119853479051292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661100425350) (lf 8053899336) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986667575) (lf 855785094202769428) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 981901276059746388) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 119854821326938) (lf 16040730831) (lf 16040730831)) (node (lf 3227927) (lf 7305676355290286866468) (lf 3227927) (lf 3227927))) (node (node (lf 118207768879251) (lf 7895981166252251250712) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1008905279423381556) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839069209) (lf 828743704423596040) (lf 5839069209) (lf 5839069209)) (lf 3260743)) (node (node (lf 6375596059) (lf 1143997876692516888) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588483047582) (lf 1144019866924679232) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806309) (lf 5903651734897633214476) (lf 6778806309) (lf 6778806309)) (lf 9060286475)))) (node (node (node (node (lf 548899) (lf 100064886702108) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 98964099989532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7121298999747529801888) (lf 9371909865326282195008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1648378493358686254) (lf 7305703363693911605260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1400971) (lf 963870384875814966) (lf 1400971) (lf 1400971)) (node (lf 1450149) (lf 810742497637990444) (lf 1450149) (lf 1450149)) (node (lf 13893214411) (lf 1144026463994675276) (lf 13893214411) (lf 13893214411)) (node (lf 140204310388927) (lf 6272613645666841002010) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812127763) (lf 117655797940235) (lf 1812127763) (lf 1812127763)) (node (lf 1369129474381430800) (lf 819754094939258932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107619411) (lf 1103489669972656136) (lf 6107619411) (lf 6107619411)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))) (node (node (lf 2214797333) (lf 8264961083723387158552) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 963870381587365942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224209946) (lf 7010483398720960593928) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 6845333515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 105559827677212) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1008918473160097864) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 7010438369321756573716) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 1008911878976176192) (lf 385041) (lf 385041)) (node (lf 783720904639398026) (lf 864785693166534700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 1008922871609426004) (lf 5167947789) (lf 5167947789)) (node (lf 3350935) (lf 891813891624452122) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465157) (lf 1144037459715145824) (lf 29139004465157) (lf 29139004465157)) (node (lf 434227) (lf 98962757976116) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 1103490771497566246) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424565) (lf 107764488323140) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635278472) (lf 83570937364504) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 172627486654490) (lf 954863184614424630) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825498701915) (lf 7674701293364533772296) (lf 69825498701915) (lf 69825498701915)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 94566053412875) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 981901273039798300) (lf 55528894275619) (lf 55528894275619)) (node (lf 116561454579844) (lf 1144031961552699464) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007253) (lf 7674566191972782178324) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 123151745351687) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 7896161321232462676012) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 117654590095446) (lf 5436465227) (lf 5436465227)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 7822230218758660702340) (lf 963853888912588824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996995733) (lf 9371900851529957670964) (lf 103915996995733) (lf 103915996995733)) (node (lf 135254360342678) (lf 134703462727750) (lf 135254360342678) (lf 135254360342678)) (lf 3440961)) (node (node (lf 10477894764999764770828) (lf 963853889986805784) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8523341871) (lf 1144014369366769718) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 6272559594774731063308) (lf 140752589652176) (lf 140752589652176)) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 981883684142137396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 123152148201500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528773) (lf 954875277900152908) (lf 4899528773) (lf 4899528773)) (node (lf 139654554370230) (lf 7674737328758622568468) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 5436219409) (lf 1008922871206674443) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1008900881242652716) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 123153356193888) (lf 1712209) (lf 1712209)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 118208171532435) (lf 774702706844860440) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512780695877238806) (lf 98964100382772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510256153) (lf 666607517949919240) (lf 6510256153) (lf 6510256153)) (lf 3195211)) (node (node (lf 10805829787) (lf 954857684640038940) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 8265060184905422045248) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 7010456379322219577356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 819738704393715736)))) (node (node (node (node (lf 1204357) (lf 9328721948) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 954863182198259740) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 9371927879724791709760) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1958095) (lf 909828289194442764) (lf 1958095) (lf 1958095))) (node (node (lf 80999653353768227677749252) (lf 100062269456395) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 819749695013699628) (lf 12416589961) (lf 12416589961)) (node (lf 13893198019) (lf 8043744303011894837332) (lf 13893198019) (lf 13893198019)) (node (lf 140754603065534) (lf 7305631313796454940698) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14161191059) (lf 119856096378970) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 7527136372163099492404) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 1103463281961631756) (lf 14698586323) (lf 14698586323)) (node (lf 3326247) (lf 7231979457584931782704) (lf 3326247) (lf 3326247))) (node (node (lf 84122774184073) (lf 864774696171208728) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 100063611781174) (lf 101717107974297) (lf 101717107974297)) (node (lf 120960977617050) (lf 828752500516749320) (lf 120960977617050) (lf 120960977617050)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 810742494416699403) (lf 4630585349) (lf 4630585349)) (node (lf 3422904355) (lf 116553870278684) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 1144026463994478664) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 6272586620770541846548) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 105561169854475) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 954857684640268332) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 1144030862041186388) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 7305766421785276301338) (lf 3178761) (lf 3178761))) (node (node (lf 83418980732527781374738436) (lf 8053882891) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 7896125296833490157620) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359031) (lf 936859785516154954) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 918817893578801176) (lf 6107144219) (lf 6107144219)) (node (lf 12685058221) (lf 963870382661222454) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 882780300064096264) (lf 69825364451359) (lf 69825364451359)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 864790093561856052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1144030862041055260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687899719) (lf 119854821228616) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147495) (lf 7010501419716539875348) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 9060532296) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 954857687056285740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1144031961552830550) (lf 5302214727) (lf 5302214727)) (node (lf 3293455) (lf 7231979448788838760480) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 83570937004056) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 963869283149594676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 828739306377019400) (lf 6510272597) (lf 6510272597)) (lf 3178821)) (node (node (lf 1279039888305586188) (lf 981868289704280088) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117039) (lf 918839882200711232) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589553824) (lf 7231790286609372577804) (lf 140752589553824) (lf 140752589553824)) (lf 3416479))) (node (node (node (lf 9740205143287027277830) (lf 1008905281906409524) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 8053882908) (lf 12282290339) (lf 12282290339)) (node (lf 4899528713) (lf 963882477154910284) (lf 4899528713) (lf 4899528713)) (node (lf 2105533) (lf 828750302432985110) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 116555078336523) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 94566053871660) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 1144037459111116896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 7895918115861830975622) (lf 7527082313574408159256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 1144013269855305780) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967241) (lf 7231799291609604079624) (lf 8120967241) (lf 8120967241)) (lf 3211601)) (node (node (lf 12819095707) (lf 94566053412892) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 9371864829330008408128) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040878251) (lf 6051252709085342334988) (lf 16040878251) (lf 16040878251)) (lf 954846693215076376))))) (node (node (node (node (node (lf 548869) (lf 83572212662296) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 918833285130780700) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 954868680964603968) (lf 106115691323553) (lf 106115691323553)) (node (lf 15168258218) (lf 7674566187574735667212) (lf 15168258218) (lf 15168258218))) (node (node (lf 1138699) (lf 98965375615028) (lf 1138699) (lf 1138699)) (node (lf 1368229) (lf 7084360466799689891884) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 981896877006602316) (lf 1663051) (lf 1663051)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087))) (node (node (lf 14027071633) (lf 981902375571374166) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 7084369478396991160372) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 1103458883646619656) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 810731502521712664) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 8043645207327418089526) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900401952093700120) (lf 5903651732698609958920) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3539285))) (node (node (node (lf 1597575) (lf 117657073008668) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 100063611633692) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 105561170149440) (lf 5033746499) (lf 5033746499)) (node (lf 2105583) (lf 7453376395475658784780) (lf 2105583) (lf 2105583))) (node (node (lf 774698310208405636) (lf 105562176553024) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 9371909876321398472788) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105537) (lf 828753601236353050) (lf 2105537) (lf 2105537))) (node (node (lf 14161240211) (lf 123152013983751) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 864790091213045812) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1103489670777962516) (lf 14430134419) (lf 14430134419)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801))) (node (node (lf 88520954912905) (lf 9371810764144247308312) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 918834386387435574) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853205) (lf 828755799051681800) (lf 14832853205) (lf 14832853205)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 918828891312324652) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 8053653532) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 116556286296136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 112155286896651) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 94566053642284) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 981902373356781654) (lf 121509793800333) (lf 121509793800333)) (node (lf 3326217) (lf 7305649331493499338784) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 139647305891960) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 918833288083767348) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 134703731900490) (lf 6376054807) (lf 6376054807)) (node (lf 3391803) (lf 7674737351848366751806) (lf 3391803) (lf 3391803))) (node (node (lf 119857371897994) (lf 8265096191712208519192) (lf 119857371897994) (lf 119857371897994)) (node (lf 4362592287) (lf 981884782378696758) (lf 4362592287) (lf 4362592287)) (node (lf 6510338129) (lf 936823495592640520) (lf 6510338129) (lf 6510338129)) (lf 3506547))) (node (node (node (lf 581639) (lf 918833285130780679) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 117655797940252) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 1144037459110920264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800631) (lf 7010528441314304147476) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 112157031759883) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 963864885103083564) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9371954915616207143002) (lf 7449862223) (lf 7449862223)) (node (lf 3293461) (lf 828753601907441700) (lf 3293461) (lf 3293461))) (node (node (lf 84023517546408279848181766) (lf 774702703623634968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307680295) (lf 981883682867068980) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967255) (lf 5534689829625983565832) (lf 8120967255) (lf 8120967255)) (lf 3162439)) (node (node (lf 6375612447) (lf 83570937593880) (lf 6375612447) (lf 6375612447)) (node (lf 1144019871287656622) (lf 105559827742784) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859779) (lf 8781316788803793485836) (lf 1859779) (lf 1859779)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 94567328481308) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 1008905279020367900) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 8265105220901695832128) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 100064618414134) (lf 614411) (lf 614411)) (node (lf 1515687) (lf 7896017206044386557996) (lf 1515687) (lf 1515687)) (node (lf 12175202411205714526218) (lf 1008918474770874444) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1720444884563640382) (lf 7674728322658879438870) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1543675923) (lf 117654589980683) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 7896026217641687826484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 2214797335) (lf 819738699897421848) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 9371810780636921724982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 7674539163777948139528) (lf 52232909840411) (lf 52232909840411)) (lf 3277145))) (node (node (node (lf 1335443) (lf 6711115783) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079184) (lf 954868679756480540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 954875276826345544) (lf 15235326147) (lf 15235326147)) (node (lf 2105553) (lf 5903633724897170210836) (lf 2105553) (lf 2105553))) (node (node (lf 918828891447050372) (lf 963875882433953856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 981901275053113428) (lf 5167996941) (lf 5167996941)) (node (lf 3195139) (lf 828759098794573850) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 123154362990688) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 954862082686779444) (lf 12953460881) (lf 12953460881)) (node (lf 5704818709) (lf 134702523777060) (lf 5704818709) (lf 5704818709)) (node (lf 3309873) (lf 891820490707484740) (lf 3309873) (lf 3309873))) (node (node (lf 720660063086346376) (lf 981868287690866712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228210715) (lf 8043735279319965663286) (lf 4228210715) (lf 4228210715)) (node (lf 14832804045) (lf 101164197330952) (lf 14832804045) (lf 14832804045)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 1008900883859898412) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 112158239719452) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366530) (lf 117654455763016) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 117656804573256) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 1008923971121053782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260685) (lf 855785095008075808) (lf 3260685) (lf 3260685))) (node (node (lf 810731505810817156) (lf 83567715778584) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804116066455) (lf 1103496270666399806) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 936857580453101638) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 8043744270026546003992) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 1008906380142968886) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 5903624713299868942348) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408249))) (node (node (node (lf 1630343) (lf 963869285364187188) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 119854821228572) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 139646433280072) (lf 117661570228358) (lf 117661570228358)) (node (lf 17114783959) (lf 7231979442191768993812) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957257) (lf 981901276328181844) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 981879283478380588) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1144034160576086106) (lf 13893198023) (lf 13893198023)) (node (lf 3277079) (lf 7010555471708161441828) (lf 3277079) (lf 3277079))) (node (node (lf 100615985504407) (lf 8043555118842196099096) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437260579116744491030) (lf 1008905280631341108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120885273) (lf 7231790284410349322248) (lf 8120885273) (lf 8120885273)) (lf 3293511)) (node (node (lf 4228112407) (lf 810742494416699420) (lf 4228112407) (lf 4228112407)) (node (lf 1144019320927797406) (lf 7822338327135587500096) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778560549) (lf 6051225687487578062860) (lf 6778560549) (lf 6778560549)) (lf 83572212072472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1144013269854748700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545776) (lf 8265123235300205346880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1648386740299874350) (lf 855785093665898508) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 810742498980167724) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 112158239932492) (lf 120410282221763) (lf 120410282221763)) (node (lf 140754603131118) (lf 6493974574551758274586) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 10134659219) (lf 117657073287254) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381414416) (lf 819754096281436212) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107586627) (lf 1103490769484300296) (lf 6107586627) (lf 6107586627)) (node (lf 3227943) (lf 855785095679164458) (lf 3227943) (lf 3227943))) (node (node (lf 1677893641) (lf 819738701776470040) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 981884780365283382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 7231844327605877866504) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440987))) (node (node (node (lf 872488965) (lf 8053293067) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 105561169854492) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 112156897542216) (lf 14161633475) (lf 14161633475)) (node (lf 974931) (lf 7231799298206673846292) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 105562445217856) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 864785694508711980) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1008922872817385556) (lf 114912724082885) (lf 114912724082885)) (node (lf 3449251) (lf 909828290133966874) (lf 3449251) (lf 3449251))) (node (node (lf 46731190509573) (lf 6845923339) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 98964100153396) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 134702523826218) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3473717) (lf 1071964475802632260) (lf 3473717) (lf 3473717))) (node (node (lf 828750302635262088) (lf 1143997876692123672) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 172626681348122) (lf 9371900852629469298742) (lf 172626681348122) (lf 172626681348122)) (node (lf 69825498701911) (lf 7305793433487435923464) (lf 69825498701911) (lf 69825498701911)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 94567329103916) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 1008922871206674460) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561924366468) (lf 1008926169741606984) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007221) (lf 6272631656766815633428) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 123154362794056) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 8043735273822407524396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 117655798054998) (lf 5436465223) (lf 5436465223)) (node (lf 3211535) (lf 936849888300892192) (lf 3211535) (lf 3211535))) (node (node (lf 954862087049461892) (lf 981868287690506264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 8043744285419708792884) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 5460866824533992112136) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 963853891194765336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372719) (lf 100063612026934) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709823778976) (lf 6493920523659648335884) (lf 123709823778976) (lf 123709823778976)) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 123153356161052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 954875279242330188) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924214) (lf 891794096388620308) (lf 25233924214) (lf 25233924214))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1008900881376870444) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1144037459110953056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244315) (lf 101166076379172) (lf 3244315) (lf 3244315))) (node (node (lf 118209782145171) (lf 9371720692151699734552) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 1144013269855141940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120868937) (lf 5682272789415183171592) (lf 8120868937) (lf 8120868937)) (lf 3244363)) (node (node (lf 10805829783) (lf 981879282806915100) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 918839883811356736) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 7305604284502109274124) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571943997464)))) (node (node (node (node (lf 1335429) (lf 116557292929052) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 963870381587218460) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 1008911876358930496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1958063) (lf 936849886958714892) (lf 1958063) (lf 1958063))) (node (node (lf 81000833945388945089052676) (lf 100064887078966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 7527091331768779194412) (lf 1515697) (lf 1515697)) (node (lf 14698537163) (lf 8265105231896812109908) (lf 14698537163) (lf 14698537163)) (node (lf 2105599) (lf 7674566195271317061658) (lf 2105599) (lf 2105599))) (node (node (lf 10403111059) (lf 119853613269003) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 7822284277342989189172) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 7305766433879904206896) (lf 3195179) (lf 3195179))) (node (node (lf 101715094462613) (lf 7527136356769936703512) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 1144014369366540342) (lf 12953526455) (lf 12953526455)) (node (lf 120960977551514) (lf 7231862342004387381256) (lf 120960977551514) (lf 120960977551514)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 117653516124188) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 963886874261880904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1666396739890462770) (lf 6493947549655459119124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 105562445381696) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 963864884029227052) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 116556286443604) (lf 121509793849485) (lf 121509793849485)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 9329115236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 8043699249423435006004) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1103496269726875696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3408183) (lf 114361558089808) (lf 3408183) (lf 3408183))) (node (node (lf 6107160603) (lf 918817894920978456) (lf 6107160603) (lf 6107160603)) (node (lf 105565801316524) (lf 963870383869182006) (lf 105565801316524) (lf 105565801316524)) (node (lf 105784551419033653416149022) (lf 7674737322161552801800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359091))) (node (node (node (lf 1105927) (lf 864790088797028363) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 981902372551442460) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 1144034160575987784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147479) (lf 6272640663966070390804) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 6845693963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 9371900847131911159852) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 1144031961552978006) (lf 6375989323) (lf 6375989323)) (node (lf 3326223) (lf 7305766425083811184672) (lf 3326223) (lf 3326223))) (node (node (lf 47832447000599) (lf 1143997876691763224) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 963869284357554228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 7231754255613330292744) (lf 5839167561) (lf 5839167561)) (lf 3195205)) (node (node (lf 1302559) (lf 9371927857734559154200) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 954868679756546112) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214430625952) (lf 7305577262904345001996) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359103))) (node (node (node (lf 9731907717) (lf 98962757812231) (lf 9731907717) (lf 9731907717)) (node (lf 12282355879) (lf 139646433263644) (lf 12282355879) (lf 12282355879)) (node (lf 5436416069) (lf 963882477289128012) (lf 5436416069) (lf 5436416069)) (node (lf 2007261) (lf 7305649325995941199894) (lf 2007261) (lf 2007261))) (node (node (lf 10805715081) (lf 116557293224020) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1144008871808630828) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 8053899364) (lf 123709085573325) (lf 123709085573325)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773))) (node (node (lf 7896026202252887867526) (lf 7822230218754297856024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 864791188845625398) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510157849) (lf 7305586267904576503816) (lf 6510157849) (lf 6510157849)) (lf 3244369)) (node (node (lf 12819095703) (lf 1144008871808172060) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421857) (lf 7896161332227578953792) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040681643) (lf 6272613637970259607564) (lf 16040681643) (lf 16040681643)) (lf 963853892201398296))))))
set_option maxRecDepth 524288 in
private def p32228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22407382c50082027238dc01720fa1c6a860c06d03ee0e0c0bd50bf83ee037a36dc04f1ed90216034808484ef019413b40c18db6030281fd03f014142f62e384fc9fcf1d9c35e46d581823f9c36a50bb8636037a85cc1a3045142de11485d8a107420c10c427984f203027fdc2ef1ff542d608490b48eeb1f6c3ba50b5812a0bec06f50b380c2030436a87d90d7a01e40028ffe864f0c9c06f50af820a08aa813c68b0b851dae060902702c91b6606086d50db21f643e586bd0ed642bc22f50b18ef613f282fc48109ed01f603e905f043142ae0f5808b215542be0038078a15b0dac80650ab822a0dac82d428d851a18ca854c03701411b7e36f80c0a14f030436a87d90d7a01e2852c061031a05927bcc5cb1ef1428e82e877ea1431b540604fff9ffe09da84fc1a902a11f063ee87c10c7d425e0309096a13b4174395509b81d64266030807ca12f00ec03a5095831a03ac174900ca127018480e502f87e60c52812c5cb09f9403603090250f461c6c13a8011000a4032812c0610d8a1bc48174279a04a09e2848c6ed0ded405600b80c1202a1aba392c7a30e49423e0ff838e8ec31f2c3b047718e9e1dc281fd03f01811b5e36b80c09ef3030427e8f790da9085682f8214a11b4174366508b8a2a16cc2c950898b6633da843c2fd07d542161e483f48e8f1f743a350838dda1c2a391c7b70e45403e04880fb05ae403a840c2250bbd41fe3e887548d6b1ad43c1507d8f461ac27eac7e30f2b1f743ca47459faa1d123e8c7d30fa11b7636e80c08f0b1f743c2507b866a0d3283cc3b320ef0fd435dc6bb0e8941d6141838ea0e7141431950718cca16dc348506f866a0d2a836c1fd07dd41ae1958416838f024c0fe81c6a0d30ce41e983b2a0cf03e480f47df8fc21f7c7f646e38dc61f6c35f5065866a0ecc831c7450fc21f3433b506189da037a389c0f70e253fde06380cd1fed416619a90588e3f0ab406090150e3d1c5e3e58716a0bf1c2c82ec7cb0d814136032904ca0b7018c060902702d11ab606086d50d5a1c9c18a505986963f1c1d950578fc21d1282ac39f07dd414e06d83eea0a30d2c827cfe90ced1ca638f872906213e5e0258f96a09b00e403a4feb9fd619da825c0f120651b2e3ed86caa0930bb481950478e2a41163ed871ea04b409438b5043812203f4053504183c2073c060809f207f1b543ec86c8a043039c16283108e27024402480a68d6b030435a86de8d671c4c38d86ad0d661af43b79020a07b1b640605021a04201e281dc7cb0ed540e638d87a30edd40de3978310a06b109c2a68466a067030436a86ad20631c9c188502f80ea000c0b1502d813a0c3c815c6cb0e531f6c3945029812e13a406f5023a0460302376c7cb0dd9409e37690258f961b62811c6db1f26058a397c6b30e5d40860038460a03f02447fb46e98fb21ba280ec0751ff303047fc86bca0371edc37c5009a0121c4a80cc1e902c5405e3ec87128deb1f6c37a47678fb21d9a80ac7db0dad404e20383eaa0231c1c10b500f80a6029a38cc11702f51bbe37787b70e3140360b1807520171ba4804c7d90d79401e38490058fb61b8a801c32b083d4006359871a9fff1c6c06086b30db93ff604981c68397024c0e54ffb847609d20e5c11f03953fe63ec86d49fef01440534ff5818e03241f74f618126072a3a1c65b1ec10fa632d867687cf0fa406c83e68d731ae43a14fc79f8e1d12124c2490496194a7f9c3b30c7a164a7f8c17307253fbe0de81d69fdb196c3484fbb9f761d127f5c34d1fd31f3c399c7dd0e653f8e32b8fe28d6f1f4435b875507e93f9e356877b09f13f96083822e9fc70cec1ae4fe182560d327efc63d06993f7612180348d771aec3a84fdb8a26164a7ecc6670d213f5e10883f69fab1aec3a883f69fa70fdc1b98fd18ea21cf63f0873c9f9f083c1fb4fcd8a2a164a7e5c6610ced1cd639a83f70d6e1d527e4c7df1f8f1f843984fc586660d327e1c5a90d093f060af83728f871f0c31f4fbf8a1218ca3c9c7930fc21bf27dec7e10f253eee3f087cc9f73142c2ef4fb78d6e1d041b94fb58e023ece3e987349f630c0c15a46ab8a26146422380170eba1f643554faf8b52126c2644fad8cce0f341b84fab84820b4415a4fa78cf61a0c2d58fa69f5319ec34185ad1f4f08b411581f9082d156621885589f4b066c7d1c117029d3e8618887130fb21c9a7cfc6a31f3b0eec3424f9b8196036c1154f9980de11aa7cbc06901fe069c0424f958eda3e4e3db86ee9f23034406b80348487090c12286529f1f01bc277846a88d301bc27784689f1b03fc0fb81a104513e2e2d684cc9f13191c32685549f0f33f43378cd09f0b135427d4f838b6a173a7c0c0ff03ee0684115479d8fb21e727bfc19b1efb045c0a842338b5a1342116c233018e08b27bdc0d9045d3de63ec877a8ab3025c27784a28aa7156432485529eef174c2e886849eeb3dcc2a94f6b812e10ac7b54f7389d63dc6037842908d53dbe03484eb08d53db6034810301093dae25b84e909453da627584689ecf091c15a47af8fba1eba7b2c6451ec716b43424f618cee1a3c3e68f5f8fc21f7a7aec51f0a4200d27adc33907860ec27acc24706020a022c8c5b30a2a16427abcf570ace15ac5f24f5797c215f46074f559eaa2e542be8bb89eab159c2b58b989ea7304c611856517d5) (ReplayFast.packedGroup 6 0x46ae2d3851d0a7146a62bb88dea34f126c8a151a58a3a14f28d1c3c9076946863148600a33f0e9c1b1519d82e6156e339855aa33719cc1c85199865610528cbc51b0a75465635485d4a3270ccc1e68372a32316ac8c7c51b0a7146361dc8684a3170cec1af491f87720d7241ac12b0116022448f8834a3131d247d9907a925719cc0b98390923f1bf482b808b011a24ac48f808f1f7a165c31e83b6925724ac28e852311fa158448751818d4a1a12495d181125616942cd89370c12126c47351878b52461624d859aa30719cc0b98554a30315f446f517f8b6a165241ac1db1069400e3539002a2fb0c0c1f5517b8ebe1df28bcc51d0b350c9e18c8326a2ef080c2ec517583fa07128b9c62301bd45c683f83f6a2df14142ea516d8272076a8b5cf730a6d45a630d8696a2cf415c37e5165866a0eda8b1c31d082d45860458089041e07628afc5130b2d41b6181906ca2bb01943b7903b200240f40068276a2b7024407c80dea2b31a0c26451578b5216823dfc7b50f7d455602a80a89d83049c760515388c23f9c03c47c780c615343e38f9502d13c867f380769ce311f42418f209c4b3afc73881d11c49454602480a8a29f047c864514d80463d828a5c5230b3545260fd811f038917762ee867b0bad1c2604e8709042d451e1d18182a28b07bc1b58162a287148c2d2859aa28304640fa81c4824f07147fe81270b3540de81b86f0a21f443c7c650cb8bd2432a89fc105045144f606c8228a27719c434b5139886a10cc32951378ee2117a89ac04b0109104e2d684c8881b104c2068684a26713ac7cc51318a3614da897c54702c944b63509116a25708dc84b900904e944a619d835aa24f13643b9512581f6407a891c06b03fe037a890c66f223f1a8434d511d80ee446e846809ea233067c0a751178c4a1a5a88ac40107c9444e30d8604a1bb0bbc11d808d00ca40f438b90dca223066c114510f863a1c4a85fc06b217d4436071803700e9442e06e850ca21316bc342510782a2056408d835aa20b173427b51038846117a880c61d01bd43fe08b8182a0c307fc0359060a1fb05f401884708e131b2c38450fb885a115210ac037039e085209dc09d027643e637286cca1ef0cd41d850f58962027a879c5af0a7143c62e68216a1df13ac286462f8c5e1a12876c0fd21d713140544405880a1a12874c03308a51b860b286e90dc1439e2a68168a0231dcc80850e58a5e04f2871c0f10e5142460b290910381435e86b83e4a1c3181c2f4826ca1bf10a423850dd84ea0d941f250dba0ba01e286cc4f31ee1435e1858696a18b1dcc86250d5856e029a869c11702f51ca61738728a1a30fc41f250cfa0ba01d2863c42908a5430607e84c3015542ae2148454a153053c017826ca14b041c115503f85ce40fa216c42f085a194a850c1ed0ee5425635090658cde1a5a82fc73d0e61410617382b9207f08e4394c729055940960738041058a409281cc1070a190e561ca817ca06b063480c43958ce60e3a1c6c38d0c960e52817d03908c140b602480f7010901f6030807ca04f00848635025811240b27ffc089207d3e3e0328ffe84f3019413c4f538cc241923f0c0e520811aae28b86aa8d67019c35947dd88623e3a3edc0ef20bd1f6626c90248fa70bac81747cb89ce409a3e4c2f521551f1e26f90348f873d5c7a947bd83c642923ddc1e321291ee604490a880f3018403c407580c201d203dc06100f501de030807684eb019413a40a181120282156c08d0559070604581c088c7019c231446180ce118204ec0890139123e047848e88bf019c22f446780ce119a232c06708c909ee032827a82d3018c0b4416580c605920b3c06302cd058e0318162891b023c2464491811e124204fc089013d124e04784928f6f068c86047b38fa61f0a3d5c7d30f651d063e987408dff1f7437f478d8f961e32372c7cb0dc91dce3ec90a08eb71f643b947598eb61d623a6c75b0e991cee3ad873a8e0b1d6c38247a98f561ea23ccc7ab0f311c0e3d587028f6b1ef43da47b18f7a1ec2358c7e10d611d3e3a787ba8f4b1d3c3d247918e9e1e423c1c74f0f051d963a787648f471e8c3dc47118f461c423d0c7b70f411e3e3db878e8e1b1edc38646af8fb61aba3afc7db0ebd1c3e3ed870e8c7f1f2431f47c58f8e18fa3dfc7c50c7d1ac63df863e802f1ac400b46af8d5e005a10ac0eb00c208527fdc0651ff5406608a806320313ec604a8fb09f5702547d54f6980de3da2251c097094502be04880ae81570244055435f8cae0d7a1b0c65706c10a060368280856b025415a4f67812a3d9a29cc6550a7105ee035817a830301ac0c0418380d6060a054c0910151029e04880a6815b0244056417f80d605fa0bec06b02f914fe32a853e8a77195429d45378caa14da29ec6550a790d7632b835c86c7195c1b1435b8cae0d6a0e2c0930389072604981c888db01bc236446f80de11ba234c43108d13d660368f58a0c30c2c83050cd80d607dc0d1817a842b085403a471983ee01ac0cd871880fb1734242807ca197179c01a46c18d821f2c3958314a09b03b482650c980d607dc0d0817a88231044342431385d603c41f98312a18f00cc13650c58ef613ea235c023006211aa238c06f08e1430e30d87238d3e1a7237cc7230df1107633d8683082d105620e867d08291de63a78778a0fb)) (q (ReplayFast.packedGroup 6 0xa410a83d1078205ec446832b0d0619ec20e81a308352306427857d108922960488095012637c474a81d31c7922361e8889f0833106445283c9111910661e183d311810f4610a83d1083223da35cc3730d7219da47bc8f7101e362e305883291ef1a0c3f5c091012a1faa44dc3390cc2226a477c0970126480a20cc215019e03341e8841911a70fbc44fc097012a444a3f5c31d05bd106601480cd02f61fac341867b033e1c6420c47eb8052234c8668091012648021e8c21507a21fac446481784ca0b823f5c6830122025444f884105be0b84186825307ea1d4c399906f04ca216a1e8c2150d06056c0488095067219841e8881706e61cfc3a087470eaa3d6c1fa830d057a0b7c40743d1819a033c1f2802902f6060c061809701221fac1e89143045e234c0cf91ff01263aca469c091012622d645988f687a322d41e847eb8cc20ce41bcc15b11a50856066802903063b040bd80cf042a463c1bc882b07a21fac1f788ef0d46369a3f5c0cd0052060c7608897231e05ec3f583d3124a448447747eb81221fac459822511dd22ce9028e4f03a2380a3f5c0910126390c6fa88ef03a6089474d43d19056225c330833902b6033c066809107ca22cc1e1921106e648141d987470e7d0de60668029030608548c780cf0122024c1e883e506f2205444681bd242e448445283c91c8637d40e98e9b219a3aca1bcc029019a05ec0c2818306f20f0c1e98eb724250de60ad8ecb037a198419c80970122021c04a80931c4a0ecc7218ead1bea1d243a5803f03a61d043cc92111d360de445687eb242a3e3417785130aee44846c585931182038c03b84df0b7a3fe2765c6610672025c04a8821102e144c1e183730e7e1f042f0860687a30334014817b07a23ad63548da7844a1762482cfb70fc923de9038e9a87a303340148183042a463c6d39217005203340c1918f219a0f440de890511ee024c04a8eab012237cc1dc83630cae099442782bb081a3aba482c661067206f40ad889b005203340c1918f07820f4c2b989050cde20b6351869a87a30f444164da7819a00a40c18215231e485c35380cd0052060c8c7817b02b60eac6d383c108320ee447b83d1037a02440498e991be6074c72048f7812620b447b887d037a04e47204da78cc20ce46d388d31059369e6d383d08d731ae43eb4da78cc20ce4469c1bd11370ecc7db87489127195c8c64215819a00a40bd815b019e04ac38c821507820fbc1f286a30bb2224c0a588d3113615f444848d3a43221f42be88649127224c014801b231a055a10ac029019a04ac0c18ec102b608546d38897116a0ee443a921907a62494890891b0afa234a6d3cda71d6a205244fc60b113d369e10a8029019a05ec0cf818302b6369c75ac1bd1d693ade89088c09d6b0334014817b033e1c640ce818501a200b40498eb71b1211f47cc8eb49b4f04ac6d388170772204c90c83d310764484416857d1039369e04880950786486478b8e1710260ef4161880e842b08544498684916b1c6401480cd02f6067c44b88b51055224e014801b0cae19540ab4215842a224a45ad1fd1165224e38c8029019a05ec0cf8893116a1a9441648b5a3fa1a9c35288b491271a9444d4215805203340bd8719033e08540a58da70ae6224a6d3c5c51b4d3b0604b80930a4616826d3cda70d4e48526d3d1fd07a315cc4104215812e1c6401480cd02f6067c0c1801b0126055c28d85a1042a216c43a881323fa06f443086a311160f4c2da8ec0842b0334014817b033a1c640cf812b030a056c2be8091012a224490c83c307a23adc1d78e131b4e08547654eb7812e024404a80931d323adc6f98eab1b1212bc07282c3006e01dc84687b8a433198419c834d20be0dca477c8ef0ae6246a90bc8930ae6226a90ac8ad0ae622d2909d2130ae622b41e18892a42722d41e1889aa423198419c83c31fa537ee0e981cd1bf5483e3d987e4a41b0eec49b520b8d06107a904c61b0c65481e72181d31be948160e681cf1bb5480e29185a2a4033acc70b81d11cd947f604891fd078647fe70b81cf1d9d47f604983c31d6547ee337869a8157015405551f982e647de28d8554849b09341278652a3eb023417386dca3e7138421385f308cd47c62d48834a3df023c26f8772a3db0bd40f9903ca3d717242e68dc684b708dc12d51e9828e0d8a8f3c5c70b814796331868ea3c704148f0c1f901bd477e279846ea3bb0bec16582410569476e0fc91c4a3b307e417e840707c9475e0268084a3ab33fc8e9c60b16011f7e3ef87cca3a31a842ea51cd80d64732790cf2108bd473e0c88dca9fab3f542c945898b121e4436351cd80de154a8e5c4f30d2d0dde08380f91bc50dbe1b7863906ed47262c7848ca38f015c0aa51c585fa0f928e1d0a309f1470686786cca1cb011c87251bf812a0c0c06f51bd8a5e1612371c4830a5e1b8c03b51bb821e04546e646e38dc604f28dcc75307ed1dae031876aa36f016c01a51b58d421a5a8d9c2e704720ae415651b183fa0c0c1f251af81f602aa8d6cfb30ea946a617e83ee92871ea43f34937863a107a487c26506b523f60a583a706b9239e2d5868491bf16ac29b48358a4616720acc1190389054e0ac801d02a5115e41a8942889f113c0108456906b20d48d488fd11ce14e428d88df0ad6243a473d1a911fa24dc2d7860911cd) (ReplayFast.packedGroup 6 0x486e23c8d72a42f224c0a7521580de01ac2be85650aa6244a3f0c4e505ee022c02087e0a42719343238556a4230bd48564ea183523a82903c73306a148162d7918ea12311dc7994e0583a642426fbcdf71d3a07447024df783a607346fb52018d3e1a128ffc0270032114a8fec65b0d19463624d86009d2b08dc74a516b87923fb28a9c42709194536069914ca1f3009c00c8454a1b70a7c3194d698cde3ae26adc733069535666ac8d6b1aae073c6b44d599ab2356c0e88d869ab3074c0e68d58a123027c87c813ca02b3c5c6d54fd38e6a41ea7e0c015000a454a7dbc5a911253e466b884731add3c5e23d84811e5d3bbe23d8f3a9dd701bc036806908f212146d14ecb9d9615742b888ce9d97235c2af89089d833b0476589090afe233a765c5690ada235a760c8030fee15943ff4eb980de01ac75bc51b0aad3ad6037806b00d236142a48dc09d5b063c6bd4ea9830e35ea752cea5031a064c7194ea59c9a062473e416984f61bbc0b44ea181a603141154e9b8eb21fa274bc6c30eda11ec22f800700ed3a561748f8e8d671acc13b4e7983d207ac7e94e69884611d422f4e6794c6159c5394e5f85ee09da727c4f721b61dfa725c021004e00b40198f5d0a75390e7c88f989c7f13cc7cc4e3d8d3e445a71ac4bd1c6310ac2514e2d8ce21a62708c2ed01ce40f2701c06303e21b726ffc0f9014d10e621c86529bf3066c0be4ded85de09ea6c7c58b037a3ff46c74de983de05a26c5c1e9022a07340c390909a47141c2ed49418d42175428d916b0aa1245e452874a91f706e41d948d391a623ec4ad813314b123ee09781391391234e4c38a1102622d42460c5df0a0a114a459c06b00d208940d748a58f32164a44bc5930f271e4c0ec48758a3621b6339865290b71aa47ce48518ce61552416c67107b620b2427c51d0b3a45048d5484d83f246fa425c49b099d21263398550908f0f341fb48459b423c1423b8f0690830de40488095063a099416e483f84ca0d8a1bcc3791077215c305893e902b1d241d948078b5a37fa1bcc08706f2201c40a88a31b1620ec48d85ab0c1a37fc48b483b8122025404981bd1d560b0c6f94827844a107a40ac379102a203c3f9c097012200b400d87f2902b0de440388150b5a203a40ac60b1251201e1bc88071b15203e3068916900f15cc1bc80870c16024c47d88a3113e24744a081bd0b6a3ae23f8c60f0d1d0de604383791092203c04880290036024c2b9884f0d520aac3f883b9107e201c0ab8139044a204e7268e41039e37623fcc5a5128d1fc642785ad0ff10de61bc87f10b062112245c7cf0e6641ea1bcc3791d6a23021bcc5af0557122c4234087842a0de404387eb05562102403c8070fe10aae1d587f10556201e2bd88488557228c42683a5107e0eac3f88093101e0aac09781bd1c5a057c42585812322213a3fcc097012200b400d848b0d0a211c32a87f388aa133a245c60910a112261dd88ee88230ccc097834c855700a400d82a987560e940a74087874a0eac1bc8215019a030c014801b029e021c2078403081608ac15482ab091238c441086550b561042244c0290036053c04881bd075e122c6ed82bb1cd10aae06680c30456102c201840f0052006c0a7809501260aac42d87f5025e348c71e81bd112e169420842ab8052006c0a78091012a024c15581bd1c22122c6ea82c50911122e41088a3100204bc43a448990da399c72b836b050a397a155cdf11cf23aa4756836b058a3a941428ea0855320543f780cd018608ac154856f104d0aa6890883b07a6204c15b809100360254015826d1066095c7018eea810f362c01483ab00360e940a782b7042a02440158093114a021c7188e351bd237b40c387f304da201c12b8dee810f0eac1d28087037a251c43a81bd0052006c0a782b7012200ac400812f04da247412b81359c92073c6e840878052006c0a788a505560aa410a80cf019a024404383af11a622ca043c0290036053c45280970122021c0498e31104216ac2d78e351bf237a46f691bb00c6078c0c388050ff21fcc10681350912228c40044898912122c80a4e3585760afc0e98e9705263a4a718c0910126373415d82bf1c7e0a4c71d4e118122025470881d11cc938963e78e098e6641ba701ce0905763bba6ffc0970122141426648a5812a22946ff81cf03a2392a6ffc8a5012202546ea81cd1bfd245e30588e49147025c04985a7114521b648b8e03080638d2410c82110da1fcc09c87fc90db04c4097886c90431fbc40981331041380e7168dcb039e38ba48bce31075e38b2481c66d1f810de61bc8839037a248c70185a50b4e24cc48180970126157490189169c070de441c81bd1246251e04b80930b3d23de39d878686f30de441c48ef8122025416f48a38a3a16821e8c091012a0b821bcc37907a20244014801b012a024c1d583a51016053c443812f1b9a38ec15f8e3c87a30244014801b012a024c1d58293074a202c0a78887025e373471f82bb1c790de642b8091012a23dc42b83bb0122025414982de842b085445183790cd625121bcc3d1042a033401481831072228c19c88ef06f2248a47bc31d05b922360de8eb2902f0ef440b43d1842a0f4445183c3117d0f4610a888d0d460f42446c0cd0052060c10a83c111460f4c8fd89468fd70eec3f543d191460f4c4a34215819a))) (q (q (ReplayFast.packedGroup 6 0xfac89d83e49aef179c24c86009aab08fc1404d3d859e246602a80a6922711fc258804301d2135c21189131cd21da481d875f0efe111c2ba84f6922711fc258804301d2158c2b4844722f613da486c04f0109241e115885b045123b62f18397a43a19da1b4c5f31cbd009e1b48027072e11f40358069025611e423a8d831afa37046c091cd1b0a1514489806b00d2034c01185771aaa241c2c78f611aed22ce2d7853c915f1c5413a489583c603c43b5487986ca46c2411c089011e383a1cbc02708fa0e5a40fc3c907ed0e5e0138549072e47348fc4397804e152440f802708ea11e403483971b760da42a4812b0aee355490f80d300d2241c6c78822872f0da40c580270a9204ac036806b1a7a080c47688790ba6174445991cd115e244c2bb88eb0a721924328890d07ee0f041cb869b112a0f3448c490d8eaa1f4433b865d121921e606b80c50a1a47e4902887891db01bc03588ec9a7b062c2a4812b00de01ac0348d3c9ad3102c342493581a6031411446e183e2017e2a68164804f1b841b4806b00de009c743818900d204ac0d991cd126a3cea013c6e106d201bc0138019053e36ac02f8197090a3c8c229806f1c0a38540718039094a35a435f80749ad3038c037806b1d0601b4780803900461b2c04f829903a23bc47588d99225645d41b58f1e80bf36ac1b486e101da37ac0c4805f1c0a39dc174904d0d8a1cbc6b44dc1804e0064050c4b71ed646ac228405f9bd60624076803900de017c73b904d0d7a1afc37486cb053202842428e288143009c00c80a1094a114a02fc0270032114c25b84a5031203b401c80750d7a1afc37486cb05323714174805f014301bc01280a111fe0adc15d8dc11f623bb202fc06f00be38ac71381f123dd37ae076803900de01ac24281971d2201d435f86cb1c0a37ac8ff84a501420b1414c8e7e9c0b031400c92209b8301bc0358e7f1df6043c8a24dab8dc20da414f806f1ce201bc036806b032e120c7468f13021e413435e86e900de01ac7468d351e9a3b0c0f6912e9ad3031400c8d689b3301bc01182e905ea45d478f4d8d898a18ba6b4d0d5062124d62a387fe8dc30da449a86e09acb074c072809e9ac319cc1cb46e18dc215dc40f4d3d835e23b62a987fe903f473448946e180d201bc09580d3004635543708f611b191b86034806f00d635fc0c5812b1aaa1b846b080c5003202a440f88ed037a241a476d205037a23b240fc823240a207a370c06900de01ac6bf810f229a36340f486e11a793556037806b2356154c4754d3d807e074409e46f78dca1bda69ac0d300460712694c03f01ca381249ac06900de01ac6bf85471b8124be6cb8d9b08e63662484c4731b051eee1b587ba91ff0b14050486f8d4a176a401ce37031a39423c3c5bf0f4a1bca2ebc7870e760d421b6c36d1b56120c797436d88fa11d46d4436986d247341b685ab11fe23ac2bb891286db0da41b680d7018a14342d7887886db0da440191cd1dd239d41b68ea10bae35a4037806b1d96120c2428f4b1d2214d42a388ea8baf0db48e680691d9611f423c854508ea23ac29a8dba86db008c00c85dd0b56427a1b4c80306d23ba473a836d10de473403484790a8a175c7608909035247022ebd1cd0bad21be0378069239a01ac6df8d7f0b8e151c48485d79aca175a1b6cee9239a01bc035847d090a3a440c885470ffe06a448985dd0afa24221b4c93508fa3554497806f00da0da47318d3506d90da66aa892f00de01ac1b48d2906da38e21b4ceeb1aaa24bc03783691cd634f41b6d2150c5d0da649a819105d224d4076880303e235548e6900d06da0da42a387ff0752244c7f5886e925f47344974d7181da0ba43b9876b0d7a000c03a492fa3f215942b5892e9aab24d440191cd00de01ac6aa847d1d0e151c8fc4d55926a3bac0378803239a0354069806d00d601a423e8f191d0e3c1c07681f10322151c174900d215a1ffc1b28f27036a08941f24935900647340378069126a36ac2a284751aaa36a249acd711006473449a8ec103523d3c2a291f89e9f01bc03580691e9d24d66b892150d4a17640d489350c5d485633e92150bb135c640191cd00de01ac0348d711ace153423a8d6f1aab35548fcc9090afa244a8f5c6a90d0a102c2ec4e7580de47ac23e8e74a3d701bc034921b1ae147062e48d9a9e9f35fc6cc85470b922422775c29f0c623ba60378eeb1aeb11f42428f389ad34734037806b00d236648f58d7f0a8e2422401cd6908fa200a6aac50523fd200e6b488031aaa35d2706c67323f123fe2b5855f11fd3716076806f00da3ba4706803b058a47043dc4d558d4a01bc79d8d55090612147a68f4f1b8a488c2ec4d69900635a46ba47df8fbe0fa2911c685242b06a4011801906ae053a775c06f00d23ae66d584791b593ad616290329b8f19846ded04f1f8935a603780691b5e370423c84751b8e36f46e286a51ad137160138019098214d42284d699d6a47342ec8d6583521ffc2c18912926b008c00c86570caa0552479cdc5095a359244cced708f63b4a43cd21510f224ba401d215125e200c43cc57711e5200e90a892f1aea160c2b588031212052c6b48eb910f224d433983e911321f3c3998fc49cef01bc0368eeb1e2939d62428e749aeb01bc6ba8e76a443130c0544d7588fa01a46ba521fa32243e290ec6b10f99) (ReplayFast.packedGroup 6 0x4cb64bf8583165d4cae99585770af6259a995cabd0b0625aa4e1c5770b06270a994d329157e160c4b653298ad615bc4b3532797be15ac5ff5325a64a15dc2b08c4aa64b32742b58c408a630d24298532393da15e46384e8f994a272c2b68c469d1b26d42af89d69afb3a3c6be847b1d194c863318cdaa63f032406383eca63b09f41c9531b95a2095c5a35319894e393a98bc42908d9400e1d29002a62b1aa44495313a5e60d6a988c3cd07e94c1e2898511181911162229306a61f0a1c1c9530d8a0a1aa41958632a61719943338bbea6133a6c3474fd58cca16e428a8fd50d194c1e2218c3a90a7182c42953058a26145465253038c162bc2980c60915994bfe3048b3ea5fb182456952fb8ac2334a97cc5b915c54bde225853ca0d71a9c8354ad58ace15cc56a52f58ace16044e752f384c209a401a52f18756400a963c673258d4bbe7de8fda91ef23dc29852d1a5a21cc2976c0c10f4216fa975c6650a2a16e47ea8690a5d30ccc33687b2a5cf178c3e052e58c6e164a971c5b50b6e273a970cfd7235b46b41a652df8e7a0dca96ed13908e105560288154a59b4b3461f856913554b3e9678c4d0ac626c296dc57f188d4b6606d850ca5af1a8c34e52d5824605fa969c5250ca54b467de8592a59f157c2bc89d0a59b15942bf89c2a597198c62852c98faa1ed42fb52c787463fc2962c3a112554b0e09989b49ac305cc6b052bfa57e4ac2960c5730aee15ec4d852bf8aea15e463252bd997215f462452bb979e15c45ce52b9866619841b852b78e323dd2959d2b318052dee32e8b7a9ecf3d9c59b8b6f0ae22d4a7b3d2b51ece15f459752b5966615dc5a752b38afa2f7a5d8cbb10aee2e62958c9e3136a15c44e55215804e1fda86ad2b321aa485495852b3a56e4ad495952b7993e32dc2b58c42a56b15842bb8c4ca56731942af8cd0a56332942b28c4697b3196c330865d17b14abe2b38b3096af2d5c5b485b316c12d5e2db85b516ad4ab61c686749e9316042b3857d13593b8e771856f0b063132771c9b10ad62742770cee11e9217347714ee18b92171c77052ab87821a6a5dcc5151771401e09e9007042d3f86287863d1fc14aa62dc91fca54f13cc2384fe19fc214f2952c2c724dd4a8e10481d6a49716d492552a18b7216d4668529f8b72333294ec56b19994a6e2d3851d0a6e46ac94cc42b252f0164229529582563f12949c51d0b4e14da64cc65b0cba3262948c05109a14a3e09591aaa51b083c42346b78d6e19da945c60f061a18ca944c60916754a1e2888cc8a50b083c91152838262262a8b7c5ad22dd4a062db868ca4ff0ccc33586b0955b30143058aaca4fb15cc521527b8266253a93cc32b1b1d49de28285daa1770cb485d5271a4e22b7293ac65d0ced49ce02980aea4e3095c937c333069510e621b8438a4db15cc57d526b840621ba934c053015149861999260a4cf139c8195265861a0b6a911c3cd2445498e32f8c14a4c3094c1a5525f89d213c43194fdf9fbe14c292ec56114c1496e1858632a4b318a434b4e759cea154a92bc20f040e27828e0c3bb238149560de8a44a4a70b343194eb1812e00d40a78eb0a223444451a5251a49e31842c189e0a49f15f42c089b2a49b036c1f6524b8b6e3312924c42b0a6d491e1cf838ca48b45042ec5243804e2382453c027114d49060de9164a47f07f41f5523d806200840aa523b86420b8a91cc667079a1a3a91bc5050d4a486a91ac6a30d2d48ce09c9228a4633f1c87b522f8b5a1a948b7522d87920fa47dd90f6a4571f3c1f45229a0f63fa67f483e8a44f45ec3f252258c9a191c2a84fc99f8a3f2434741cb83f6072a911c7351f8948863e78676a43f083c0ee521d8b6a16dc64e495f827204cc4af509f8aea427a90dc3210c6548562b3857d187d47fe90387cea3f3149c32945d78bae14c24a6c139026625328f6c05b08a9479e2da87dea3c719a43d951c1863a0b8a8bdc7d107d145461928d8ea29b016c1714959826604e44ac513b87924162897c5710ae631a2888c209134543d67da83509037009c40d50ed804e2322875c20f03ad43562b885730aba314a84fc5710aba26b2826c1f5045d3f0618f82e29f57196c3308b1890c7009c4314f678ae215cc59b4e4f81de393a384c0e50e1101f6077807c9d2f03bc74b4f4f8a46460a708c0891c213d3607a83149e4701948f64f1f89b2479a3e3c1f10f8d23fe02088fe909716a4425484f8b56213a43ac65510e9096e01d825a9e3303a487a4f1385fa478a780c6a10bb13bee07987d88fa703c43e94ef189c2124a3e5c1f30f95361626a8d849a7b03ec69e4d65807e3592776c6a724191fce2d687f29bf307dc6fc49418cde250247ec3b911f93bae1e68fd89dd303f40544ecb81f243aa3dcc0e30f713b0e1818faa9d830144876430186023d9a758c42b0a793a8622985369d0717cc3594e7f811602348b24e77860a037a73ac8490e3139c608b801d0062115490284529cd719441c94e63a01601da72fc0fd01590c4e15c83128d673f043594ded847637b2715c13912f615dc4c44e2992a6253c2bb895c9c4f16ac29c4e158cd2197c3328d049c1f2cd462281391489381611b82f504e937ae07b91509b8b012c08b819d02a137062d28dab8a3a16726ccc4291ed1363e35386329b0b1094253848c9b0707dc07c91109b03)) (q (ReplayFast.packedGroup 6 0x3e82a2fc119023a1672a2ec39b2251516e2828412a8b3074c6f9533f8c924cfa741c4e51d05515e0718078a8ab13ac23750779eb60f0c83b52e58b6a3d7c7de92e50d19514e2d7853ea8a31d043aa83cd07ee0fd4078872921ed3a6e74d8846a89f175408385d89c8b377c72981cf1c8937ce70081cd1be540be23a842304761394817544d83a23a62a25c93f10ae095c4435449807601daa23c70d0e593ab60cc8eaca88b00bc0a75443805a114aa20c037013950fe08a8164a87b093415a509da13a0c3aa1dc5490b09446608b9118a87300dc03b5435803a50d2a1bc33907651ab617686aca86b00c42295083806600c41a2842c82c7078ca19908302c550ce0c38dd8a863080c354942f8b561762793cf0706d63c9aa16c6db0bbd1d963b286d2846303fc0fb82309483292452185b5148143c607990f0a6d7047c9b54fa380963e8aa15d15d08c250a60078f8f802a3e3aa13c2e724cd441623c91048c33139c30c437580c601941ba542587760c7416d5423a05a0a92a10c3ab20d5455e24d9156a83f16942ce417f822e05faa0ec1730369506e0a58362a833016c1365417a69e00d40a0835ca82b19342ce520fa41e1a42a09c6510c961552a07d40f12e215cc4b5541195ba2be42ba8974a81f16042bd8ad88deb16fc0e086f50f3d50361e98bca8f7f1efc2fa540ba4be187430054098d0614e2a03c21b280b0f6420a53ff87724ffaa01c25320dd50061cc8fe2a7ff0e6489453fd87760c94353841aa7f7016c9b3505f97624af49598f670cce417a9fcc58f1d4d241633389051fb14fde11582290b5a103227cc0f509f1404e0fc9012a14f018485353f583e2151c5e153f389c639a29f8c4dd084e117a9f7c11103c2070288ec483095a4472371c2b5049e1802204c0390dc50ffe20483ff0d09439e0f890e6a7db108c23a852f088d4fae07e84e9097602a401084a2a7bb4f743a953e98c36180a6d5c5a71b554f9e0768078a7cb1a7c34d53e38cca241483853d391ae490c2b391cd27a54f8674d881e91f70ce447d53df8c060a9c8b253d9a7b2490a9eec74727a94f6e0de908aa7b3235c2b393d2a7af04e47e253d5866a0eca9e9c027119d4f462d78536a79f153478653cd80da01ac327864707254f2e19a86b091af009c46b53c98b4e1a12790c54d1e414f1e34f8e2ca78b0ce41e18370a7870a9c16d53c181520b8a9dfc3bd06764ef61ce835c8e3708dc38d8e049d2f135c74b4f4d85da3d329dcc1872771400e1dc900291ff039c47f53bb8b4a20d26fcc1171bf125062d58940a047018c8114e7983c239e2715c1311c5540be2f9902f06d14ee60f18bc2a76f120401e80769e43063474b847b1f261ef400980031e414ed62d585dea7671a842d285daa7630994171490f877a243a9d7c515275b06f42c953ab8d0617629d4c13920f54e9e1de8684a74b016422853a3867e0d729d0cfef1f6b3ed483d539f844e4e4a9cec12b1c4d45c68b88676a2e71a8434246218c4245ca9cdc29905c54e6617e925aa72f188c34e53958d42239a9c9c3df07ba037a9c8d1ad103d4e3e0b981b2a71b16d47ec538b8122025c267538982ee15529c3c17707254e169a591f8a70705ac1c953818c92192c094537f8c9e191c1c8537d84fa09429bdc6f50d7d385632d8e14a6f315dc2b08c54a57713a42864bb197624aea9bbc51d0a423d8295fd2a1257e33929afd35f1859035e06280d70a194b4e33992d2a6df187c9b78632a64f187c3014ea9a64e15842bb8be09d4b3a946c98ea91ad94dd622e8cdea6e718e43484f379e4a3cd43458f36a6cf025c9b3537187920eca436d34b0a4621b29b7c2fb05fe180a9b6c2fb05694b6606392d8a6d707ec0be4f1980863c629b4c1fb023e05ea9b3c42b00694d96215925f09452f0e087816497732ee45e152dfa57a2f641f48bb10f9a0ccc96f4437886e128a9b1c393071e07fc0be4bb1976215f49ac47358e6a0d2a2c6c7470f8216341d953218782466a70ace1526414d863339192a6bf0f0c5ed535d867621b21cac39507194c165c385b51711226644c8d92a50f4c149438caea6b7045444a505fa4de417c8c9535997262e642b98b9ca67b0f2499e4f4988524d3a771cf491dc54d5e1c981230ca54d5606480c707d547e633991f8a6a7181c30f82b4a6a32b0c2b98abca69f0cf419f8034a6970d049a550c180aa43029a6cac715f215c456e4af395f62bcc2d98aeaa6970d0c01a5349a69226ac2c08c42a69315ec2b989b08d271a343498663079230aa6b8c0651ae14cf61e98b8ca5b70e4c99e838ea57f16dc66449d9a43a2762958d2bf25624b6c65b533d860607fc1f5533b8ce6149c1a18652a57b4cf499d92bca68f05cc8c185530a4a3e629a2c69323ca33b42da8cf89fe319cc7f85343a0de2d529a0c8490ce64cfe328838ea5774aec5da52b3a5662fac604857118454ace95985770ae62f9299ecc71198615c467e533b8aee15cc63352e387921a3a966c3c90761276664f85b91951274697189d90b72274284fd09f25994ce633a8652a66f0f4c5c15335976e3d6c605455b82f2156a999cc1b0b6a308a998c11b023a194a985c65b26154cbe0fc83eaa44f41bc1e492309d1f38941f44b7b8cee0fa45bd4c9da44e47f24e7cc9d0ac215ec4e74c9d938a15bc64e4e8d9d1e3a342bc856318a5) (q (ReplayFast.packedGroup 6 0x3db60ff94e102f6007423c847d1bc63db46ab54e19bb20694a6fc47d1aad5366a6c8dcf219a537608f94db9b9a07b46f254d983ce3792a6bc2a31bb153560d28dd8a31346249ea534982b214e2960ce3d01bd4ac695893492582160c2be89c6a9a718245a453458d1e196c9a254cfa99e53464b9860d13794bf630592fca99f182c3048968a23b15ec2c08cb29be70c8488e48139be6204aa5bc7dd296d2ae61e48c26934f269c55c860b299b2f541e18c289573182c54dc3c907a62e2a4d3c9a715360f4c55c49a787920f0c553499b931a0f0c4d3498d931a266a73ecd93032239f2a65cead1d9d4d7e99e935ea9930f4c5c454c7981630942b98c2c9c5f06440cb81991c5d53166048a3702722ca2a61cafd28231824568540fa81e5042a60c95f139952fe2a7865293eb05c40d9496b92d652fc4fa813313dd52fe0978131151925ae4b5894902722582a5ec17910a152ee34f91faa97303d482054b789e6181c21a8f98a96b03c482054b383c615240b354b189ae173423c84fca95f139c3b954ad80a2055a749ce9305c152ae077848509fa428c03b54a988561152a53c01308bd4a0e2e89038931b0f244c6495f92be4a0c50b54a5820644d2a51c52f08ea26aaa50cbb70786302aa4dcbc107863052a45c60918794b2e33292ca9577182c3048abaa28f4bcc1af4f83841e3fba4a1c9431f0506be0db9147035d205e0488095102d3a4e00d802b1d25224e35388929d373a6c7755391914600a400d81509d270c841364e59812e024426642bf857e0aec72c4e4987a63aca722c335272104d609a8e3a9bfb37f474981d11c9137de6fb8e44a8ff033c066837907c951f62d285a0a8a3025c04a8606a76f073c10b53798ca2192c2a8530986420b72978c3bb22c5021e1cf8086a4a719f430d925327d14b7e3ee913309990d160198031068945be294859aa23f0b8407d80a8a23b0ef413282da866f0f24984881e825b0cdc096834ca11b0f249ee881e8f7342343dc504f81fe475a817c4950c013f9e3f583789ab71ebc6ad863b0be134fe07780ed1a7d3f2e330904f24dd38ae3b387889aa73f9c9f849bf8c1226fa4a5c609185d0c6e18d86551aa63f2c4a581391c51252e7e586571c56252a7e5c6570af604cc0988a149aa70c6c32a865729163f2c6a9932c9f97522c32a89530b0628f26a9c31b2916195432b88d3025e19544d5857d138e19546a986091371354e33c916e9aa318245a04d4d890612146a94d47988604e45214d418ece1d7269bc4c322a934ae2f1927e9a2f03bc9db4b958956393a18dc681205e0c6c39ac22525e10c6e8178735030a19fc32086790caa19145ca947f1f96345ca2880df063615542ec916f0aa205b40d181a1089e07149dd8f990ab200840548d1f1a56351c6a18d131a7200fc0e880ed2239345e33f86790a0617525cac65725be345c8178641172a447c69b4b958caa3aa468b902f172a0e8c1e48d40972b195475483c90e863504307829f0c8219e432a86990c661414a2a844f1a6e2e5468a8c52972b354429785771a9a0f4c5ca4d518caa345461f4d378caa337c9bc8ca69a2f40bc33c86551a2e0e8c6a8947d01ba0c6c1818307061611bc3198d311a963514282844f1a6d51f6a28867f0cf217543148d809aa319148c14d17a05e5144a3c8d511a2d51e606783e4a8a319fc33c938f843a17626a8c02728fe233a68bd02f0e6a19fc32086790baa140c06f830b0d2e0f9a68acd171aa2350c23e82a31a29345e23a84831a8a0a8c68b52df96be1954a3e502f8c82195432290d5205e15528c9c66122e1417e0d782a3036140be32a90d50c8219e432b864502b605cc8178e3d2326154427584f30c660c841958d3320bd464e32a90d502e62ec432b8f6702b61a0495e92df07820f34a1092b2a05f195486a81711f9651fc39a80df0c3e40bc3ee86430c0140be32a90d50c8219142a84d379a6e40bc6a14fcb8c82191401680d11f32155c0b982148e6b1cd433f8679120b142ca3c47358d02526c19680830256195486a92b3271e2ec4482820301f20f0c32b86551ece0ccc34083f70e6a1d5412987d105c63f2c699c6570caa3d9c9a682571a5b32ec8978cf4920b195c32a8f670256020c86a938f17620ccc340949b256606dc0d7815b293a4af498f8667079a464c69689050e7e0a3c2e4874725be33e46998cf50c1609c4a2854978aee525aa4fccb7027229daa4ec61b0c8219e434b5491a922311aa4dc22125e14e3e1d1938ea93331848978c44a92f15f4659549593562cbc0978a3ca927013c85554918272291aa47c609187552364c4825713cd522e32a865716a6272c0978a5aa913296c0998a14a90f182464b54858c122ea2a41c609149d52063048b46a8ff1904322806b00de155aa3ecca50272299aa3dc44f1a2951e611185dea7db011c9f646ad81ea1ab2a3bc3c31eb60fd4a3ac2a724c951ce32a838f072607fc9ab887502f951c635183bb07b6458a874c01f21d151be0769096a0b306f482c546d81fe08aaa35c12b231d4e169c28034a8d3148c21b502587e60bac812509da13a425aa33d40707b638b420a82210c41519628d919ca79319549e45007821e078c80354638b4a3d8288cc51b231e14dc02c9118a8c346442d5945980b214daa26c3d306720ec26f9d459289a37ca7d0c2c501ce) (ReplayFast.packedGroup 6 0x37842c78427092507ae1918619023e373404580bf03d6058c6e980650062048409187cb0dbe1de468e8de5189a37842c783af1baa17f43298493084e377c2a792a6989b37342ff87d9875e37523e5cd1d1bca138c26f8ddf1bc24a9c2fd94be8c33008c014800b01c21ef406f84ed1bc50c8e08f8dcd02c6374c01180290016379c19180e10f7a037c6f184eb09d2377c6f28de10b1e15148f995290f950c8e6f3811f1b9a07ac0b18dd300ca022c05f8323018240f43d0903b0c3215043ec8ddf0be63e3c23347d98a82047c6e681eb006237943458f1f2266378a30cc11f1b9a022c05f81eb02c6374c03283230dba1e8c0188de50c3217cc2368dde8c331a2c05f86188647139c6f24163a9f200bc14040bf85ca00bc05f8281017e0a246eb82eb29e902fe6e982e91bae002c01482e502c6543c6ab82f51bb6008c7898dcf01be31346f182ef1baa0bdc6f380bf016a00c40178d1d1f6217f419183e522fa0d0c8fc87d91bca048c9538dcb1e42377a0b1c0231ba631346f182ef1baa0ba46eb82f51bb60bdc6f380b505ca04340058d1d1bca398c1f7901307d60d941a18dcf07e210042fe85cb26ae0e2c0b18dca9cc70bdc3128de6989b0bdc6f3800b09da42d23ecc6950bfa194a3e9c6970c8e1802378c1f329b20e046ed41dfa14653ea0b4c5c709b252aa05dc1e71ef1017e075819900ed002ea95800b0de212146f1400b8de2378ca8b86f11bc61ef40ef87d31b9e002c6ed81ff03fa372c8dd8de5031e151c0b286f30f061f62005c6f11bc61ef402f800b1aae02ec3e98dcf29c6374c03281df05ea03043868de50b9605a4a96821882d30fcca7e40bb8de2378c3de94e31ba6022c05d8dcd03f607f46e58ddb1bca151c0b4400b8fa6373c3788de30f7a538c6e98c4d011600040058dcd03f607f46e58ddb031a398c8a24c4d8fa6373c3788de30f7a017ca718dd303be42cc6f282f51bb654ec84c86c70f063bea3e9c6f11bc61ef402f94e31ba6077ca6b81f503f2355c6e68ddb01160bd485947bd81de54aa02fd52b00be538c6e982f504e6376ca9d900b2a41017e02f8ddf01b61ef43e4cf711bb91ef601e95388f7711cc881405f8de2378c02f8dcb03ee373c6f285cb0bba54b423c8545136205c4626405f8de2378c26b94e31ba6152402f8dcf29ae07d40fc8d571b9a376c07787c880bf1bc46f180f300be1bcc3c194b080bf063ca718dd32966017ca9b46f1aa56538c6e9806503be1bc46ed81f903fe07f4a9d8dcf1b9637348dd8de501d6022c3e98ddf0f7640647c987bd1bb2150414f8d991bae3774174803d203940663788ddb1bca54ec0fe81f91b9e03ac3e98ddf0f76373404594e31ba601940ef86c3212e374480c80c08f77139c26f8de70f76378280cd4e31ba60ba4a9e47d38de2376c0fe8dcd011607e46e780eb1bca07fc6e591bb2a76538c6e981df09c615343708d711f26375c36190972a811bc6378951a8f7710c471f46f18de2372c0fb8dcf01d607ec6e6808b1bca538c6e982f500ca077c31487d31bce52bc39346f1aa4e538c6e9836b05ea1bc480c8dcf01d61eec895953eaa830a546e846f18de24004a718dd306d6077c9088e0501da54fe6e8953d852a375a805d00b213154ee0fc81ff1b9e06346e55539aa4e538c6e9806503be40740458dcd03f607f48568ddaaa6f0dac6ed5535a39e355aa99c0ed2a5554c67ac8dd480bf077c0ff81fd1b9646ec02f8de4aa5f0bb418a501983ee07d46e590191b9954860fc81ff03fa373ca908dcaa9eb53d46ed552daa4e54aea6b8d56aa531e843b65527a39e06640fb8dceaa4b16ac29e55238a9a1192a90d0351b990a261448dd8aa3f07fc0c1551d820a42fa145c28b0829546e6eb829f1bb109ee1858e3f09e600b406f416983de018c1b58169207a416c38b801104f505a6005800d02d154660848de32a2f13646f25515830a0634a89c17b1b9543462a08dcf0b9a379426c81e70b81427617382b921a24272a82c5410a9a5412a73d4e71aad3de626c8f78aa23066484c5115a22a376214bc2971ba1543e034810101bd3c8e6f285451bca53843b381af030a038422f800f000e376403b8383070241746e98f231bb540260f282eb0ee506be0d7900929ab068c6ec50b585d20bbc6eb90b51ba906be0d094d5035e378aa86d1391ed153560b984d709aa377c2348de0a01305cc2698d1d036e0e1c1be81af1bc6135ca7b41af82e605ac0b79009020606ba804c17302de01ac0c2836509a63474a6a8d57036e0e0c1c3837d1ba653dc05b80bf09a611f426e84e51bc2379c04b80df060a375411d827520124262a85c4311ed154066ec83831ba546de21691b6a29f08dc17484d700ce03d42788de51bc2023c8a78dcf03ce40f481d84792a15453e04784d700ce11e4a80876f2076400481e827503e207b41b28dcb229e3732a73c4791bae03d401d80790d7a1d9ca738de709e237946f0950b8a8a4fc2a84c0ff06ee355ca83c479007653faa82c1831b95540e2718de4aa034fc42a28de4a9ff03bc03c54fd9bae0a746ec54fb81ea13f2a7cc3831bb153de96e8ddea9eb0dfc6ec54f39baa46c46e654f1a9da53aaa77c01506d153b607a82f708f63a0aa75cd57052f0a5c6ec50ad9b96473c85654e9a9b23762a73cdd705da03d423d8e8329cb374ca71c28f1bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x1e940918de31e3e379230bd51b29c6374c174953329ae355c03085a3052e377c2778de1011e1b7c3d28de50246378c2798de70d163c7a2fec1231bc6168c14b8ddf2a36538c6e982e929ae355ca998061001602348fa903d0f4641742108ddd085238fc7cc8de701ba1ab430b83f1079243746ed4421807a1204a7f41238c520a5c6ef84eb00de535c6ab951b29c6374ca99800b02461b748df8dd51ee6377401e84210eee417438b80750bfa3fea210c2971bbe13ac7cc84210c3237846f3800b024602fc778858b1bca07b47b08dcc8247546ca718dd305d254cc30c8de1011e535c6ab85a3052e377c27582fb02451b766ed81f31bc9186614b87dd1bbd168e6f284d909ce168c6f145fd86ca02fc005818502ba544a2e1c5f30b450a5ea6b8d5708fa0a5c6f1951b29c6374c17494d71aae54cc74185a38c52379a14bc4592a36538c6e982e929ae355ca99800b29da0a5c23d84d71bce168c6ea8095060a037c0358dcb0b861fb40308773207a429c36c86bd0e2e001484c815f04e9170e0f785fd1bb5168ea718dd329ae355ca8d94ed1bce116414b85a31bb60c2c2e185fd1b96448c04994da8bfb0c2c00581e91b9a024c69a80de8b87538c6e9823b011a135ca6b8d5708f6546c174953300c202fc0058773207a1b6435e87170a82426413a818502be170a2d1d4e31ba608ec04684d729ae355c23d951b05d254cc03080bf0016168c3b9903d0db21af438b8541213209d40c2836b0b8705f46e545a389ae535c6ab847b2a36538c6e982e92a6602fc00581ef1b96168c13a871d202e1af49f39099000e06140be8541226d168e0f78dcb06ca53a2249cdd90de207c46e5446b88f653fa1c1d5151b9d0dfe38886c4862707146e642979bbe374c14b8dd10626379ca76952a852f0ba403387bd09a602fc00594f11bce13c46f08de5011e109c23c837f0dba1dcc81e90010d7a40ec22f950506ca0a5ca75437f817e002c0f88dcb29ae15146ab93f10ede1dc480086c721320a5c0c2846a86270c348a794e685e30e8c20a41e5850a3744362872f017e0dfc6ed83131b960e0c3db82f103ca373a189c6bd06fe376c1428dd10d8a1cbc37480cb1a3a07bc1788365070a0dec0b385410a9253da178c0e101920bc47ac95171baa0ddc1898dce86ff03241428dd101c2002c1bf8f59213a3752248c2e92a6602fc005905d0e2e42641918185239e11ae1b2817a88c354cc27e438b8fba378217fcdcb03de42b217dc47d0906377c7b98ddc85e301847ac8d551baa374404682f10076407214ed1751b9907ae0f391ee821b48446e940bf8716377ca8180bf1bc903061838280817f53942488dd70716377c14e8de70be604340608dcb001602fc230836508d504361c58ddf0182372c08682fb05fa37546ed836b03d6439a05fc38b1bbe0a746f385f30182372c0f8854d017e119a14ec4911bae03046e581f10716377c2a680bf021a002c17f861909261dac82d829d030a0dac6e78ddb080e44fa14ec4911bae0bfc30c80c11b9607c41c58ddf0a9a02fc086876b031a50cc14e8d56892354aca9980c11b9607c41c58ddf0a9a02fc23385f31bce1244249c08d011e37542ff8de0892303046e580bf03e20e2c6ef854d021a473c3b54467a2ba50a4233446b86d644546ed44618716377c0608dcb021a008c014800b01c21ef406f8de309d237943e38de0871700c47cc80c11b9602fc08684d309de13ac6f28de11bc607c404787bd071609e43b5438b8182372c2a38de4852f0a5c03c4323a7ce0a5e002827484f3535ca9a41eb8dde37b20dfc2891ba5058e1b582748183047c6e680c102c6379c18583050fb2376a0b1c11f1b9a03040b18dd705fa376c17d87d882c706fc0b18dde837f06fc6e994d71aae018408f8dcd01820c1c6ed953329ba032404580bf0016139436e872f03d60fc41f98dcf217237620f5d5332a5d06fea9994dd0182037408f8dcd011600c46f284e7037e355c0f58f991bbd07aea9985f31d2a0a5a0dfd4dd00ca047c6e6808b017e40f481d86dd2002002c0b18ddf0be60da413c8015000a0d94233901d0a8206140c04163818203742354123a14e00f43e440c1864603042358dde818303046f380290046002c19180df01c207ac6ed81631ba6047c6e680bf0be613940918dcf03c21242091c0e129ae0ddc23c8e831aad0306014802300160c8c06f80e103d6376c0b18dd300ca047c6e6808b0246048405f80311a3a03042498de107161f2c32985fd07de37541b281771ff61c5438b8775207a06fc230438b801607ac1c58dda892717ec1c586528923022c13c942b06ca3db2060c0290046002c19180df01c207ac6ed81631ba6019408f8dcd0116048c09080bf0062347434386950ca637940f685fb1bc2137c2c780c10dbe1e843bc85c30a82118624992a7084e377a1c0c3811bb10e2e34a838b07dd0c8e19181631ba6047c6e681230f7a18646f18de709d613a46ef8de50b4637842f9858f29ae355c23e8c5a864707ac6ed83231bb20e04a6c432389a6058c6e98065023e373404580bf0dba40f436f900120761de41918de7092213bc2748ddf1bc617cca7784d308f21182248c11f1b9a058c6e98de109a6022c05f80650dbe1de4248858f1bc912462698031003a124c2488425094a114c6ee432389a613cc2788ddf1bca) (ReplayFast.packedGroup 6 0x181c17084f11c690e0695f8cfc86fb00cc15a83051aed0dee24d911286ef1a7c30d849b0fa50c8e3528f62862b1a94473431384ce48ea17fc61f22010bee22688b285eb0ee48cf429d87724ffc02b9400852f0cec1ce814706bd0a4e19d839d12550a2615383b0850b19f4341938e84f30cec1ce8ff084d7197432d826b19dd09de1de826528b909d61dc833b27fe0e6483a841684d71974671865d0cbe331c4a08cad0aee316a11fc0310042053a0f9c1f314aa04bc5a641f3826204cc50641ef83de38cc0cb8d7a83df06440c58d6c83cb1924328839083831a84896890501bd06fe7568e7c835f16a40b1c657274d048e372813c821b1be40e040bf8c162bea05ec49b0c0d02e6135814d06c101f63278647071d01ce26c81f30ee500ee18591e0802b26341e9899a8023074c812400789b203a4255858f03821bec80d87790d9e1234003809e801b03cc893400b87725002002c4bd0155000ea728dd900060ba414f8dd68007168c03e8003002a372c0f48dcd001602fc8ba4003801600146e98011002a372c00680e129ae355c030901d000600ec8118dd106ca06fa008c0bf01160a72002c01529ae355c8e7800d01c200446eb807307e21b0400680e129ae355c03a80b900020012039c00b002a372c039800503e2379205cc00d002a372c0f18dcf06ee0384a6b8d57090a4262002c0111bae00546e5800d01c2032ca6b8d5700c21dcc81e901d1ae21af438b80050a82426413b845d08de377a039c0151b96003407094d71aae023404580b91baa373443c900c8023002c00a8dcb001a0384a6b8d57020a373c0f1900d1bb20d942008011011a022ca794011802a372c00681051b9e078c0848de301c2535c6ab80610ee61af40d7400b802a372c00680e129ae355c6ed81ef0022375c0828dcf031a002c0864011801a0384a6b8d5700c200546e58ddb03de048c81e87170dda1dcc35e80bd019609d46ee800b1ba60dac908832302c60794039801108d637a46ef854121bd002e05e94d71aae002c01d8dd1037f08fc00680c90501002e05e80151b96376c0f794d71aae018400680e102461dcc35e82751bba02fc005901d2a2a373c6ec8285037e374213ad4d71aae00f400680e129ae355c05f800b084201d41bb8382824700546ed800d01c2535c6ab812305fe374a091c0bd011a54c205ecddb017a048c6e941bf801a032c0df41238246022c6e680bf00160712091c365002a372c0f7800d01c2535c6ab80610ee640f435e86ed03ca048c2108ddc83cb00546e5800d29ae355c05f800b06ee373c81a8312824700546e581ef29ae355c030800d01c21dcc35e80cb018a030c05f8d1d09ea0a240858dd906f60e140918dd1037f54247b88dde824708fc8db40bd802a372c6ed81ef001a0384a6b8d57242201f613c8015801a535c6ab8015020a373c0cc800d002a0ca40df8dd303ca405c03e83651ff637543ce800d002a04146e781091bc6048c2a080e129ae355c8ee8dd122563814a8c80bd1bb64d543438de503d7172c2e041bfa9f201f600a81bf001602fc0bd81e50f3a003400a81051b9e04246f181230a82038406494d71aae06dc6f281e71e3e1a1c1d5829307da01f46e88ddb079e0f3489541e58d7a003400a81051b9e04246f180e129ae355c0d7c4852a210056a6b8d571bae379400a86bd0ef606bc6f184d9090a171c23041af801a0384a6b8d57020e373c0cc82fb21310056a6b8d57035e121400a8de2835f3794a6b8d571bae06bc6e9800d01c212443bf80151bc6136485e4015802a377c6f28dd7035e374c17494d71aae00340708061020e373c0f5838a802b375c0d78dd305d2048c2a081e50d7a1d9c80b829704ea170c13b801508c509d6091854103ca1af43b382971bae06bc6e982e929ae003480b80bf1bc6042c26b845f002a09d41b290cd1bb10a5ea6b94de83cb535c6ab800d01c202fc00581e502f60614a70909883cb375c0d78dd3024615041b28de505d2535c6ab800d09c607940f38dcf06ee11e42358323000e44dc38e41e5801a0384a6b8d5700c2119c2e18de308f607920d7c0bf001606bca7c817a83cb1b64000846a835f06146eb800d01c2535c6ab8dd9050a37440f29096824702fc00581832a02048c6ef80bf0016060c0be8185001a0384a6b8d57035e170c6f1847b21323c8c35e41af852e375c17494d71aae048c6ef80bf0016060c0be81af001a0384a7086b2852f02fc0058183052e0e046ed4297801a02fc005818302fa06141b280e129ae355c14b8dd305ea44acaa04297817e002ca7c8182824702fc005818302fa003406594d71a3a048c1bb8296824702fc005818302fa003406594d71a3a048c6eb8105052f06dc1c3837d25b9048ea6b84f5017e002c0be800d061a5354085400d801a124c6f2400d8246378c2d182971bbe01bca8d94e31ba60ba4a6b8d572a6602fc00585fd1baa025418a8ddd007a120421090a70d7a1b14047800d202e1e743978de108d209d42778365237e037c6ed830506d6379c6ec8dcb1e9a43341e690d0862b0a5c6ef8429052e377c7cc82971bbe11b4a6b8d5700c2546ca9994e31ba60ba414b8ddf09de37846f291ef0e4e0c541f885fd1baa002c2a086171bb61864343917c8c331504a8d94e31ba60ba4a9994d71aae01842d182971bbe13bc6f0808f0dbe)) (q (ReplayFast.packedGroup 6 0xf0c8c945258a4a05cc33e8683077605e481245258ce614942a94d67831e359a85ec09105b942e69cc83ea8a4b1a0c33e85d50aaa149489950b38d0619f427585d4a15706f4657813916cd425e1fb907fa0fe0fa280dc2a7203541d65b38fef1429257e4af94c114ba04bc5aa4e4982a637b40a74e41840e38bc6b54da7806200840ab4cad82ee04a2460c019004601a484b470187761c0465688c1066a19f43408683077a3e3c8c8812b20a225046f6834d0e62415c7208a37183622fc6d34e41869a1cec3eb87390e060fa451c8c1d22ee3fba6d3cc2d117606f49ea933d115b4cec43a814f115a4d2a5f4d27517d1230646087009af709ac7f54cad877a0eec5018f8f164606f433e86810e02250459591911bda23046bd814f02324cec1d683e71c922c1a460d051232237b41de86830cfa10bc6568fa5118132b632391f6915b10a4a32470187761c047c78c01145e06f41de8b1f0d0619f42ec944f0baa30245ef858313420a147fe88ad0aa605cc38c81a320ea3acc7209121266e32b2456c3bb0e02302433e86830baa513c2ec91cd1f1e30041de8b1f145e2f7c2c189a1037a22b42758da718164d1c99b8f5317051c061dd83bd1f1e42cc341867d0bb2080c85590b9165253147f787011f664ea285cc577163642de0de8fc982723f22859d0b3183542d62c18bdea15b06f485650b38aee2f8a855d0ab146d42b6968907a922f06f42898916a15715dc5154917922e50da378c1bd0de10c1e0f283071b75429e58c8a2902722eda84fc05b2155427633e86830ba9425e0ab81b2a0eb05cc10a9061212a0f9a82dc25f04ce00d2809c0f1061e511c10c49c5a02628e41e98a1883e707cc4e281391305414628d88dea06b3ed40eb5025a89e42da6dcc69b23a236e47805023a0465224098812f16a5408e4e5895d027226227b6cf6d232140768348b06a02f3ecc80b4d618492358280dc30d05b940661e4937326e1405ea62907b165140561e19436a0270f241e18a28a01b083c40f500b992215cc63c500196d628441078b269fe71a0c41a4fc99f6a338a7bcc1391f9120d62918f7910693f769dc80f105d240da7e8c1cd103d3f261078e4495372a6ca664fa3a1d6459c7a44f8f8a461a0c41a859b22921f742a94f798cde45242aa4f6da48a4eea7a6c1b90b393d2e30d90649e930f249ea4f3987a63f22367c6cf0b41049609281c89e470f4c8384bc18cc2196c5e0466da61619b45ed4f21a57e33c26ecc143029200d20f0c1e11bb135ee2d58d7a9b73041c6dc4f1f89c6548a789c0f329613bc63329280892f125c8b744f989b613e275ac4dd22a50e2e321838a9aab1aa46aa44638d4e118a3ddc4d70f7502e61de80b89d5b16bc97b4e95819a51e2746c19d1f453a0e1cf9470848b0914a0c4e7d81c650e273bc03728ad08c60d082309cd7062c9fa4e638a8a4fca71ec1cd27dd38d61d094069c2b1a1c70a4e338b4e45e2702c66f1c7937b628d94609bd303f469b4693a3fa1a4a6f3c34326ad23b632e88ec9bcb195c9ae49c393863a325e1c429086614f23c3c7871785378e2348d9909993786300860709e639da6efc0f922a9377607c80a89bb7015c7ee4dd981ca4eda6ebc14f02a6016494941e983d250fa6eac21b0829374e15d94409b7f039c75a4dbb8c9239aa6dbcdb708fa11e423a8dba9b6f36dc241847f1b7d36de7a584851b6d374680a8f388717191c327838a9b9f052c8c7415f82be0f4c19c93e29b9b083c74d49038672240a6e5c207103d36e6276803a9b4f448401d90949af738346b8d1910a36266e4cd88de9adb347428286a5043a088c31086970e4618cc33891c49aaf01546ff4d558b56369a18ac655062934d62d285d89a3b1a942d6927699df0eec353916299c704e40eb4cc799e206f45414395872a05ea656cc0b027228e2312c0df0c4a049c33d87d2824f049c2cf4c9f84ca0ef41b182e31d82058a62dc49b0b3614ac0a8805900a2212a4e1cc5b0ad6270a62dcc5b0ade15ec61f4c5b935615844d649c7a13e4b3c62189c70ada327a38fc08d0e3d31361d1839b02a5266e2ea92b70bb10d161a29138869f0cd41a7498d9d923a040c68da0926f03041524905837a081c1e18fef22ce50da459c1bd286d21e62dc93ac8fdb3f441b847d9878250da3e5c2210ef10a261e082888f930ce43e047c78a46461a298c7850a621f023b2c5c907ed010e02184470eca027a31ac5e10c6a1fc430140bd817a19348ab47bd879241c23dbcc7118ce159c62a47a1a196181a3bcc329083d1dde0f182168edf06548784727832a4392099c12f026628ba38ec5e30cd218fa38bc51d23091c5608293f68e234e4ca5d46fb8d520eb237cc65d20a11bc67f686ef8fc61b763a387951fe51b660378f488d9f166c0e446c19b7612ac6dc46b3803e00bc0a846ad819244f2345c05921f5187e07c80ac8c33138c2e4854508be38ac2c24617a1ae1a6a05bc7690d7e117c05b80768bfb0f0c1e98bec8b8713a425145c189be17242df4409822210222d1c4df2391124e06180cd045d124613e8ff085170a2c923446f8bba13ac2a9446b8d4a0ef41d38225126d119e1d485ab029614e4328851f0a42451a231c3bb279111860288ee8880304641f6c1f51ec10f3e07c839d80a202a21c5d13908d90e1e1e48b84870b18343048aee8707) (ReplayFast.packedGroup 6 0x16d434992e50fc61f943d687470f821b743d585f120d2146428b85f704b21c6a5a6c1bd216e4ea42e492ef0e61226e29683f9022a04dc7c783bd077619f451b81bd10fa4f541e08b4d0ce6226a5a6c3bb022a0fe451b81bd0a5a0ef443e93d5078204dc7c7867d267a531c337889b91363f6c80b87969413083c501c1bd041924ae0de9014920b2c8c0de8a02915b068c11647a79d3a11f46c343f9822a0ef433e8f8f026e0eec5948a1516de083c5b381bd115a2d9c5b789050dba1d4c3d387e307f2173c18684f50c66183c30d934516f924161e083c929762df2456c3bd077604dc33e81151f1e2d9c5b785b516fa19bc34d83c1142a2ca410791b9077a28540de87470f2a0ecc1da863d054e165c243911291374ccc34d8c2c90fb1d2c381879919c617247ed485d9f6a3e0a3abcfc51f8e4052380d3d51e9243ac1e0869b19f90dfe8c78cb6841b0f0c3a29014827b19bc21491cb1f31045608a820d066a04f409b8f8f0cfa41ec398905706fe15f49148feb0cb2197413581bd07660f0434d8cfa86ff083409e8335026e0dfc7f5865d14e90dfe2be8115841a04f47c78541077a1a0c34082b706fe1d5c08a885d0e0241ec3998753143621f47eb8e0d129d21f640d83c1103a146c2c0918f0a6e226c4a74701a0f61ccc3a987390e0619f47e7900d1f060f045cb870118bd2176106813d0eae41ec39c870306fe3e3c2b9885d1f06310242ec37f0ae628f23abc20d027a0eec83d873b0fae2fa22c6cb8b0c122e021bfc20d027a04dc83d873b0fae49d4631425b91fe40ac81042498a36463ca328dd9085214da106c3bd026e3d9c49581371f1e0ef41068b63037a0eec59289050d061a0428d918f0a6e092412d87cf24ea2db212dc747286e460c589424990fa235c1e083c311362c4a106c90512563e3c1de83bb041a2c8c10782491c1a409458842499f1e0ef4106813714110836482892b026e3e3c1de83bb027a19f42c6820f041a15cc58f420d8cfa0eec1de813d026e24ac4828f8f0b1a1724107886110ba08340de81850d061a0415b851b231e050c29b81c90eae0f0444d8b0707a62cac33790831bb2376c12488ad0aae44647468ea31d4e36242be825b06fe5122456c51b0cde1a0c29b83c10cfa436434c489b8292146c3399465115a10a43278d611bb11d5e28d8683120a14dc8c7814907760ef4430885d125606f434086f1165619bc3ab855708523764124889b160e4d2c963489b925606f43309063286d1d5e0ad817311362c1a2c6cfef0e061d5c2b9858d0afa2c6a2c6d00d07ee0f041e1858d1c1a47ec58c458d961a1c042c64905925604dc7c783bd077604f433e8905130626144bc81bd041e43ac3818757201a0fdc4c58a1d878247ea482c92b026e3e3c1de83bb027a19f42c08b2516c6081c4828fef16261c0c339875707ee207c1e0869b16e124ae09b83bd141e15f4502437183f247ea09ec371026e0ef409e8f66824b04947fe81fd125528265b18573169916365aa83c90b1a1bc248bd34b006a17a443a47518036510a09ec371077604dc09e92b28e7f0f2484b472d8ea64aac7eb470f94f215cc52e413d8d0604ac387918f027a04dc7c78bb102e61cb46a385771952295c0de873f0ea21caa39fc6830256463c09b813d176219cc1e083c90e7e4af23a8c203074606c239fc67d0d351cb609e81370d0604ac8c78bb10ce63e3c33e85730afa28f4620820f037a423495e92ab0e574f741fb470f825604dc341918f25611c06339869a8dcb0f04a5d413d826e0eec09e812b0d06463c95946178b6a1bc21b8c68328d5097630d92531ed6180209ec3c3025604dc2a083bd0d060adc8c79193067219841e183710e8e50dc73c81111eb61ccc0ca81cd04ba0dcc3a0875507ea03c417383110e561cb4372870d042e15cc504813d008a49ba12ec1cd032a0444046873300c64ee46c586eb200a1c3c8728f6724de011411c825d0d5e04f42f685170a610dc61e183390cc21cfc3a9837106e60fdc7ee83f48b1b2d3c2da8b4c8a4b06f4834917b0e9104de7c783bd07760adc3808525143a331c8538136850b13c42514137825646441e1867d0d06185c1f39023050a3ff42c68b7d16ce28544418b530cce04dc0de89170a5e41a42de85bb1d761d343a385d50bb23dac6f487e90ea6080c75f8df525c60fe425780e705da3ffa2c6c58d198604e4541458d87860ce43339177103e423474d87530ea242ac3a38f5f14de3d6c2c682a70c69331e50e870107860ce433e86830776149430b8f8f0a820ef486b9075069a1cc43998f5f0e7a415c3a98f5b286e39fc66386671c8a4b8c7759361210a139c179818f26b541d65be8b67142a06f4834874b0e0645dc83a50d7943a1c04853c67d0d062ebe1e18bae822b19841e1833924320d3439887330e7a415c3a992b9286e0fdc1fa82e91cf204540c780f1206e05925d7c5d90406464a50ec5250e023e3c1de83bb0cfa1a0c30b90a70cfa1a0c2ec820321ae04ac8c890dd175e289c50e857714352ebe09c8baf21bf06f484650dd8256464458b8b0d0aee2c2286bc3c91c8a2c445008b17037a3fbc32d86fd1ebe3ef482b868f0766468c307863d054e165c24386048c2f19bc30b50a7979228a458c90a721a306f483d87390e0645dc0eb46178d363c040fc8616a14f04ac8c890a6a04b))) (q (q (ReplayFast.packedGroup 6 0x210610185de8fff14142d691d08a870cd447643978a8630bc6198c3b186e144c61c839717221fee33887f78d3e45a23e5c2a722250e5e32e85e306720e5a360d151074a327a2a1c6090a85189632393e48a87311430d8c69225e15846309095189d14ae1e083b2888b192488b843686d70eec20f42a9988e111463442738b4a1934323859b0bf646d2109c0192195035e00c931280df127c312406d84e6084a035c3ab082901a62d4849b230e167c29581c4804f112c9e84025822e05f2011c6c11abd0066013832b2486150c011801900d600940a791cd0fee4f62012c06b0a8601bc013806d00d20064012836b05520a943fd826d0776035a1b5c841004d01ae2a188a700d623048e6836a8a8701bc2a1802707720e94354841f0cae3dda2a1c027077201bc2a180d7804e223c06b4543804e0e942a187cb11ae15f4431406f80de4f4c3ff92430fef46440138d550fed1ffe03793d30b56009c35480230032177c11292168fef1fdc2c1856b0ffd1fde3fb856f119d0aa6013802300320aa2447c6a70cd501be92188a7111e008c00c806f0ff60542037d24311ae01bc431c573119101be037806910c5229e01390ed075615ec90a488f80d601a40d9806f00d601a40f787f710c743e46db48438caa4e522a1c02700da01a418e85428ff7009c0358069044a06d21b5c36b0ffe15843fd481b8ca2389a3e4c5a5230103562d391a481a719ec31940c589ae117a013c0c5004e2372062d243018a009c46d40c5926a031442180d5073649d43e785e30cba034c01387c90c122312069c57b21d9031645388e101a6031403580690046006443182291036053c0978e408f93009c44793d10a1e1f22421c5e324ea1f3c3d7843d0be2182c12980d507361f5c3ac87cf0e8e009c453888f10860ef4a3b4935a42a238606a83a3004e238406a8935004e223c33088a70cee1f3c3a38fcb07863d6c35b94b5232524d61d4886291d70f04861454384ca0a921b5c57b0ade23aa1b3c65106b903564539243004e01bc036806b01aa0e341e083670a860daca3288cf0cbe080c8b8436b8a860354035836b2485150e49a836686d743b41b588c086cf01ac034836686d74f34035806d1b76009c6f28561119d035601380d511b50d9e0da81bf2429035601391cd111e035406983e5004e233c921806f00da01ac6b0836b1d0e3a041b3854311da23721b5cd6100de01b4793836b279d35860358d610a923a126b0c06f00da01ac5abcf271d1524ee2f192c891fb16ac2ea4853a31a19348c34841875623f23e5c85312751b661d587ca874f0ee40a583a71fc6210436c48fd80d201ac0d946d982960bd447e86510a76016c36c83a7067e192c1dc8fe316ad351e3008607060a50f25abd06b053606cc2a8951e95c718246474ad595aa2b8c2b08ad8826b2d5c09a4cfb99f607440e78e5499f7000c0e68e0699c729ac53085b914f1104e2098dea96af37f40e981cd1bdd1cb65ab872d16c5331e33c8681083d32a67548c130abe30225f4c1bd25d52f0606683ea88cb139423245578ce6155c909865113952e5e32f8bc0943b16ac29f49cba5a64e1248ccdd90a7522fe28a8c008a53194c2958529006904ee073803f027522ee26d84fc91731a846dc489b898e455241fc50b0c651fb66c0869c85df08ec17782ac86e338f49bd83708fcb17a415886028f5b0ef441f47ab811642823abc54703d11cb65b885b916b11c0694f8cf68d27179c2f48dd88cd7195488445f78aee15cc56143f9871203021e3c6470c050f165b0856116a90afe15f8002827704440e8813a86ff3e540f44371807203ac0c98074863f0234173903c84e715047718c650ad226d2109cee313ae314c2bf8cd082eb133448c84c8826f04dc649860d15f904de3059410824b0ac42f4937c822b1a0c15b8541026e04541fc8175024a29dc5408335063e296c8c7812b20f61cc4399873d20ae1d4c1b88211042625747068a270cd60f0c80a8373278a0fd40f48273206d0dc6095907b0e661d4c33e8e4507ee2874541431f822a049409b8a770ae2291a092c137022a3e3c0ba83f9024a1a0c18f8cb706e204ac1bf437199ca06f43ab907b179e1ce43818fef040e38344f1431f99ca06f433e813927521d5c3988739179e415c38186730e0104967c78115063e31742b88124863f06f41fc812502ea083c7e4412582ea083c08a8f8f07f217dc65781bd049e04920b3c6630b6a1a42092cf8f022a272c1dd81750d260e8c092817306ca0fe409b85410cfa0adc846872b1d3239ec66183c7078a0dc4117816701c20c7c37490311d5d1a4e1068bb48bef05d408a8f8f07f20ef4341867d0bee1cb434947a78c12321a396c335025e093c97083c3178d1a4e1078693037a2f1c8c783c302563f4a349c51b041e463c0958fa30eae2f6c4cc8b9d0cde050c29b81c9027a155c38c8e8d0f4d17de0ba81151f1e0fe434186731c1a17dc4ee946b10b917de107867d025e093c83d8e450e661cb467845198fda0fda127c12f10b905d608a81370776308c7c783bb022a306c08a83bb1136302428d86830a6e04541dd8c27113630243048bfb0a3619f451b81bd117622fc7c783f9087a11342258519064218cc28085091ee63dac3028601049e0abc323803501be05d42ab45199856178c19a88b9117a183c30d8c2d0cc6) (ReplayFast.packedGroup 6 0x216a413c6a9104d327e7b38b31234e2cb261cc5ad02c528265c9857b131d26b692a8c5892cf19dc1f48661173d17f622a842b1f15150e2a185fd16fd150e1e183c9173d0f1e9f283dd07be186c34f825d1d5101be1e38c6900de233a12ec32f1f7d01be1e38c6904ba1a7c03783bb0cd6523a1e3c25d0d3e01bc1e3860b0c12150c4318abb06f62b02431c463077619ac619454384ba0f1c305860900de259c2a18abb0b5e20b40de8893153a2a244d68ac30ace218c55f49ad8c364c322a1c25d078e182c304806f0d3e259c1dd8e83062a19ac61a8b910a8606f45968f530782159c2c09029297626b24b3c9f10c4a28ea453cebf0fa51b9630d86c18cde48d22a1c3250d3e186c36043c784ba0f1c2a18b35148a1b94562860d186e20b41bb8b9b18b206f47ae8863a9760f047a946e58dca01bc12e8a450a862cd423183bb18b206f44168b9b1ea60f04a1046e5878e3cf22a1c3c704ba01bc1d38f7a878f097403786550b563e7c562860d193d097612e8c690d3e01bc1e38c650a862cdc19a860b0c122b1c61d866b06ee291c08a8c5d18a614549ed8c6d0f2e178c8f1454384ba31a43058609158e231461d43c79b8209744da8c690c1235b461d425d8d3e01bc12e8be70c1618247e48aa917ba045443187c284bb0f1c34f806f12ce1b94453825d10ba2aea12ec6091872361c50483770d3e19ac08a85af0c36227c3f28d771bb2314493a85430f9e1f5c28787470eb214f412e864727ca0f047e793d5037a315a504c6090c3628242d38d8a941330d4107869f141230cc71681bd1f45361e34f86091476290c33581150ace28fa61cc69f165a19ac08a8fd6914f1b943048967078e01bc4538d871ada3cc461c4d6d900e35b261cc60918713cc619a865d0a863fac287939c9b0f218c59646e5878e01bc34f8b350dca2b143068c3710bb0efc33546e58d3e01bc5228d8718c2083c7ae81150dca4f24095885d18b11b9603791ab18b206f4372872a9b0f01bc34f8a450b563cc462c8d87025643426c3c06f0caa16ac8b98e270a7e193412e4c9fa45e30da4b3cdc10d3e01bc4d98c9f12ce18244d488630cd604540364c9f8c1626ca1e3c69f00de0f1c5f3860b193e3f221e3c3c71b0e3f74818806f206a182c55d8ac30b5e373c2b38abea06b052c34f8163277e169c2d78a098c1230cc61a8a09172140c61e38d871fba31841079031158a01bc3068c370b5e373c7ae503180de052c34f83bd279231640de93bf041a2e6a1e3c06f1b8226cc1e3902b8c16259a1e3c69f077a19ac1e34fdd8d3e01bc2d58163114e40aa7e4c6090cd62f726e0cdc1119206140364dc1a07a3f740378fc917d62cdc103812f1b8240d27e4d0311f9201bc4a0860910c63ed281ec06f0b561a7c0b190308f271e4c2cb5031914e3f260378941030a3f22815c06f0b561a7c0b18ac50c1a40aa7eec18520623f726c3ca450c1618246c38a3aa0632914305860913e2218c51d48a7914e2aea815c8a7186d37060dc81bd1b823172814c3ab25e1405e28a8d2a9fff48145c84fef9bde14e245cc8b90d2d3f76523894f0b02290a7bdcc691e7b493c6304f318b561a8428e91ab248a507a6ebd45f1bad387e0648f7a9c3b1a740fc8d809ac7032c06d822891e7387c47984ab094e3862479cf3109623872011c02311e6129c2588d629c3f387c79e84ad1e653f6e1ed947f1d393f5e9578b329fa72cdc4bd856f16613f266348fc7936615bc6274fb58ade30c2625cc5d135e15bc6254fa387821caa631d29b1c653146631856718a13e561cb927a9f1f0cbc7c1c6a30aad1c4670287109ebb31842b38c4e8aaf188434e40198032155a294c0190a5122e600c88b8939700644e5491980322462349c0190d25092600c8248922f006448b4ddb8032376a7a5c01920b5376600c8dd89bc300646f04d6d803235b2793c01921751e8600c87a088cf006423341c18032070217fc01905fd1c4600c871084f7006413d4ebf803240a2758c019236d3abe00c93fa8077006401d4ea980324b02751c01928cd3a7600c93929d1b00649cf4e8b8032505a310c0190c413a1e00c936690db00644364e8580324d3a73dc0192695390600c92f29c0f0064758484d803221326fec019237d0c9e00c83269beb00648ad40df8032037a01ac019006937be00c8f5c9b77182461a4db9a91e31a26c3c8c513e1230614a8632878f18244d44397827204c44bd406f872e01bc2d4883500de48bc86a437b8c36126c1bd918d0dc6191c18193e480df01bc4a58c4480df0f1c34f8397113e3d2c03790d50032227c2d290c323a2142c9c943c79b0e23041e38aba80df006406e80cb01b601ba6c5c61b0d3e430c34b86490c8e19c42ce91b127d10f1e30d869f21861a5c1e382af1b024b6490d4d898c1a2b126c3c39704e7186c8da82732186192433893e92362507a6b0c207025e3f4a6afcd5f2752290a6afcac3035e2cca64fc3bd155124d6325864f067a23b69f28fb127d123861018d1c91bb182c4f848db844a347246bcc69119f182c563462580321fac192861b293a363c7cf85090a0212e49c986250c010e5e1cb90d5119319bc3fb48c5877a1a7c32b861b064218cc6c693b0918331a42b98c60914f16b4282869f0c3618cc30d869f0bb6430c34b867123b50e5e917839690c7141434f861b2435)) (q (ReplayFast.packedGroup 6 0x42ae2b08b58a14f0eec18e88c6a1432ecc2b08bbaa13b197c3308bba8e03492c380508396d615cc5a84e299c5215cc97d43718b1e0dc283ac01f04be4f026ddc3bb1b7650925dec65d1779416e65e857b13d14076482901c98b3447462c503d8ca215425dbcbd10ae62eda81ac1ff0aa52ef632f8661177940c607c82dea00f464411f89ae9fff146c2d780271bb2463a7f2cc6115e93f7632d868e9f5b1cc439e8fac9faf0fbc20d4fc99b760b6a7e3c56b0aee3282417c831105e40427dfc1e7209527262c18577139135c61f0869f0ce216ac6b881c09f6f4cc40a84fa38a4e379a1f0c3e10c464f1a7bdc33b02964ef2202cdef1ed90ff61fe84049edb37647134f578a3652f27aac50b0a06448a79cc3c9164938a665c8567194d295e92e8a569bcf19cc9c44dc1a5b23f926ddd26905bd3626284850101bd08be06580db045d35c633883e30d35357e6c48c3695ff2bfc3068c94993f293430689fa95b72b6c3068c7498ff14449e54ab58c1a2ad2630c60d191531664f085731391312e3048c7e988b16943424c4381320b7a560c4ed158131062b98af48e031c046704c3380660ad2618c6e30c0930be11293b497db14742d385a18d9e04642d04b9f943600d25cec04b0a792e6602882e2929f05344a74ac58b5e2b1429c853708963762562c5af0a3e37bc6ec844d0a7d2b0628580de9483313c2b08c44947f140c06f4a1ba8b214e2504c57b0aee25ea4d7cded08a641424d6c1190391266e1e09028931f16e48b5494f828a00d2194c227073e0ca420a494b86864e0a45cc6a1117123de6f3936291bb0f6406f429784d20a5a467d23925164c423bcc2270ef1231e1d5882691870bb48254891830e401a2a1c06f08d631c46348b9d0de2291c2a18c651122230c377c3d3271a16d40de86ee912311ac0378c7118d22e74378854318ca311c1e98339118e3174623855d18a6148c8c38db88a8701bc6388c690a86291c44888c398ba118c467489187a606f4834874b0e061c749758c528e3b464409588c28a87291c623889118ba150c59b833927ae1cc439d905720d206e49dd8c530a221c7463645438d4e150a448c3390cce06f428990690e9222443d948c78cce16d4289920f1123178c63648638a2623dc83d46f188d62e74634806f18e22fac3788c65148e083c6e6820d0c1216dc2da81b91876314c8f88c5c8de311ac5f58b9d18d201bc63886f1166e218c32a85ab0c1230ec282909d2301218ea4892230c12080c68e8c3a8f6f141484e46f188d631a435285438c12182c61d8c39158d11ae2a186a70f6e224423588c70de223744a5894f0d4e182c560860910c5253e1e986a70c2e18243058c3515860eec33548dd87a631847bd8617074e316459a8d8723561cc494a46f1918e150c3db889108d61a9c46e86a70de2252e2318d8723561cc4095860b15763f147db8a888de31a9c3788d550a4a312a378c3d30de216e43048525245e30c246ec3d311ba16ac6aa8f6d1f8d23764d68c5925d6149462748c78a861edc448846b00de29141e988c711ba118c52087de918f1a9c46345258a3616ac29248c78b5635544a7856f1ae228fa292c99b232111ae44887b70a861a9c463846b29320f4c2928c430c2e26ba292c5730a4a315c91587330c16357c6dd446b918e11ac4a5898e935f3104915874720d2513430481b9054e02f4617498f8c1248bc617494b8af61584915873312964f5c30485a5262a327a4a5c74720d218240de8c3311b626ba235cc450af615844d98c4f044a40d468e9069186e1d247d993d70c1a2cd42358ac4918f28f4522894b0af638a41128fdc9123150c0378c6b118e22424b3c60b1591231e32a86a70c12182c61e8ac90b5e3e72461d43103ad224603792bd00de3124635857b136e089450d406b844a01aa3dbc54300de2e6c3db889117323d542c0898f074e2c246e0873320f618240958ffe9123150c5cd87b70b5619545cd860b10b62a723dbcbb1141208944b3454380de150c46188910cc21edc4638b9f11522f9c5f28f570b02146c4ce86090c162f7455485af240a4f442258dcf0256376458d87e50c1e3ce25cfc06f173e425c107903d037206f46d58c56973f290c84b85c90fbd231e0378543173e231c5f34b9f8b562dfe3529177212d1ede0378c6b14922fb45bf8c670f6e083c28d8609041a30f40dc81bd22ae317a5bfcbed14922dfc10681b9037a36ac62f4b7f8406286e68e948a912301bc5cf8b9b1122286c5bf865b1f7e2e647aa820f0b0218243058337131e2e4454e860f240a35dc3f28dd892cf34747d148c380de150c7e48fd711864acca4c90971296083c3048c3512ce5134a1b82a7037206f405e8c56929749f451e48c380de150c818905b1186231e304922f17b9230e84b82031a3a252c84b82031a3a082c10286610ac2182430588c7118630c483a90690e921d343a387410fd21d4c9e2923922d60fd41749266a0eb06e40de93bb1865416e0378c450ac2313c81a903d92ce41a281ac1b9277626b2818ca451456425c1018fdd9a3a182451d4fd79f9201bc6248a4917da4af42b08c551fae40544b3c7490fa2259a7ebc1b9037a4eec62f4fc997364d647dfd22f1f4718245c84f3d857a082c38f4f31854e50926e0c7cf12cd361e1e990571b0e50da6c5c20d1b0f06e46d54d6d8b56) (q (ReplayFast.packedGroup 6 0x201440687ef0dde200271cc2150122024c7528015116a1fba057c0af1ba3099488b4da59f3238fc3ee80dd186102be05792b0823700c42f3815106ba192c24e8431207902be08d829b015d10ee3138600821736946c940af823609841348f170bce09d411686f11ba212747488499015e09842f3849d0862126413a86f1006209a46f7843b01920cb415a810b0c5245f221dc3e7037e005421d449da6a6180221dc5e70876062424e850c9ba3179c018817b01b2031c06d82b5125e181c3ee850d1d2236da6b9c0310b4e1284367411b82364ac2578c0d9056a180c140862b0549046e1ad8363067a253c578864f0c96194413a86571a8e127424c806d0cae0d6c328864f0c96351c2ac836302361bc46e880c71ae537460bd8eb69ae70d6c19e86570ca2193c3258d471d2237442868da897db26fc4f34af189422fb24b8c4970b52251c01a496fa11233aa4a4d451139524be24c860691cf27ac65f857519f1224e3048c9a87034afc1c08f210b66337a21acaf10c1633a21dcc963129225c44b786ef12ed0e968eb808500960d8a13ac3a5200609d41dc8f9705360d8a17ac44108862b2a13ac2f5074a3c541dc843527fe09d44138657064619cc19d88931efa4c3a449d051085a26ba141c65720a2051475b842d1c8509d678a84350ce60bd43548283080e09d2141c43505ea1aa41d28f150772195c473941d0ce60cec9ff83b91efa0a0c1c9443587720e9417a832b104e1aa420f821f0cae3cfc1dc82f5074a1aa420f8227043e35cc78a8711082e496c1f74389a0a210a44d742f59e2a0bd419d829d00164ffc1c483a507721a9c801866b1efe24ba17ac3b90d4e0e94195841f0712224c21a91b10fba38e47d48d73082e07e417a90bb04f635da71cc50901f2132a6b9c3b911de0de221ac3a51e2a0ee421a90029213031c1f7438986560e2221ac43526f20d7221ac7190aa50e2678a8389086a4ffc1438278886b0ee435383a5083e0e24110841703f23c547f3871107de414c18590390c650e261dc86a7074a105c20f81f90456030c78a865712124ffc005829d067619cc4978f7f02ee0e2428d94731bb610d4424492f8ce64c3a484cf1507721a9c1d28417083e07e484883ef1212441433791f70b62224a484c719274605ea003c111000d06260c490d108ee12047a341899e8636c423d8f40830f24240c4892f030e35ca71bc4a7186906368369202831306240c68e369ae73e446b94e379ca211dc729418d8326063471b84771c7146d69958add0af225d28d8c8930982436431951af806211528c2c0cb02e943466d984731b693c5678a83a707720c540364e91a1a2025c2158f169afb46146d049099afa3a444844d7f9b52150a484c9091afd15b602d845280db15b40364f179d0a3c5a2b6cee30ad90d9e1b3853aa34f16bc26751a5812e126485d519f83223a028c2cf0708f63c2a8bec6030c0a025c1094fb780b23eda8bdc05908a9429611386209e2b3c544e14f3f9eee429225cc4b925753c561dc873521a9369679f8ed69b473c546d284791b453c5623e84851e2945e6018802102a1441e8838362a123032406c822a9d23120423b8e90926f24dc20b4eb999ae33a42dc8d029ba3475c042814d06c51de635487789b5337446d490911b5915b62b6857f0aca275a2b6c9e30ada33426bacd751d713c5e4a7835c9b533c5c2398da8a0a703748294f3f89023b42777ceef1e7d3df61ad835d00ae3df28b9c5830ad6274a8b7cc7d0ade26f27e8c06f1671348e33893e4975b3d247e8907a97272eb42b58b92814f419c69180a6a2c72e0c2b08b84a2bb0b241fd515b841e4092780c5a51e014416291866f0aa93a562d691211d2a44128a9c5af1b9d453e28d93d09d2702540488e9305bd30de2be8c36a28f377c0db51459a3a419c88050eb997a158466c4ccf8afa15ac6674fc79e9a43aa520c51524fd0f2e7e38a4082c30f2c0b08372a27f0f0c80a81cd232544f67938632a273159c63e48bfa60e22fa4ddc46105c525564a9856112a926a64dd856b1351268633086770f9a1cf419c83c306e6063c8c9494d854e5132099c94d0266268279ccf3916e144de08a9476a25f1a7c0b151178642445a895cf590549449e34f86329f2b0e5c7ca8a04a23301bc62449659346182c4b2511785b60b8c7ac9422a2230ef418a50eda1da495c8888c1e9d470e8475142fb8ca20bea88ac6a10bb54426350938ea20b19bc45c483f8d4a20fa45dc0f5117519b632f866c9ba7038c6e941eb89b207aa878c0f321e13d5e7ab8524985f1aa461751018a0a08ca24bc5a9092d31ae0378c6a9d5b147c7564fa185d23e821c1c3830c051c6e032871a98b716a462d4ea38d4e3a8a37ac1ed0de917060f385c08813065c204428b873e0a2a38bc5a90e2d40260789008801b079c00641eb83ce07aa003c1ed000d43e69bb9348a1e3135c88245f78bee4d32876ca3512b6084453945f7a6a217dc2be8ad894af295c2b9856714a542d685a857b0aee267285ad0b51341439e05283129f83028c7e050dd82b236aa86bc443088226e26dfc6510a42147c720835e939b15dc2c189cc978302246df40cf819e2f02868c26900b20d8a865c6511d5a0bee19e894f05f63a1245fc8bf17fd42ee1d48e851d1600bc06b42d785ae46ba17ac269028e0bd2840c6a92101) (ReplayFast.packedGroup 6 0x3663ee90d90c0103461de82e2815f046c4ae4083a31e01b203fc07f015e034434183bd02fe06243898081010603642828233295205d206cc17f089e0624150829b015e01fc1de871301a2085413a89a70de206141f38347035a0a0c314835306be193c19e833f0c060ad406c8183038a417c101813b0de210fc654857723262e4a1a9c6830cfa3e5c2ec428387ce370a0c4c07f02fe02bc06882150cea09d41f386f1077a269c1418505077a195c0d6818906aa17f413483531ba10d5632b83550d15085603f827507ce0ef405780d1245e05fc4d38215053606b4233937906bd04ee7118ef91e3a3aec73782c50275119e0ce8552842b1bc4227821481a309d403f83bd02fe119c4d386f101a202bc1f38657035a17f413483531ba20a6c6d845fd8cae0d7c328864b0c9e0cf419f8adb28a2351c01a849501022bc479382a51eb24c9c140446782fe09d403f86f1015e119c7cb819d077a1c4c1ac89a7028e0d5406884a507ce195c0d68dd1109626b42fe46e38c1617da2fecdc3052218a43f08bb108ea2d5a233c27500fe0ef40bf89a7015e051c1aa83e70cae1bc40d68dd11b610346233807f015e0a0c14d835f067e020c04083bd04ea05fc37889a7089e0f9c068446780fe05fc13a80af07ce0ef40a08147089e1bc41418083134e03460d68dc30a1a034406e84e90c3a1b8c3d0428380fe0ef40bf827507ce113c37889a7042b36c40d6c7dd085a36920bfc0af02fe06b44038466835b05fc057814b035a085414d835e842b193ca2890ca835b09d403f80af02961a0c7218215092606b20bfc0af029601fc341894f029614fa057c0af11460a0c03f83bd12e214140bf8713009e17f20bfc17f114625c4282880704ea01fc1de80af050634743568d631aae3e2c2158455003e09a4140835f054a193c5788f2692e34ac4057c17f114601fc34180af100e390a057c28302fe228c2268ead015e243414d80c31d0a0d7a057c27500fe05fc34180af1c85253e3a88e4291470a0c0bf807f0d061d44721844e85070a0c13a807f07ce0ef437892b1134e228c282945b0fba370a451c9a72562228c38986f107ce0a6c150894f1c463be478e82c52369253e378843f1c7225c2451c6f1134e0f9c6d887dd21663e64216c03311450a0e0bf807f0d0614fa0bfc07f1abe092c0bf8e5100fe19f46af817f06aa0ef434182750de20164141803321d2141405392df1ae90a0e0a280590cae3a1c1418675085a114c403803485073d5c86982830c8e12720bfcd5f02fe092e8bc917a82ff357c02c807f06aa195c0a285330496021406180c70196434c7b8855302fd092e13a807f077a357c1ac8683129e43a474586290c620a947ac824b0c053a2e3788d750fba46147b8494f815e051402c894f1ca73a1c4514d5f9d1601fc341867d1abe09d403f8e5322f20f9c1de89a704ea1bc41de8da51b613a2e9588e539ca601fc341867d1abe01fc13a86830de20f9c1de89a70a6e36c428f8da49ca701fc341913100d9390e6df85389b63390c6d84dd1a1f637442274db19e8211f46d847e19e823d1477c8e231d763c4476e80670fc13946341867d0296357e7cb8d5e9c87120c23a8db29c73160c86b4b8187a60f245c04dd188aa191c56d4dc9874a14f26e1cdc31e8611e47a04dc388ea11fc7a347f59b261fd47684d5fa94a177a4c8c9910c12265a696c0dd24992b6e1be892e959730941e18bd0870f526c1e9838695775264a4b8d2c902f205c23c84851b85205e6e4847d1ea11eb62f185f0899704dc2bb8366892f36dc17a436795b618243058aca86c736a417acabb1abd080688f82da80ff0bd43d6807f121e0cf424b836306ce26b46f982650642125c40b90bb1f82243c19e87ad04ea0f9c6bb82af05fe0a0415281a7033a080221fcdd1087e32ea1b1c2f504ca0c846f982e31bd644aa17ac3630cae0c8c1b1807f04ea1bc417a84cb12e304dc2bb8ada85eb09d4378807f06c6132c22783e7134e182c17a8f249147179c24e480f8cae3112406d4a107924cda265c14b1019125e13491e886cf25c424b80291d150d8e1b1826904c20d9c03f8657101e469424e864f0c8e179c1ae868b1d16025404886050c52132a407c27506c609a4130836707ce01fc4d3880f089e09d4378826904c2195c24e94510fba42ec25085b10c5e0a6c0c4480f8bce3a2c155c80f0555206e30592fd0c1227cc54f8acf0dde2b321b1c35b0c9e192c328807f06c60d9c451881a887f10fc2218c929037051c40d81369ba311042218c76914709d437885f70afa15dc446c60b1965206e32b91a51a8d0d9e03f814b283609841ae864f0c96194432b83671d22351a402c60b16090ee630583b8900308241038c228fdf279c20cc60b12e90e9632694511bdd05fe10993388237278c10789a4815f0f9c451841880ff02bc1d2807f100a0a6c88340af815e09d406680c304520f9c71c9391042a024c0df80150fde223440040af9ba202bc1b1835d04d23a1413088050236270a057c80522f245ec40d880522f202bc4e191330aa502be4029179103602bc2818f7d02fe19443258f990aa1206e13a86f1100a45e46db881b1ac63e6240dc5dd015d203640d835c900b02bc2d5865723011fd623b8ed2815f09d411680af0186033c1d28e392722106610a822d0fea1064a6547f58fea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e431486b30ce61a0c1af80970bf6272c7db929082f309fc3018605051a142475f81ad02f2484a125c29702de029ca2e86830cfa0cec0ae918b067a09d4125814d028a10e424f821304fa09441b184978bfe18ac31482a50e2613321b1c35d0c621754771424b852e05bc053815d0496462a1afc683099a456402890fa8497092c8a289c6852f029c0ae918b06760a5c1af814d028a21d4155821286bf029c14b867302de517433e833b02ba462c19e82750d6645e419f835506be125c2ce86290c3a19348bc86b3067e156c8cd8dc51f3245e49d283628ab742e4a5b855a8b3b18142e1828c892f379424e86030c3a51a21aac33b0726423c1aa435f8d06148c13f835f0b3a466a14bc0a702ba462c14b8145029a09d419e816f0872084c19d945d0d06125c019827d28e619247504497814e05748c58297028a053413a833d02de10e4109945d0d060e9401a924909390d5e97e8afe852f05bc053945d0d060cec0ae918b067a09d43599179067e4e9414b801d0096125c13f83570c52180c30285c30c9a0d7c9bf859da292167224bd363054a191c315860286af0a349538496852f0574053918b02de1acc19f917928ba0a5c1ab85c30c5218121abc6830cfa0d5a146c67d05190a5e053945d0d0605748c5816f28be05420b7c0a728ba1a0c0ae918b06760cf432b8297029605041be816f0a331284109849f15b609f412885190b43141486a45198a3217fc22a91588a331a0c33e8633224a374426844a1805a11549c5449f84262b6c01a437d852e0cec13a8657052609e4067827d0426272a0b7c33d02ba195c13a80a70676462ca2e8683052e052c0a0816f0cfa0df401985e906ae170c8d0437d82ba029c8c5945d0d060a5c0a581410cfa0cfc8be862906af175486a433f86023ec49b6833f071905be4a3821306ae19242d084a1093e00d413e825105660d7c1c68dc502de3c9c152435fa47e167219ec7fb014f189c05380150d3e186c0ae893506be0d6c341833d029a05148be830106ba18c42ea906500d90d7631994a505490cf646489c2814f005444f815d067a029c0a58dbf126a50241ae433d91920052053c01504ea227c34f861b02ba195c313868b06fa007c0178033067a17a48be80d706be180415986830bfa43546e880a686fb057413a8627002a227c30d851906be051c0a0917d006a0df426586f08d17005413a827321a9189e00a82610d3e186c29493e90c8e1a5a053c0a7220117f634f84a30e46036c6c045299f62430a28cc64b0c9e23b221cc0cd019e51440be937e86e750247f1435586760e3c13a918b210e0d521abc52904fa4b6c128435587260cfe6e282a4866f112c21c91a7208645620aec15d066e0e6c00a869f0c3609d432b82730b56460409d83570fee1924323853d27d21804874936d26c90cde0ae82f78736005434f861b04ea0bdc33585af06ae14e4324869685ef1a7c30d87f70c8e0a7c319940b25b2143406487ec8423169c41a415d82ba0ea4958415d8736005430d83a9212a270a09dc50521b5005610882750276057403f83a9002a444419f880c842309d44d3813b82ba09d403f83a90cae04ec1088337077a444419182f72646330a17bc6f106aa26fc17b857917690bde17b948286ab279c5e982f714f90cde1088337100a340a19bc211066e2f4c3058aa4866f0d5409d821102ba0bdc4fe860b14f90bde19c86670b8a081c1fb820d1d360cdc28c87530eaa06e473c81bd09ce0bdc3a38741289a240c11d85bf0f3e4114156860b19d24eec66b435580fe0ea43f7821182ba1a9403f83a904ea08446f9911118720a9c37889cd0bfa160c4c8421184ea01fc1d4815d0cae0844345835529a108463db83228277057403f83a904ea08444d2813b2222302419fc5790de104ee10882750275084613a815d00fe0ea410891112169084613a807f07521a2c4b2415d80fe09d41d4815d26be00542c085f282bb0cfc6f982a7056e01fc13a83a90422189c67e8bcf125a308c4f189310cce3d6c19c90770e921d343a387410fd21d4c9e283731fb248e41fb82f702ba139c825462784220cfc6f982a700fe09d41d486270e8a27945e886610ec91d1613a807f07520cfc6f982a70422189c34587448ecb3d6c19c87490e8e1d043a98373031e0fda3a2c65b132a418c7ad468b8b061bc2313cc25171217f632d90632899084603f85fd067e37cc153827507521a2c10886270e8a2662313c6670c4e3d6a3a2c57f0de108464f68bdb04221d147ad468b984e2e346168667289a1d343f4938d0d1e306c30788530ceb18245fd45fd84ea17f2313c74d0e8e1fa43a987650d2117f62be86f08be72b2c1e494c8877318241c2c60b159d0d4e3058af8867f01fc1d4833f06a50d56304860b031225a44d08a9e86a704dc1a98c6325610d4e40d9250867f01fc1d48353067d060e4008183042229da19fc27507ce01fc1d4833f26be06b437886570506474c958806d0b5e48141ab866b0c4e0a3c151862f102e368c2f98f47090a36ca19fc07f07520cfc1a9c49b1c664ac219fc27500fe1bc41d492510b060ee2141ccf517a6340c6138a7d19d216d46e642338c1618242be8ace842b0e1464241c58aa6270a0c4c6090c162aaa069c0d30991060e4d28801146d04ee09d8c2682ff1fa48f2413b8c162ada08dc60f10a5) (ReplayFast.packedGroup 6 0x429c1dd87eb0656454441f8503015200740108f990e6a0c0c7aa831503891cd61dd93fd062a0e6e86681c4842b085400a86a900de160c2b5839b100a23ac39a4805930225b44c9880513a5240e29c8a1b0a6e50d40a748c5907e363c2818fda909720fc2818e9d0d391fb628e8d7284bb1a9c12e466d8a8219b2378c5e7125d009e28f8026838344240e040bb81e602ea1e3c3251b750dce44f83c684671fb42bd837317410856119860f1096231430782150de2318c95e4215802a0d5c64e82150e8223b62d38dd7235523161ab821519391bc61d5860f06561d0c1e08fe7106a105411082fe846708cc1e0884b118a318c37848c586ae1f7c10ac8c511da08542da8af491db0ee430485b51599231630588c50429212e19586a71096231c475c2252755212e00a87410873401c21c481b844a206a119c32b0d4e212c11948a38a3639d2119c8a308d608cc92848c58b6a3182451c8a30d4e149421c48a386561a9c3a0884b875601ac20a82210c66143406e883ba4be30c241ac3ab1ba9209e110841490371a9c69a48179526159c547480584ae3f2a400ceed19de3e6c07c884c8fdb25449d489b88fc30d1c46992288f730f3c1ce890927f91ede32a8d6c8f0f509415383e90f9e1d1c304944d16151d963058ad28eab32f42bb8c6a8e8b1a9c342474186ce15eca674723842a182c98046f186ce1bc42b983b919151bc630483670c1a310235cc72d22d51ace28d89188d37383428c468b96b22c848068a0a8c972ffc3eb87590f9e1d1c399864b194d194e8bb881e8c972d2c5d68a528c4f2d54658861fa48229720f9c1f312ad0fe61fc81b2888b111430045fd873e33ba2cec32b05e110e6994860d087110fe21f85670afa315221fc43f18cd144628d918f1436144228cd1911bda146c288cde7029d12761d0882685e308941784497844a05cc0d8443f8ad6334a21cc9a90b063ed21d4c6a707760c948e09425055e45546f48ddf018e05347eb439ba2424254702837906be3f6c28585dc86e7513463c4369951215f4549435f843e42921aec22705fd0d6e5a0857d16590d66276919485af0b5c2be92ae86ab1ee4886433d85d60fcc80942d796b215ac59942b5974640545fa4297843a088c17f4237846e3e841b44293939a31242bd89b684ef1aa4622426983e21e1a132c031005e127430185c326de0ad2131ccdf14ce1bbc5df426185620e0a128c6291b6d084e2f3861b0bfa444a0bccffb208e0bba0b7c61f1cbe177a0b5c4ed0d39014e02982d6829b186c6c741478cc20ce435c414581920c641818fc905be131431941418282294c28a8a548283144c2888a5e817302e41de835b04c63c5a094c20f0419035e9ed8b8481a3145497340cf99ea29f41078c26814f083c47583f680ff29dc52d855d14cd0056068801501ae029c1cd827700fe04a4067817881af029c03f865701ae05041ac832321a9050606b80a700fe034400a82770676195ca2e8683028a05040a38518828b029c0b740d7814e01fc0688015073609dc13a918b04c209a44e1828702d5029e132814d028a01fc06b915301a20054339827706760e6c0538657107610fa06bc0d1002a09dc03f85af06760e6c13a8265028a05340a58439052e084c019826104fa094406b867d092e0d7431888fd00d9099606880150736462c1308269052506be9ba8c7081a301fc068869f067a09941de890f064206bc327835f05c50bde34f861b113e362489e40d180fe195c0688265077a44bc19082e31b1a12fc263861b01a5034603f865705ee1a7c06885a91fe61a12068c275014e01fc1cd83a901a20bdc74a83730c16503a17bc0d1075205be03f922f138d034603f922f05ed01fe068816f00fe09dc1aa443f84261672154c43f05511676a39865304fa0e922adcab91a0505be068835502de243a29eccd71976157467a44cb89e21a5a250c64d0bce114c29e449f809e3a1a1c9c2b104010dce61390ed06e50e3e65d857519e90df634f925910dd0dce6748a7d14062f4a13cc1f90d35034614f829906aa03441cd801504f211841b1c61b224d09e614c8355077a0e6c13c801486c30cdc4d2435f8c361a7c31993eb0c010d560538136867f180c30285e709450cde1e18998814f0cdc0538277118a005219bc0a704ee00541de8265066e186c34f8321137618ca19bc0a704ee00541de826504f30d840b7c64b0fed057615f8e56814f05bc19e80a702ba09e4067c287019d09e613c833702de09a4130833d014e057413a8355074a0a5c0a28372852f10e424f427982de098419e826906be029c0ae8297019e0cdc13c833f06b20c54771435f82ba029c19e816f052e0d54067c26904c20cec13a86570ce625241c9838f0bce05dc0678e4086ab0cdc4e1433f9fc61a0c6e4433782de09a413080a702ba0cdc19f833d014e05bc0ae826904c209d4143816b06b205048d2849f093a033c03e416b9fc61a0c250849f02d6252c9c0838d0c8e4d540fe8fb105fe180a19fc0a702de09a4130815d04960cde0a58293874a0dca13cc453286a394a094c33b04ea0a4c13c817306fa09fc0a08527247e04a214bc28702dd092e26582f482df0cf4053833b02ba195c8c5945d0d0605bc14b824b0ce605e40a68145066e245c04a8091012e45f431484cc82f319cc19d945d2316195c3598355067e)) (q (ReplayFast.packedGroup 6 0x8543a08bd519ee29fc1078a9b23251d060a083e90f9e1f5c39987470eb22eb43eb87590f9e1d1c5119137193d08360a082150eaa40042a583670c1a2a541068741048f19cc3fb420d828208548008a11162a08340de824707262d923c3cf4f11d91d561b3821508720c5239ac11506290d9e0a08367157511be916947521090d9e1b3854b0e6a1e1c23781410a960ad43aa87d187d21ee63e787d70e661d1c3ac8bac88df05cc0a082b516ee1cfc101846f268d1e1e0a08a11193e045420d876594fe0f2432d922d28ea1ada1b3c54b0c1a05043c387b906ce15dc09c8dc717350d9e0a083670eca2eca3dcc141162a1d9454a47878282288c64f87658cc2045433b87cf0fae1d1c3ac94768e6b050462c87350a96185e0a086170eca1f8420d905a8ecb261c20d82070e831cfc5bb473582a6050446982150a960eb439a88c920b51cd634383c907ce39b230bc95b0af629622a5c0150a950e4e08a851b0b4e46ac949914b1436050c1c98e868a9708540a082f50a96307c30b8a351c1a2c9c5c586611b7a04ac8d58c191192194e3778c288c2f08540a089a30a96160460f454b85ea19542d5854b022a46022a5c21502822ad217ac21502820bd221cc115077d0bd6602857717cd0ad630d9094831342ac5a74141802a062410a860908720ad40a082f50c2e152c2d386530ce21cd433883e127ca084c1e082a721ee1d243a387d10ea649d47e78c8c8e6b2fcc9f281bd17f20f049ea86e59f7649d2329cbfd19223224127856713823834641454b82821fec10a81410c120ad42a58c91041e194c6448567274251ac64146538c120ad464c8335251e3faa2a5c7fb17f90bd6304843906b506263058439056a182410a83e905ea1f3c3eb87330e8e1d640c4854b0ca61a0c2d38bad17e606f419093c322c9194e1f487d70eb21f3c3ca87470e66194c5d6922917ea2fcc09593db231e2fc2329d28f2451152e2a58b1c8873194c15a8609028210e42d58655042a1b9439a83858cee1f3c3e68733070a41ea39ac65f2302106c08a8c828dcb0efc42187648ca7182415a83e90fae1d642d5821507520fa43e787330f9a196c58e9229070b41bc09585ed2796143c71342b5802a0e1415a860902821fec80546178ff629421c2c2b50c12085430583e90fae1d643e787470e660bd41c28bad0a9740345a043db8aee125a15ac60902820f6c35284970aee0ad463c449780de30f221ccb49083719c4350916887f304e41a885ef1fbd0f6e3058609042a0bd41c283db0c160fa43eb87590f9a3d7c3e787470e660f2439f8bad22d642143a1820b040a21a44338b3f0b7641221edc5a507d21f5c3ac8609042a0e141d4c6a50ca50e165f79233163906263058189175a2a2a17ac3e90fae1d643e78733145a281c842881f245a41bc078903e856b19c48b44271854e4b32109c21327d105060a08609002a0ea41ed8271042a005417a83850cc236f403783f90cc219dc3eb87590f9e1d1c05382b5039a40921fcc57d14950f6e10a8bf50afa2f721d4c215002a050430482f5070a198433b87cf0e6649bc3eb87590f9a1cf47af8dbd0666182c2f687c107520f34775923926c24c448c982ed0a9603c481b93b8875308545168bf50ae62fbc5c08d870c2e2fca1c2cba30afa2e4217acb1d16162d045038661041e19dc8c987d7079a1d640538b4884e3085413842dda5262cfa119c0f11121050610a801504661824138861b04e642542358bbd002a085433b87cf0f9a1ccc3a382af20de41ec2f6812b2796143c7138141275215ac63942af963a2c2c503892b167d09c65a48bab17fa294433083330786464c7a981cd1fd508ce10a86a5002a0fa43e787470c122e043a1860f04660adc190863304e243dc9ea82a703720b7416d86050c064fac341941484e32e041f487d70eb21f3439e87cf0e8e196c58e8b0b168a4c4484b93c51eb603c4138872884670fa43eb87590f9e1d1c39980150736182c5558bad13e508561578233042a01bc2be856b0dca3332157c385063a08cc10a942523821a8c30d814d055e03f496c88a6848f261c2c08b6a846708541238233186e322a119c233042a091c30682f50afa2bd2123c3850467085412383ab073e4704a12823307520abc3dc91971dc5091e8e08deb284a0cac7768cef10020a941e7824707f10e161c2857d05e90e16304821507090d7e00a8b4484970e7c4004233842a2aec11983ab042a43541af8173049647047768deb079e06ca1afc21507561a9c37183bb0db20d7a178c2a7078243da119c233073e08541ed874084670bc410a8c59042a1d04a1282a70c12402c1f487cf0e661d1c11942f1802a0bc21edd1c110025092178c2152106534c3c3839a855728249964215842a4ffc20d84391aaa125c1e5832b05e20f5c1ed83c11c6a4bf419587430c1e49e441f82ab147d125e112839f092e50747d1808102ad10e610a93ff083610e410a874108370e7c35487eb284a0eec9788eed0ef20f6442682ff0a0645421cdc60b0c122a2a1afc31d0776470483a8deb126d0a4e2d58085285a012c06a4215865608543f5942507764704853911705260c141af86290bb90c163f586a910964542149d0a707760cac35487350c1e18a4182841b0bbe0f042d5874305250c1618286a9043e089c6fa80a911fa13cc00e839a8e6b) (ReplayFast.packedGroup 6 0x6221c2c1c306e60d6c23792bd022a0e141c944cd8ae620321c9c3e90f9e1ccc0a68393099a15cc5c493d71465133640691e7180511be0e18f66888b2714500938d14190e161f487d70eb21f3c39983350696094c23743738466126c719823303861f1c86a411b823648e20e1c23306e60d6c0a686a50cd604545ec80a30a0a19dc0e18bd90709070e3e68f5f0f9e1d1c5ec81c3075203444958b19131e2c3a1b9cbd906e50f6e33b87cd0f9e053445f83db22c63f2c2f785ed0a610ea680e8b2a86e70ea40a682330d4a14141ad80a30cee0dcc3eb87590f9a16b423593250aee2034325851507b621041fb43db980e34ac5c143a988d61a94119814d0a0a0d6c08a8323064218cc30786770f9e1d1c39983e70aee20343a18d4f1a764cd4a5c9342872730045c393d714610dce3eb87590f9a3d7c1b9857716722c244678b1a86e71f5c3ac87cd1ebe2d5458f88cf1619070e3eb87590f9a3d7c5b48b11119e2c8a051c8070a0a1a942d6849b06be3ebc266805501460b6416a8633017a1e840e182fe86b708cc0a6835b0d3e2174371835b0ffe08ca1aec2a11ae90d6e119835d075216bc1ad860b15320da4553435b87520e4c1ae860b029a19dc3eb875907b61f34119835b1b8e3f2c199812b0bda0dca1edca8513de2a1c9468a9287530d7437143938cb619841d443738d620b7628790f2829b005416e8655029a08cc1abc5af07761d1216ec14d05ba08cc312823304ba0eec353835f06ae2edc33083570cee1f3c3998373176e4f5c38743738e8e1ccc9a1862704a63cc216ec14d04660d5c3128b5504ba15cc5b8425d8fd6141416e915081a328045068a1314160ce4068414d84ba05341ae823307260dcc30d86490c8e180493c84b727a10e4e11985af06ae0ea41b4cdc70256463c21f414d846605341b483730cde182c40b436986ae0e4a0a6c23306f20d5c0a6839284bb0da41bc83570466182c1ed861b04ba1c4456a43dba4da2b7a1d4c60b154d0e4e3058a9886d308cc2d6850521020da20a6c5051a3a053410f84071f1d0da61b4860b12d6371c4b1857b15410da630589610af62a321b3c3bb0d523d9446f435da45e08ca1abc01506ba0d5c1b382330d4e0eec335835707d21f3c3a38bb11f96094c4a6942486cf08cc35383bb0cd63d9a1afcfc30c8a461a1aec60b06ae08cc1f487cf0e66196c1b4835b1f960ccc7e285ed0f8204ac28790f30bed0d6e551857d15390d5e11982f1900e141493c82dd849e3472157c5b714bd08ce00a8232849f087c1ae403b8fd645446778eed0c3a089c01d42338c1208cc09e82531f962e9c09e825304770cd437c42338c1208cc58586610cee1f3c3d7813d04a62d142f185f1087a1f3c3a38b2d08862cec157858b05b908ce304835b0c1204f4129835f24ea178c1cd87b716761f3c3d785f108862cb210ac057215105068749418827b00540a081470466322c09e913884230f04691413d828e05041788c95047608cc645821517ee15cc63a8211190a146c5a18a4d041e4e84127812b137a465c8c7919d0cf604f2178c2150282051c5fb8a4d04661d94645423b828e050410a8bf7149a08cc645915b174908ce00a8141028e2d0c11d8147028208cc64a88e505e225046b8916e85e30f6c63a423b828e05045a18233028e05045a18ba5192a0ad463e856118ea1a846e3812b1c4e46ac30d8212846708540a0814717ee1f4452642138c9a11120a3c015028208340a38233042a0d5c1b3823b07260ea432f85610cee1f3c3eb87470eb2152c2c68671042a0f8463193e505e2084a2c6c65f0cee1f3c399907b02561e5467b93db235633aa2a5d0eb014e32ca1d4c14119b233343388573041e4f9465083c118c61cac0de8cc487271fec53f423b828208ea1b3c3e90f9a3d7c1b387b904750d9e53987bd14c50d5e60882478ace307a119c147046608340a0824706ae106c5bb8cd9066a197c7f5867702561f3c8d58e270e8e1e54675850f0c9a06f42cb83b7090e0a9c3034357883629fa123c141083643aa119c65b028e19dc3eb8759041a08cc12382f58b560ea2123c65b028e19dc3eb87590f9a3d7c10682330b8a050430b83c90e7e45ac84281850e86079c07882ed09ce20bc3dc8b5b0ac22d42119c141042a28d46088b27083630a419a865f1fd619dc2b0812b0f9e30143ca91ab1c4e30642878878828f0054123820d028e08ca11dcb5b0ace2daa119c2150282427433b87d70eb2399c119823b213a19dc3eb87590f9e1d1c17a913f1b8d0bd65bb80a716d508ee5e580a717a908ce1e490970f7240020a3c23b048e083410a8141213a051c33b87cf0e8e1e5411982f50b561a945d742f5962a2eec5ea8273066a2f1428a81bd0b2e0edc24387ca846716ac1e48b7e828f171429681411422288c33b8fcb1b8e1f5c02283c3028e1d648c9823307e908ee106860d048e0bd40a0909d0cee1f5c3ac87cd0e7a1f3c3a390a107863d6c9e283f707ea08ec105872885eb08340a08a6314b2157c5224247842a050451a858d05ea00545938dc7025646ac60c81bd1ea60f048618a9a841b00542a5820d0eaa1d0433987f70a960d9c10681410eaa1d0412383570fa233dc10787e1274233ac2c0839313d11f860978e0d13d10d5e3068af506ae1d96107873e848f050464f8115048e1d923a0c8c90282))) (q (q (ReplayFast.packedGroup 6 0xa42668821029e1fcc72d813d289520ee918907a905f205c8dc482ba7c21ef240bc7850e660fe2144c289102d2096097820927410a2662788d1119a01bc62a92cb0512314c35bc3c90e7e48b430587430fbe1adc07881e7284d0a2619a806f18aa4b2c5f08c530a8619dc747860b0f9e094c55f839f0e8e0eec83582892849205e00a8b30901b3dac2ea4805a0724a0c8f5836c8e771d6439d874d175920068378b388fb319dc1f487d88fff2fac62e8c71166e291c0de913a8fc331c41e48bea8fb31974637407f94ae01fa3e8c3d315491ec60be886d02f51eb600a83be8ecb03e493447018eca1c0466c473787723f92120c241002a09b2138c63b04e218d2264c3ab24190e0e2349455262e13221a9c257002a2c5a089ccf506a60e0c49981150b5e146c50d8015240a053c2c68112870700545b7851b27a210f49028cf50286278c3e88a77179e104439b87b10f5a094c12b838315f11eb63d68cf8870748140a1851b022a278c3e88bcf002a2dbc53b84110e62415c08c93d11ce2150432a8f8922ae4cc41c1894d1f0d1f467d1851b0b5e286c0138933122d0c7e073831e8f97135425387da8f8b48148aa47a18eb63612271c6e90ece153427194a70dc11e5e64a8ba5079a2fda3b2c70112dd1d567178755031606546bc47559c5e359c6b547419b6611e46da470f803a46ba37cc0c92215185e6ac861708f637da0f2c0df217e07e40f246cf9c36357423b8e188cf7045c0df45f19dde36ba248cfa70651107ea46897486b3192424843298cf6482a13fc27f00da0ca41cf86a907b20f5c195841f0d063ee42f8432980da09fc1ec83d7044e0d642d589c284ff0e7c8cc806d043e0ca41cf827f010a00740be8291071909fe036821f06561aa41cf92f10652107413f838d054a05f4017801d04d909fe13f835981be0d6428192788d1702144868b9c8c970f0467746279a06156c5f4461799f63a7c67d8dfb1c8d0abe2da82ae860f08fc7254243a0623f22100c24304010bbe18382ee8a6319cc29845f398da157c65f438786860e1a2f8c0df0a0621ba124c5ab049116362d4849b0d9d15ee3f490708a970cd433281bd0a2a3f549ed860f0f2e1e6c3d9874d0bc24f7a15fccbf02722a02001c003057e0b1473243af847e2f0a09ac0910036025401580932896215c13681351cae38ec15f83af080e39721b4c9fd025e25d2132c1ad06560da4354832905fe13fc319827f0a0a0e3499f807d268245240be941f04c90d3e0de8b6683bb152c1a7825305c60b6c04c82a703ba459c87b454b8e621ce482b870321ee07741538c428a774b0c59b453186864e1a293c23f1d59146657c8975041227f227fc0df05fe20ea267ce150d2104961a08124899b005428c41758196125427f81748923193432888f688df110c59d4445a1e6114c29d43ef88d2378c267424d8d4a140c47e4201849a0802092c25f024906be0d78d0487d7015c13643e38b724eba1edc34109210ea632d9262872749cc09e43878a4e32b21c2c17328263fc21bacccf18a10dce1f18d8880bb020402e4369843e50121adceed04420f1a0a4d38f07d501760528149089a0172177c3eb03c90b7632889ca84c3025485e4233a14642620e1c29919dd062681a83ee82c30f7c1ee86a71d3a3aa4323940a829b188481741138b5e453c8c78fff0d26097c130410d8d4e0eec1af40d1802a034206bc43d0be10346119818906ee1a7c30d835b056e070c4648bbd01a20b7433b87cf0fae1ccc3ac80d7029a0ccc7e28fcb04b2095405386770f9a1cf41ba87cf0e8e04342f687c10226145428b8825002e3d6c9e2872505dd043652f8f5b202a4f140b082ef022204320a6c23306ee2ef430d869f05ba19dc3eb87590f9a029c50f8a21144a14541b440d7829a08cc1bb81c311922ef430d869f05ba19dc3e787950e660f6c2d780d706663f2c2f687c106423f8490484b70fa5035e5c380d714310b765de814d066a0b7433b8feb0f9e1f343a38373227e29ac53a901714c10dce5e68bb906d3178c9e542dd9466305c6108c0f037a178c28a87c50f32165c24387d281a305340c4823306ee070c4648bbd05ba0da433b87cf0fae03443ac80a686d32c1c48286610ace19dc59087cf29761d1c3ec42dd96c62c4c5078b250cc206f433b8fbb2029070e34f8d1d0a0a430c8ec9208831308cc0a6835b03860dcc1c281890b5e0b741c9838706d2083c812820f1792159c0de872b08de4e821b4c2330b5e0da45144387983a2e3c51c8dc7037a04ac2b38f53231e0e1a1c9cbd10be629e41c98ce685bb0534119865b07d21f3c3e687d70e661d1c7af875907520b74971860f0fca2eb44e287df0ace16042da8a5f12ae20ac7ff42dd87d21f347af87cf0cb608cc2d7814d088a13346e38fcb066604ac2f682dd0f8113361f487cf0f2a4c145c387df27b648a4237d46b070d11164e28a31271a28621d4c3e90fae1d643e78733029a17cc19a834b07520fd41fb83c581e2410491643a9971228cc60b8393837a3d4a1c2cfab0cee1f5c3ac87cd1ebe1f3c3a383a9070a0e4c5b48a1712562c621c9d00d08890e165b185f3162622cc507418983860dcc1c281891c5205345cb86770fae1d641c983c5099a3f3c52b43c5972e17cc19a87df1fd6276409c8ce283130f140a68b970cee1f5c3ac868b0ace) (ReplayFast.packedGroup 6 0x3c2c03cc0e109f9002604e8f0b1e1a13641cb80e101120024740806303e21dcc36f877b0f4a13dc25284ab1e1215642c585470b7d002604e8f0b1e1a13641cb80e10196032406180091d9203fca8e8da11dfe00dc0ef8078857f368401b809d1e1613641cb8b948013022404e8f0b1e1a136415f8541099e1d6c006800908d23c24255848e899f0e5c04e8f0b01c21dec27b84ab081311a478442bf9e1a079c044809d1e1613641cb80e108121dcc976877b0b1613dc25284ab057d10261018397013a177446a4397813a3c2c23f8f0508f23c1c187c0cb1ee10afe2ac8f08857345d4753409d813a075e3148f0e813b0384084810301fa382c0838ec903ae3c146d080370906017c15f86bf0d963bfc15c8ea7039e374c04e84091dfa0adc730805704810ae635e81091dfe0bb40818da100c203f47058089020e3b2407082b920121dcc78181e3060b3a0408f9174857f1b1439786bf0d96417477f82ed1b420184773907d058a0c3c1028e110573139c78641d782123bfc17681031b42018407e8e0b006e02240838ec901c23dcc78384e508fa017c35e87730383079c7864025804a398206ac031286a035425141499f2a5252094c1d7185607045eb83c3002a2de4540814919f2083c09482b907ed05260a491d4838307041e091d5002a2de40eb8c2b1502052467c820f07ee1cac15cc753037a1ccc676907b025646ac15f41c183820e5c0eb8c2b060a0ae483792270e661d4c295851319f10ae60eb8c2b07920ae487b87470ea614ac67c87491f6641ec1a384cf0b560afa15cc253060a0a9c15c8b01068e133c3419265060b075c61583c907ea1d4c399907b060a0d1c26785af057d14ae0eb8c2b201a2a02267c1d718560f245bc8a810e761fa4267907b1c8a1cc4399820f20ae1d4c67c90f7210a144e15e81491601133e09582bf231e336c26785b9235633b20a4c1490782075c61583c307922f5c0e0cd231a0905260a4852b197d052628986a503ae25142d5801516f2177c1858a810bae1cc483d812b025e27ac71381490c9207022efc6a5002a2de45408315022a336c2ef8ced0a3a075c61589450fca1fb47b68d6113d5177e0de851527aa1d2c3cc85930b2e16e424387d31a09144e35285130a5632fc2d585df02c62de22efca810bae1cc483d812b2322336c8ef91ab1c4e33b42878521037a07249ea8ebd0e96151445245d7a0ae4f540dc81bd1b5633b2295ca81002a2de429693a90e62415c9ea81b9037a33b49dd85f319b5144e19086a50c661414182c52b192d075e2eb8ced03ae2f5c19c8a81037a177c65f8513060a341433383d320d21d243a5874d0f661e643f485e122be121c3f88600860b2a0431591d5064a186c182462b8bbe32fc2eb8ced037a47540eb8bd719f215d437789eb1a0a00543518b7910fa266c9ea45df8bae33b48ea8cff0776075c5eb87b719f21bbc68286a30cd6521a2ebd1d519fe0434a434563873e4832295c60919fd075e2eb8c9703ae183458041d7802a2de419a85d7128a0eec19281d707423a8c24e835b19de341467c82a707820ec43a4874d1f661fa483d9071057e383466d41d7802a2de419a85d7192e2a044f5812f20f61cc439c90570e06075c0dc81bd19da118c65f856319b64eec47341d78a56075a2ebc01515022de48ea83bb0bae33b4353866b197e0afc28990b7215a17249178cf88baf04348ea41d783ae076c101809b27fa2c021cbc01516f109b646980d1204509469af80d11535008e1368740803700543158251072e1a942ea922f004604f412988fd0bba186c00d8297055647fc3ec401b8d06025400d809711de4382279d22f0d4a23f422742518d4a48bc47e844f0bba48bc35285d5004604f414d88fd04a2477c2d285590aee13cc3b28253053223cc59d85831f9626e49a38ba0872f1a9447e839710ca232c09c881c872f1a9447e85dd0bae28145978297072d175e2eb8a3d025e0a5c4d545d7852e3e52011c02304a61a942ea85a511fa48bc15486f50bbe293c64385d718ed177e30485de8deb177c91794808bbf2dd435288fd0046094c2ea85a5245e0aa453e8ce91976175e28981390bad008e315922f0d4a23f42ee80231b720aa422785df04a238fc0168da71ce60a5c81145df85463cca011d22f0d4a23f46dc82a9089e121423c80231b6e0a8c7974023a45e177471f80211bba1a942ea8e3f004200b42d2922f0ab223f4154844f0d060b8c2ef80231b3e4c6c64945df8bba03fc14b80848b3b18244be44ff8cba24ec93a44cd9b1204f20aec60b12c1000e001815c8913007ca22426d890a11f47a34265806a39ec98e4135822203362c786f480570cac01580cd07b20f5c1cf8135077600ec3bc8a3e826b0e7c01580cd07b20f5c35484ff0ef2142c11386830bbd00ae13280150056006c014802d029e0cac244826d100e5144229813d0c9a549441c88210269099606683c1073e0054853822504ca0cac015801b04da0ca44038947027a512c41c892320b2221a132c225214e03341ec83d70d520e7c132832b0652177c5608c3085170f5c7aa4265819a0f641958225073e0ca435483d70bbe142c75f40cd84ca16741cf801504fe02540148097019a05f49bf860684cb0e7c35492f105161334132428b873e05cc112828b0369133600a802b073e1aa4978801b04da)) (q (ReplayFast.packedGroup 6 0x136c17685cd03c62f047059155094a12f4862808f1e1101ce07d8f0b000201cc23f84851e0a36842998535033a1a2a039c0fb1e1608d47838f0d0b8e01344d8819d055a36840398468855b3c247868e3318ae072c9fc407381f63c2c242852d009a150478685c7136216140cd878f00e63b2214ac4590aa508d611a84590aa603ec7858009046a150407d8f0b08f214b402689b10b0a06743c78e971b4108d607d8f0b020311e40804195873a382a0c5c1951d0103ee00080fb03163c1411a8f09084a43bc7868f070a5a013423a85450c320a244518ec8846b03ec00092ba83db38ac2c3418b81f600048778f0700ce016402692d90df2143475f84d309da3c347848f0f0a8a18c47748eff1c160bb40cb8da11f2e077c14d8ec91d023b9c0f18bc081f703ec7838f73031507ae773804d1b4218c477f8193858a0d520c5cd3127a21924328851b2a1903ee013818b03263b24296804d096e3c2421380fb03be368423e81c683bf067436d419788fa065a07dc4b71e12137426188231c16064c7648067094a14b40008e810a92077c0f5847d01f507ae7648e81009a050c0da829b05423b9c77f88ff0d9a1b24376900903d20ae478141df884e01340e3c6191e1906560f48ea6832701340c984c30a6612dc7058f09032a3e5c0cd8da11d02066623e8549032f354c73e4195809a000436d8da108fa08ac03781f503ee26dc6d58f0d1eea27420c9c04d1e0a4f44949851b080237e47868ea71d02151c1bf8e6283173c148a78f691e0e11d4080c289013b1514786404d8002061404e8ec9009a36848cf81f704560274764804d1b42467c0cb8e611bf200040c281f7022e08a413a8e4881f3005413f8180809b013478581850db6027476480f90ba2040429f804b002a0412080c04d1e160614a528e61002a05242c1902281f3013478581850db602747648d3101f239840258015020204160a9814f023a14da080c6831e7e08b40fc906a81f30274764818b1f023a02026c04d030a40b4026809d1d920404730906700a20f3c6d080f9030a000408281f71b063dfc1b3822a81f3013404e8ec9000234c407c8185079e419c263890703ee467a082d19f1b4103de000890c809b03dc0268f05030a00048cf80fb921a368207bc0f7030a027476481f702fa00a40c08001002a09fc11440f9832e398207bc09d1d9207dc0c2800101ee05ec869801d1cc2065c0428da081ef03dc07c80fa8203065c6d040fb9cc2027476481f7030a000469890af045246440059023052a1c5409e40f98a62027476481f701ee0134782818500020164114814f080e0cec1ca40f7809a3c140c28001121a01347828015013a3b246d082a500b6467c0cb8fa51cc1013670580e9030a0004258804d08e612047838da1053602141508ee700423bfc16288ff1c7e1b44787872f05da0c42026ce0b009a368425880e901c2470c210404d9c1603e4010804d1dce12c41508eff11fe1b4c3c184f91e1e38fc07b40f9830a000404240f792263c1a070c4d91e190276070809c808712c402140e181c2065473040e1833236840c2804b022e00540a740c9802a054a05dcf09011e402204ec18f1d0101e600a815680e71b0c84d4025a2923a02007c4d51e110006000809d001b3c2c004c5c71e19000678680091e0e000470580251d9203fc00682bf1e11003607f8da1006e003404e8f0b09b20e5c72781051dfe03fc6d0808900ce027478584d9072e038406580c7018634c425284b10bfe17ec7828efd085638c417380730e424114392905d0dae380c73e800f03da3a040c2805b1d4e047c3d8407385760b9c03382ad236608d47738eaf03be0c7c0f681f11d4e047c74040258112019c04e8f0b072e02ec006809d1e1613641cb80251b42040477f82e71dfa03243bf877d20761dd42ff8f09084e12ac9f885a3091a1534753858b03963a02012c09d1e1613641cb80e1004a1dfc25984f6804b00dc1cb905d00bd0036787800d1dfe04046d081051d92019c1cb809d1e16031c0398efb0efe1dec82e80790f3a39f430981eb030a26340c98541004901e61cb80c7207641742328f1f1cfa1504740818503260092039cec9011202747858397017500360448067013a3c2c26c839701c20bb445d877b0ee601cc3d581f11e060c14753400180123c1c78680011e1203dc6d0809d1e163c341cb8079001a3c1203cc4d9007a4c62006cf09011e03e476480fb1dfe019c04e8f0b072e003477e82e70175003602a80f7013a3c2c006800f05a60902007cda12a0e3b9a006c6c70f060032000c09d1e1613641cb80e1000213f2006c397013a3c2c26c8078800303e476480f71b42019c04e8f0b09b20e5c070877f0ef640ec247800d00021eac0078185131a3a9c22f854126d500267868009038e3c241878e0b091f03ec247430f9e1a00240e38f09061e3684080848f9dfe0bb41738f0f0bfe3bf2187c09d1e1613641cb80c90efe077e82e8e76838f027478584d9072e077c3bf877d20ba1dd40e38eff01f604140808e0b1d92368401b805e838f027478582eb1e06071c1878f04838f36142c5858f038e3a9a0efc397013a3c2c07084f70956382c07d94fb1dfd002604e8f0b1e1a13640048e0b01ee03e40648da11d920274785839701c20664000c0610efe1dec82e800d000201da064c397013a) (q (ReplayFast.packedGroup 6 0x3c148cb94a2807f14bc01f87690ebe12d422340ab9e0e0034730804d1e16004c07481d11d4e02847408f0d0b8e135c27190b0814307d47c68f81023e518c8ca409f890e01e40068e61009a03940f381d30b92004c10b80410e163c1481d8e630fba3c1a03ccda101c6004203ac0751d92000469884bb0ab213bc234850d25061a943e4811502dd01d621880eb1ede3682008cf09001a39846d08039009a00440b48f0a8023368400084e9002214340068e610072013425284bb096e382c782848300ee0ab435e81d10dd23a9c012ce6b004900462e2800d1cc2368401c804d00ea1af436187670f1e01c478284830a5e398c008858480e7354c03b40719b4201c4773804d000218c428286291dfe3c3c07682ed28de1b1439790210622382c15b80aa80e30034000805b0a061414021844f0ea243a47f74043898214342d5844e80273c2c074800d1cc200fc02680711e0a11fc2978f1900861b34009812280e33c2c074800d1cc200fc0388f090956135404f86d30f06002427d40718fba01c40808f0a80e33c2c78384d7001a398401f80711d92013478685530b8e52ac6d081a101ed01c6074804d0b9a3c4c3c0870d0382085a02cc00d1cc24ee437586cb095e3592020c42b009e0282008cf070a82542a002c00d1cc20134000801107e60cf47058219056e001405d8706801f003c2148041009e1152020cf0b001e10a42348f0900823684077800d1cc200e42e2804d1f0a433c3bf4041894a12ac22880551c1500f668b90a30f95003e0078e811e0a3c2c23f800d1cc214bc15f8c3e801f00347308f050a5e01342ee81f7001e3e340d087fd01f1003e7828f0b08fe0034730852f0b8a0aec6d0400d801a003c782803d1d02010478580711b8a3684070805880e341446fc85dc8083010478384eb00e201047cc8f0680e30104783800f001a10cc46f830e807b003c782804d00e20464753807300f2368401e818b0d7a1ba415f81e880f301c403c800d001e047446f80c9034e177203cc071006201047b78f0680e700c40208f07001e3c1423f82d280e30104783800f1e0a0034038847f09063c2c6d0804b002a055c2d590510a6e147c7b4407182b60104783800f001a34c40398ea700f201c46d0804b002a055c2d590510a6e1924328950d0bb901c6764800f1e0a00342e2804d000201c402f81b50d861c340f08e0b0122014480f839d02a2053c01382fb017101e678680731d4e00342e2804d0a8e1d5c3798f930f221b0c2c2852d00f236840d380c880f3003c782800d009a000468b8e7d1e16382c2e9901f073a30e4a564073a2823c342a3815b001e3c1400685c5009a3b2403c8da1036a00f402f80730d861e3c2c2852d02a2072462d8057027901e6025828920a201e202fc03d00bd01060078f05001a17140268475008214b407d8e8128761e242718f0c81f70034020800f20a214b4782842308ea01346fc81c71d9101060208e0b01f6075474040fb801e3c1423a85490512056c14a4041801e3c1423a8459039e003c7828475009a37146d08e7d0d7a1d9c7318f0c801f01340078f0701f63c2c6f48e0b04663c240208da1013a065a020c041001e3c1c07d8f0b03be073e74085490aa60a22020c00f1e0e03ec7858de91c1600342e2804d08fa36840ef8f9705360a847408ec91dce3bfc0f18041058a0cf43848f03039e3a9c0fe8158846703ec785842b096e3dac94d93a481f7003c783804d0002135c23c8233062e1dfc3bd905d060a3c2418f8e0b1cfa36846e280c9034e3a04764854903c603ea18fc4bd07390c5e0078f0704660c3c23c84d7001a171418f8da101de0c5c27b431f801e3c1c119830f0192069c76490f1062f12949d2430f802a369a182c479207602749f84233846604060808f06846714cc27a800d006f39d42ee400f801a003c6d08f971ee61772007c00f1ee63c2a007c00f1c1600dc00685c5009a0384a55400f809a37a478583051b4203bc2428233001d0c166f4800d1f2e1772007cde91e1600041ce800d0b8a03bc242800e85a744cc7854059801a17140268058801f129425e800f09ed0ae678782ed1dfd0ab673e80e3223508d631886291dfe3c3c176902083ab045c00a94ac832b12942568deb1c15062e6d0804d00f505966f48e0a81f71d9c374845f0026059202ccd170d8e1e0c3ed8001094a12c40ca400d801a016478280fb1b42120c03792bd157600f495890d50256013400a807b1ece1af436286e90e5e062c5d881d50469062e2a0804d283a05cc8a0818a846b4acc1958eff0c1603b418b41d586663eb47e240fb801a0164958819d1f2e3b2495890d51e0a3c34a0985c91fe22aec0688c65088632da039c5c90b12017a02cc07300b2003403c40738e1e0036095804d0a5a03ec78582351e0e01cc74082ad05723684077800d1362052c0da8b331486080c15f85850f121e3c37486c303d239f4a2490f503a90afe2a38f0c801b03ec00642bb809a345c36387830d861e3c2c287cb0a82102215cc0fb1e1608d478380731d020ab40318f971d9203cc2e681e311b20aec78282b90862009c71b8f08857703ec78582351e0e01cc74082ad1f2e3b242e688d903c603cc031842905730a8471f8eff1e1e22ec26d82ed0d690ab6031800108fe12147828da105360a8486c8f971dce3bfc7878ec901ea) (ReplayFast.packedGroup 6 0x347308f05008e003c784842500263c2c253852f08fe111c3ae86e9000a3b240268009135606847408e6b1e190026782800f1e12004c785847f001a129ca298a1d001230d2009c0111ee6004a00bd205232240e2009c01109d60014764800f001a39840268f050a5e004c74081f703423e0487e902d143a450c70589530396074475340139e0a00440028ec91a620a6c77380131c1601246f587131d96005431782d5077610e43788f6880270034730810f00c6003c7848425008e023c0208013002d01060078f09084a12b40068e610a5e011c0208449021e013412a813f00261b9a020c76300271cbc11a40118082004478380051d92003c784800d1cc201340098f0b00a63e046d08d7d007203bc0394053800a3b240088f070b8a02e40098f0b001e3c2478384dd1b4235f401240138082004478380051d92003c784800d1cc2013402985c50ba23c340098059034236840cb847d1c164fc46f4876d1e0a1e3c8de4059800a3b240fb800f1e120034730804d000208a40c0817b26d2463c8a181211d4e247c2c781f28027014c0088d3100b2004c0028ec900a6000400881f700b208a4006800b0ba239848c7934110420a2a02cc0051d9201040088f07034205cc6d0847d0511014e02080051d9200440078f091e0e109c0068e61009a00047c08da10072065c23e8e0b27e202dc6f4876d0ebe3c143c793ed0a5e12942c39269028d010604e8f06807f02a4705401386b2004a012c0051d92003c784800d1cc2013401c80ef007a01dc78286c70f0613dc25284ab1bbe382a009c00d1c4e001476481f7001e39840268001045206049b5800b1d4e51f48118955037a273a008c011001e3c2478380130dd61dd475a858b1e1a163c75380051d9207d47fe40139e0e3a040068e61021e01343708f0c802300347308e81021e003c7848f0709ba013425280131e0a12b47058deb108a004478640139d02004c7858f07004a382c0208da11e1a07c402980e7007d014e2a4800d1cc2043c0078f0909ba023c02680590ed501060078f09009a0662012c053002712940078f09000a3b2425584a71c16377c7824005800200140098e0b004a3c1402084a522a9010600280131c1600947828f0d1e16172c101804100c2019c6d08f07205a17744969317070a034449340419e1a001478585cb01e6003c78484df03ce023c86280050026382c0128f050082017c86c8f0f05da0bcc77f8d3d1df9017e0028f0b1e0e11e40078f09084e40ec0028f0b013a0312020c0051e1a3c2c2e580f3001e3c243bf8f84804b00140098e0b1e1a3c2c2e5800f1e12137c0f3800d1cc2013421284a7007a368423f8015008e10f407984f70efe1e043b0870d088e085c09c84131665001602c800f1e1200147828f0d09be079c047800d1cc200946d080751d4e017c2c581cb0081017e0078f091e1a0014782808f09be079c02c80251b42109402f85c10f3e1dd403c405f8a82151402f4079832a123203ac111039a163c39386f71c79017ea2a8f0680b318c431482b8800b0014740800d1cc23c3403c93b90dda1c2c02f804d00ea02d43bb85c5001e3c2400080591c16130c860850d064213b415c40759e1a00147408079001a3984087800f1e12137c0f3808f009a1dac44a80e500e901e62a0854d00f100160028da100fe3a9c0fd809301d600347308039001e3c2478684df03ce023c026800121260b9406f84ed1e1e0bb43188efe80ff36840068e61001e3c241b88f0c800b017c0078f091e1a137c0068e610b9201fc00281351d4d001604980051ee63c1a002cf0d0b92017c0078f0909be079c047804d0002019c14d82a11dce3bfc078800520223c0c17690611e1d01fe2a0854500f3366478340759c163bfc19090c080bf003473081d302c901060068e610a5e080c0078f09009a3a040d8810f205a010470540539bd23c2a020c4ad1a5100fe1508efe804b018424180eb1ff2017a009c00d1cc2074c00940118dc2153437987712205003e020803f1c1600440248f0d004a3a9c0068e61009a000405484bb097a514c7858f0508fe171c29780530b0a15042a3800f1d0201fc7c081cd1d91014e2e384d908fe012400080a9094a00347308111009a1e2c3c4878d200a1ba43bf90e51cd613dc0e68e8101ea3b248878efe808300fc705801100923c340068e6100023c1c2a280a9094a12ec25e8f0b1e0a1eec6a093ec80233c3401f8e0b090e3684008807901da3c2c77f84bb00ea014c783847d0a8a0034730804d1bd204f4782852f03da398a012cf0d004a00fc705848700823c2c03c800d1cc237ac25e8f0528a614bc23f8a3c804b00fc705848700823c2c03c85c709b200347308deb094a12f4782847f013e13dc3bf86ed0049027e0208f0b007e382c24380791bd612f4782847f001a398402384a50e26171c26c81b9009a02cc05880f301ea3b2477f80a1059e403c7408efd1dce151c11c82690d561e4a03ccda101de0042020c03f1c16121c0008d3109763c3402085991bd6397c6d0801101da03ac77f8ec9081a0b647bb904c808300fc9f58e0a807f00fc764809f1e1900fe01f848700f23c3201fc7dd001a3c1c01f8f0500823c2c23c80aa807f3c1c05c8e810a920034730842308ea00fc0558e6909ca075a05cc00d1cc2013400081f70342021400e804f02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e40289297012310a46ba854280a303e402a814b019a0f3c6f581b5028611840288091022a146c32a81230aa208041a280348247153c6bf40cd919203e41ce931f08c20f3c6f5812320a2150c0668299027a4d7c0678ee115c5048e07c80c5033e047694b84290aa501566f58091119203e409180c5232e047401490e91bd2015498f80350852150c0118299027a4d7a091d1911bd603e40919147232d048e6f5822d024604142a1810b0fea03f48774123845a37ac048943521d237a402a9155006a031c214817b1d4a04866ba807a820b02bc06890ec819b041423f80cc823f0454010914d0d6504160828d96823b1f148cb4119864a090c776410f806617a4158811c81f73fd482991a922aa37f416f40f99c1a005407c834301f6053c07d8051021d03ee07d811900aa465a08ec603050a181a08cc0fb021f045418940fb81f2193ca288e0d01f20d041a18035002a146c1838429109103e607c88750bce17a400a8673022a19548cb80fb02ee043c1e8803500aa0c4a087ce931d6103ee7c4887481f319cc00a88750bd2179c07c832101f5041624280cc81f7045428d865511de376407d410198ba01ec59b8c65104a291a07dc8ef047e376c5cc814e81f3146c6f340af830602ba07bccaf13ba15d4672400d883a003419440f3a61619b466f40e58a82338c2db80e4809714fc02580b8812f115402a82e2805300a4a1a403f87761a0c08a867d02c6358c01f83af08e100fe1dd822d007e025ca2d850509e5025e1dd867d045a025c47e40d581aa335a04bc03f0c52025a06ac62719d1025e33e868302c618043268902807f03542ff82cd056200fc04b80f3051e19f41dd86ad1ac608b43418163050220fc91b81e5120503ce1dd822d1ac617fc16a80f3059a0a94055929b0bfe19f41dd8d63045a1a0c0b180ab086e240a079c68301fe1a2c486851d220210da06ac0d5077619f434185d50459035601f83bb045a213c9f59308807f025c1dd867d0d5a358c116868302c60454168904f04be099c6f78e07053200fc4278f6b017100fe14382531aea0a240378543265e01f41c686031bf2183c06a849b007d03be11185072769039e073806e81db159c14440eb80f2039e2be80e681d301ec2b7828881cf4a7403c40e58b6629c2071c6a104f24452070c62101be1a6417e8632819b366c2418ee481934f540e6907a805300bc0148ac50e1d031600a83ac8177527490040b9820a14fa03dc079205602e44ce8275009201bc4db89b501a20fa43e78e8f0e8e094c03d40b9936a02e4026806f136e0fa43eb87590e7e0f1484240b980de26dc00a8e8f009102de2bf8579001102d62d6817481670e8c1ed40b186160512055c6a50275028688e838e813f04e40de92ab2311027609792a280ff31946388a4717d6083c415407980f20d1c6358c690cb619dc74792290fae094c0958a45027a383c39d812f0b5e2f9c4d9918f11b63d7203dc6a7284a0a9c87b83c100ed01e600a8b3480ef0e7c978406796de01d40338b6a80eb2db4039c07316de2dec3eb87590f9a3d7c5b88663164a01c415b887710f63ce43a18fed22e20fd430886131f7d01ce5b78b6b0ff60342038ca930c162daa033cd510c162a4c35383bb0cd64ad2031c1251589018613987f90d420184780821f1d1a089c9cb80de80c3169406d8061276613a409340618d42036c2d2812709e2132c34e864107fd017e13f8c26807300e45524059825e29da029c7eb04fd013e2528146809b0054024c989130e00460ae80490022262a024c04d12f20f243ef90970092080c4c185b5130a34742ce4049809a012430788530b390136027804d1305013e0688e83131617f41e087df0b6a25ec4c285770f6e25fa026c3bb0d4e0d7c2ce40499312003c4bc4047995e15e462e403f8ffe1f643e787cd0e663d7c40092a9001e2f8a01ec6a50ba2006c319403986a62f4a018c027173d00967ff8526802f30b467e820f1505004e1f0869f0c660dcc71640118ff626240688986801332dc0028008801f0f243a14005996e0014601800f0ff632e2007c73f07921f7c0f3874307d21f5c3ac83f511e2223427388f51185001665a8cb70cba19dc3e780050e8e1ccc4468ad9066a41bc1299425054e0ec41e085fc801b07e4a36400981a232ca002c015169d00060048da100263c14241800100263c140028ec9001e3c240068e61232e14bc00884ad1c161294623876504190046000804d001a004c8cb8e611e0a14bc4d58009036605b44fa800f1e123c3426f84251b4200e4223875d0eb612342d1858b1ec23a9a000c01100023c32008c0131e0a00242418da08003003473080091b4200e4026807b001e3c2426f80010022005c238803100263c1421280051d921af43ad848d0b46162c1f68ea68003004400b84710042004c782800f1e12000425284ad007d005e0098f0500123684008800f1e1201342758f0b1e1a120468b803d05121af42d987a08027004c785800f1e12004486c8f0f09c200246d084851e1a171c012401380120044000801300e243ba009c001002234dc7058d9909d60014764800d094a005c84f8012808304440e880cc802707ac004c011001200147648001009e02140d08e81057e0034730810f001e3c240098f0b09aa023c02690d905423c3c77f82ed01ea1dac0f88f0c8013) (ReplayFast.packedGroup 6 0x12419a808913ba25740de808d061a41e2047c3c1278e0cda046c08913ba25740de869f002a01241f8880b002641cc1b080af0e55022e04489dd002a01241f883c912ba06f489d908d23124bac20f80af20461cd44eb408993ce26fc044837713d902263f7801500920fc404590231c8a0224057408b802a01244ae873b0fd20fc404489e3015e1ef46c589d701f22662044c0a317d901b606286fb1ad1012e3018ec30d3a4ab2005c04b00161f3c036400b819600543a3800b011602348d19015076a222410888588017012c005806da4ea115a005c0ad0f9e023c00a874700da118c07d87470096002c068406d8e8e1bfc044806d1cfe21aa036c04b01a21d1c37f808b011a032c408806d0c160ed41d0864b1079032e3a38e7e8113022c044888111f245b4418408f8f9e005404787cf0e8e005406e82530e6603fc07d80cd062a032a07fc04b01a22274937888081bb1d1c025808f01f6034435380dc81f739fc44040dd80960334335813c819b1d1c1dd800b8c16002a047c7950e8e39fc04740cb80961f3c3a38e7f00ce1bfc0458089011a20440ec83b7076a082419883c100924b142b38870811f022c047886b22be21ca005c08b0112023473f883d053a0e649ff800b0482384c7558ff702b102b600a804b08ae1b9405640c38d764212060c60b00f102b673f885e810b005403a404b906e012c45e80851262458437e90570185021604289010caa012c05689210f9200541df80ad124224f405180c0810b20dc00a8085110902b6352883701160224065879b0e0a0764101942f120245b405640cb8096022c047915f0b2e240428785150b562454a178f570a4a513c8c1822881231d342bd406d811602248b681db02620122025c04b00da0eec3db890101221d2c1dd806d0d52022c044808d1cfe0ed41db888507820ce432b88a104ee0e64894800b135a105c80782cb1be1024641b806d0d52022c04780890e061e648b6915f110a203c490406d815a023c0458091124201b4480915f0f361c14044916d106d030e73f80ac80db030c404808b01120e9c4428837019601b40ec40cb92620244490808b011e032c2e485948197030c40483a7110a1e6c3a68e7e8187005449880911242221441288368123024441b40c18c1223a2048c091015b005444240918122012e0258854812302142318900810b022c044916d00db1bf482b8e7e8097182c49e400d9c7e061a001c32b001a00ac02585030a0a142c0018cef1dda21341e3404b9fce1a9c319824f0652176a001c00d0056150c0d6818506561a9c31485030a0a142c025829b0db6021489a801d0006432450e81c48007021400f813d226a02b420a8fb1067e0a4c13680032985012e195800d035a18a4281850500960a940a0836c809700ac1488f590c060cfc32185e901821054402884f089d00360c2800d00964ac402ac51100d9012e1958329083a07e411580c304fe4ac4018c0f90a3606b4424400d830a0cac958800d06521074248810706c63fd2006c1850a864ac4195800d00b61a9c7ce81ad00963f9c29c890300aa122433d80308097061428d92d506da14cc0f7400d801a0244486804a8123040c07f83631fea105202dc655256101562a183ff06561a9c8358cef0d02122411f83eb054a0a0406e830921223e641469073252e2012028c3d711b9010e83d80668083461c94b4023a45e001e07c800700461c6408e8007004604ac02888c901f241446e0822d029606a4949804101a201e402188f30afa322a020c28311262b8c02085b5266629bc5e3928516cd0106a42867500b63a6a011c02300a20454190939a8047008c0039297085e4a6429a81150caa10ec34240238046001c07c9051020a010402a80cf00b7182402bca4f17f6083c6474055a526052c07c81150caa04f40878e93053637640da836d0a9e0d12021c55908ce0db2020c07901a23194523820f17d5008e00380f90082010c03c86090045010e94c9051008613a428681030fba1fd2021c0431dad01060288e01000e03e476a80411dae12ac0118043808611e476940439dae010c23f8ed0808710a494b40419daa01447008007119203e408a80411da60e248778109263e040c1718ecf1b26015c8638ed1095a1e5c06884831875010676a80511c02001c07c811508b2010423394a48083116432a862f0a6a3b443fa84ad004701e40688c3a800f464402888c901f2465c8d59435000e3d84011855300b60152011d197286a46ac28d80f900a246440038f610a7243a4464817b008608bc02d92250046010424f81b68047150c11780cb034a008c25c84ed0c01016e696822f085213ac229805b027a4d7c45a8ee114ed010e8cb94350a3603e402891912356001c0bd8f6121d21d4429c88c90122069445680430852114c193811e808704542a18023008604249cd402387ce185c4e280228123465c8d58e31286a146c07c80512322001c0bd90e90ea201046e08e1f0462547408f8091088901068cb943523563d8446480f9022a150440980fb138a3acc7678f2d1e5239b470b85c909be0102003c0db25b238c402a817126d204140fb80c51026393476b8ed91c023a640038ed480ab3dc42a940519bd603e402a83cf073a118406380cd00a2434c0909051020a042c2a14121a52e06fc214812080a3015406684611bd6)) (q (ReplayFast.packedGroup 6 0x344434086550cae05242a0831b1a12045c0aa91c71a0e0b8c68782c5236a003a0a4c6551385016e689867f0cf219540d1819f0bb2052c68440098cf219fc32086550c8a1754004815b0aaa4352004c07b00b6002469f80f51a21016e68c86790cfe175403d86330c821954322800f21aa353486c8550801319e433f85d50caa195c03c8d1b1a1605243c0870d001205fc684805b02a505fe32a814b8636150486a405b80f6067c0cd8cc6801319542e380090cae01d46858d1300b6068c0cf8d0d1a12079c09c876e8293171c26c865509fa13ec242847f094a51ea080c1a91a2503b6306811c81d30bb412d40c1801e19540718d32815b350c2618d1e80f70a8403d407f8a8219546e280ac80f70a7c68986311a9201e6242800e80df11a41c58de0801f01fc2358079018204040a5860900de01ec4f88a3b14561414007407b80fe0304080814b017e01bc03c86090fae0054074850500f62a2439d8aa881d32cb439d8bdc80f701fc03c80e900f602fc3e7801501da003e352921b00fe183c007410b852e3472076c6a500f222a458d8bdd102e48dc0a4812080df01e403f80bf0fae1d64037810b00fe02fc3eb801502fe03b4033873b17c903b603f80bf0fae1d64806807f017e1f3c00a8b1b102e048407c80ec82ff005440c8a05145605b632d800a829701bc03f80c11592292403c80bf0f9e00547e88817223203e44718609092e10fc35280e90a0a052c03d410182020eec03f807900561a9c05f87cf002a18240b68067148630d440b866b001105b603f80ed020200ac07c810d00564ac2086c3250fd61a9c1d08e3519de3bb41eb822100a20bfca0592790c9a3624877919c820301fc0378079018200ac05f87cf002a2a245648ac313e2205c9148abd025e01ec70680ec80ff150c03f806f18e204345238c65002a2cdc62e8b4d0202311c706854b051104360b68c3b00de04343f08beb18e2005459b80c1158e04a491b8a470c1e1cec0bf410d802a2cdc0608ac700fe31741dd8325093a1edc623853b10c60bc4154407f91ae36e4037810d01461f1c03f828882db182403c413580de05b4071c577026903862d686a10c36141483980e3065a03820bec13d04a605d671280be82db1a848b480ab8cde19c40b681750156034400a856116b505d6055816d0ce219bc06881751776298c09c8dc6815702ac0bac16d0abe01ba055c66f020e335c3048c810b5a1a8430d8505015618cc037838306b905c6398926e82db05c40b68129020e01846578671176a19bc652801516a632ec2f18a410e6249c20b8c0150cde041c030816d250e19645a98671176a0ccc6578cbb0252178c3d98749194a29043988a5b037a40540908411214e02220b6c6710cde03441e5416b827a498451141078cde4352043c10702da100c04386a302d6087c2ab416b820e05aa02cca7700b24e84672410782da103c083836280b30164033416f856645f20b6c01502da012c001808882db0884112816b8d46186c93c816d02d640e20b6c89f105a47640b040978b56203446f406ba3da025a025c04b02da01ac41686a301a23f9c55d80e7231e1c4434186d8811f2724928919122e5012e0b683ab06561a8c4168fe7011e012c34186d902c1012e0b683ab06561a8c4168fe7011e0f7c09f861b0d821a5c87f86470c821a143198d89027a0a1c025406b8656231c853822500d61a0c462869506f905b6037882d01a223248b941699f3637d40e191c082cb250c0b340e581ca338c1578a6882c719a463f415da0de019a0accc9d00ce16d40078b2282af02fc3e78733268641bc2b9806682a315f42b88cae828f1c0c7e3412d99aa051c09689d5025202fc3e78733002a2d7483d812f14c904b60a38129017e1f3c00a8b5d14ca205c6518c4b02520dd409689110d4a14140a5d23702930a5c9da414781a204a2096cae70c163352090d2b3180e302400a8b1f0476302460280d1180a005458f825504b22ab45ef8321180e302432e85e311560d9405f87cf0faa1ccc3da860917de141491b83630c1e28bc605874309fe17d409683d508b604820a2c69f24b104fe1ee862325ad04d62be8008817f02fc33b865d0cbe0fa466e80bf0cee19741f481351a0104ee8288141027904d633b865d07d231bc2bb860b198203e458140bf883602fc33b865d06e902fe09a813b01f20fa405f857d12ce01e205fc0bf19ed04ee1f492bc826b04d409d80090aee01ba09dc3e90ae615f488c4135826a15f4037413581f219dc32e8cf30c162bda090c121115d002e00586b68263002c38d41278016380a091c00b0da9048600586ae823f002c36f411d801640ca087c39f000503a603780150fb21f3c399810f01d206140a4907a81d3061400a869b01d1043e00a810f030a0aaa087c60b030a005454480f91fa5042e5548ac9158640344f841099a0629f43778cf4820b11042374091812243da081c06f019503fe00a92fe81f72b5c3058caa81bb15cc09c8d7a819b389433b40cb98be33ac06589df0b0633c2065c0cb19e224942bb857d0ad632c46738ccb01660922065c0d119e102b618d8d24811f023c6ea8f82811f0cbc413408d9a06018467a408b997615e403c408997da279c04489a50d4e022c32a85af1f3a1062045d2b1011226945f689e704ba1062044cbed011627b430d808f002a) (ReplayFast.packedGroup 6 0x126023800f01c600241ab404787761edc068800f064a231c4e4403f8aee32f2008c0d104ea003c00885830afa15ac2bb804900ce2d6c5a888db027500461958275001e0eec2c1857d0092231c033400b8022002c21a401180e61a940048011001601cc00a8b6712460cd46748609190e0c8c08a8cc9001204a43348323022a14142f1800f246e117430782970f7e4ed49434011801600fc044400b808e04d403280c9002202fc06587b900ca00440648047026a032c03985c504d620a40058a6c802302fc3e780c9008e00445188121102e3062064c01516ca00540238011164604d4065807301a202fc3eb86090eb22cfc28285ad24d6207a023c01500e6011c06880bf0f9e032409e825325fe1ccc3d79207069604ac31d80d7143903269178072815b1f5c3ac87cf0e8e207c84294b52599011e00a8b6514da01cc03280bf0fae004460c803f13b6247439d8d71019500fe007858319d21e9c06680ad0022160c60d8207019204bc0398047030a39140658843007e3472066c5830869032600a858316cd011e2c18046815b160c5374073802201cc60b8c1b0ae6048460c80650c162ac407c8c0d00ff1594007407380e633941358a6b002a019c05680cb0c36019405f93c70f9e0f04399874700fd02b60398ce514d6005403380650f7202fa04dc577001d01ce00a8073141a2d9c107873f0afa040a039c07314de083c674809b105639143048cc9025604e46439205195d026e065810311921594664407380ca01cc4148a6d013604d40b680ca8137019405f87cd1ebe29b430589f701f2297c3de856b020501ce05f87d70eb21ee47e7821101950196008802f01a22f12008c01100ca01cc576860b19c10196015806480e701cc02580cb015a026c09e82531d1d026e917809a815b002404d86a9077600545b28f6301fd026e008891b002a019c0328073017e1f347af804b019617f41e083d907ae3f743078e8f22a2094c2664011801202b41dd80110b8a019403980bf0f9e1ccc02580cb002a032439685b7013633143a2921d0c1216bc63d40c9815a004403280730096032c3ef83c119de0e8497a40ad802201cc056856715c102b600880730c16159c6624011815a1c8c06480110b5e01cc02580cb28d648a2064c0ad00e615cc07d40ad8012004403280730096032c32d83bb0fd6033412986a7064a1a1409e8fc12382131c25f84c501a618741cf805120d500462e2801500ca01cc5b2860b15220e7c001810d0021026e34393a901c901ee79a8daf08ee3cea039c065002a10d41dd8073064a1274087808880e710d40328e8319d210d41dd86a700e61824643866b01ed01ce21a8065002a2d9c5378ce501960c9435383bb074233bc77683c1040601cc6578e0d19920244153866b06b501ce09c81dc80cb01cc0328ce900f633940a8800e80f74c0c304825d190d0196039806501a22f145368cab06660372039c06500e603445e2804b01963f2c1f4807b04a61f3ca128747129901ee577804b01963f2c1f487cf05821d1ca26407399d24c0c1dd86a70cd61e9a032c01516ce03445b2402f86ca0344017813d04a6019400a8fcb164d00be1b280d100ca01cc608922f048d007e56285e9005e007c2d686a1221203bc0a6862102de037a039c00900ca0d940688015146a10e41918c1f0ae601cc090802f0b5e146c2c692010ca63062039c8b70ae616040908fff13450196032813500e616bc03d8009002a10e4900407b8012019409a80730b5e0d94068920100f61414073407b802a0d8c19083be80e7019409a809b11920d9409e80ad04a6005403d80d11f9601cc05bc56716b502b630d8061062a0b44126833e813704f40328015204e49cc129836501a21a7c30d82991182003c0a091331f960a6c5088a951686026c36740658cc20054910806506ca03445bb8a7f0cc21ccc3a38a9b00ff03248b8407b86ca034433086770f9e1d1c03d8dc7227e29ea03dc365002a03445b940658cc20f3403d86770e861f7c8b887cd0fae139c0f3873d0eb20fd417680f10c2a1d3c3d1811f024e01941b7407b86ca01ec03f907f262101fe00a83cd06ca034433087430fbe45c430986110406079c0788d1d027a094c7e58b4310fe03b203dc0d1079a198433b87df0f9e1f343eb87331ebe1d6403d928d0b6a29b408d816b002a284203dc6610cee1f5c3ac83cd0e8618443098a73108e0fd41058205124e198433b87cf0e660214952811c80d7035453e40098202003c035800900f619546a58d3905da02dc6a4807f1a8a11d46a1829b089e34bc252825b015901fe05b8d4928aa0024320864500fe155205bc00f08f211fc6a280b71a8501ae035810185460022060c2e904b502de0048655292501ae3148d4900d6016c6a2406ba1b2350c23f800e80b711e400740098c8219543228009001e016c2a88d150b42113a02dc00f016e016c004865509d601ac282844f0906515433c867f0bb2190432a86570c8a15042aa831b0346349c91e8f9880d7016c03580b7001e190432a864509064ac486a817f0aaa067c693406b80f61a0432a842922f647b403580c102fe348205bc00900b601ec69c8655001e120c23e8d431a8a113c84f84a50a0a02b469780b70325016e33f86410cf219543228d1b00b6342c2aa854702920c6c68490d50202176202dc05b00f6))) (q (q (ReplayFast.packedGroup 6 0x13400a80d1017e1f347af800f00e215ac5b0407180e215ac0094071a2d61cfc470872c80db02fc3e68f5f008a024c04a8e93113e201c4458861017a10e435c404d81a2013402240498e86479c3078048809b0eec18e88ef073e0054353906b00060f641eb804d1b121b6417f9278808b01b40688015005601140458070808b01b4068860b005601142fb406982fa0342022c0d1017e1f3c3998045280604f2022c0d1017e1f3c399806928060112034c5af00da0344015801500a90116252806d01a2012c05f80450c1600ac195839f0cb61f347af8e351c1a01a403e868d1dee1f7c78d860f07820be412d85ef24f238842618f36808b182c00a806d01a20e7c00180bf0faa1ed43e787470e661f340258a9912ee41ec8378253160627fc09e865d0bc64ea4022800f035a2b7c13794650bf211745754045808a0d94000817922ca43dc0dc8111078204c499f85e522ae4f2c28b800a813b166c00540919b56002a036c06d011715f4007406d80da00541df80dd002a034409e8253017e1f3c399906f073501b6068808b002a01b2045c60b13f22acc06880bf0fae1d643e787470e660ee42d7801500e20efc5d680bb15f501f60058af30b6a4be2032c4d10e2636a202fc01100ca017c11283a3043a05cc177885080db182c05f87cf0f0a1ccc033800507f227e2032c06500d7038c00740659c1a004202fc0111c1a04d2024c8530015007e00f8049184e01b402f8225214e019200fc06d0092309c67a801f011201ac53e88250016118c050406b80da007c0448a7d013a04da00fc01f00d601f40058cf51a06335c036854b14f901f60358cd719ea0124613807d08c6157465d407d826e33d40358cd7003e340c0368049184e16a407283bb15fa022c5e983a101220f0404f87e31de2183c24d918d0c0a0c0403e409f94fa01b439993a90e2e32ea048d07101221f8c1608e088117007c681806d07a63c8c04887e3054e1d1c47d80bc80d701ac5e9801f0212002c2918d0307a601b455d85a7235604ac076406b9c1a2aea024c04900d9019668e81368093007c045800b07e2340c0248a7d019e437a024c01f0116002c1f88d0314fa03540de8afd01860b1c89d401f803e022400a8b751192017c024401f80ca03bc613801516ea0cd400f806b07820f0c9f2867117a501ae07780cf002a2dd461383f700d646b200fc01f026d019653e80650d42018404f800a80cb007c53e8061001606f435080ef184e00545ba893f1ae2186c5e982130786032200fc0650d4229f4030800b013e019449f801e80cb33d403280f10a3a29f42d4801516ea03bc61380bb077e01ac83d81470e7103c62d480ef19ea005465d80bb077e04542ae8cd680cb002c0778cf5002a2dd453e80cf00ca42dc0958cbb0b5e463c007856519ad027e00a8b75197602ac04f40ef8c3649e400788c919ae03c428280ee81e304dc19283bb127e0d8c31280871dda4ff40b080fd273503be2b28cf481330a64001408b87e2340c2ad808b19ae026467a80cf105502663328a7d002a2dd404c941f0372032204cca7d16ea1cec3f483350a1e147431f8cbb27521cc482b82708117022c04c8afc8193039c8c4939d1975026630687c71925022e68183f10ab601b41f8806b231239140dc93bb019d01ae1f88a7d127e04ac09c8cbb011633d40118e27235616ac32488b900d5022e53e8139197604ac1f88939041e022c39887390e663ef43d4875307ee0fec17591ab0016023466b85b30b22422c2b285cf09aa06ec07a84a9024502369028006811729f409c8cbb025646ac53e820f001606f4837908d04a6340c4648cd727b616cc28a879b112e1d643a6809907f6406c8b2405f93ce29f4045805f001616ac097907b037a4e843988739040e3ef482b8703184e45940ed871d0586335c57e8fcd01923ae202fc08b0b8a279c53e812f068e24fc046907b0e621ccc6c3875317a6372c3c3805e8117022c4f3409d866a04bc1a687390e0633d4412809d001606e48f88dab0a7903b67a6918881ab1a1c0058a7d01aa309c1e48023197606f403680e782724622061c0c31e9101b600a8b748027004c5f886091821004e6098011116230443058aaf00da186c190801280db00545908c13182a48a4608806d0bc604b2036c06d0256304c1d480151642004405f87cf01ce0d243e0850f1c4e1f0a073cc13002a2c840ba801080db32a40074009801201b2072c0090e89037e00483fc8033002400c40dd80120c8a06bc0092301034e004885a819b00247b140cb801218ba064c0091f3d023e004868480e7019c50a93db16bd019653e80cf27422dd2024ccf50ad2335a023c0090c9a0b72020c61f16a900fe2d4800a80230344008802f0022005401f800f001215f42b58bcb177616ac21c9180807f0044007802f0aee2eca008c03f002203440078583011e265c0958dc6807f011c024851d007e009c949804123550126023800f1036038a023c00f008e038c46d803e808f00fc46d803f0b5e00440078047231e04ac00580d1009615f467b8a73281a06f48c4404781a203aa01fc275008e0044068800f027a094c0a080490ad615dc01f8065177641445d940659fd249ba01fc275008e04f481380d10096003c01f89af19b10126023800f0afa1cda023c01101a2003c0238049027a094c2be8fcb1795) (ReplayFast.packedGroup 6 0x1fac17f400d80b209d400783bb0fd60c9435380890006100c07b830301324704816801d0c660394335861b0c3a3fd4891889b01520e74010800c803b016413a8089000602648e0902d08060eec35380fd011e19ac76092d9015200740bd8754813309d404c808880b34ff467780590756424407a40f78532509207accef27fa0eac0b44059a7fa086c044820308c609d4007857f00b103ce304809480b30164033402580660092078c609003d03be3f1869080030004a4f401f8002007a039c00100e503b6000826280b3000402c408980020222075c00101e5015e000805681d300041a74039800200e2057c001015d005e000801681c700043e840d5800204a2068c001035d033e0008112819b000428c40c980020da2061c001055103060008380817f000409b40bd8002408a05dc001298902e6000944a816f000495040ad8002220a053c001194902960008cd0814300045af409f800231da04dc0011751025e0008ad0812b00045a3409380023202045c00117f502160008c8e81030004527407d800229da03dc00113f901d60008b2880e300045a9406d80022b72035c001156d01a60008b0480cb000461640638002326a02fc00119bd01760008cfc80ab00045be404f80022a92024c001146d011e0008a82808b0004574402f80022a5a014c0011429009e0008a668023000451340058002182c00f40018092009c0178045027a00440028d1d00022b1405980ea800301240138001008e001441988b7041e24a2013c02f008a04f40088049074616bc023805f009e112c22680271f2e068401485390c9209944038492804f00bc022813d0b5e012402f8027009e11346ff83ef00220e8c0078055054a18c46ba4055808a04f4008804900be09f402a404f805e011409e85af009e0e0c00883a306da003a027c045027a00bc2d780270e2602041f7805c800300bc022813d00220e8c00785af004e3b1470683831da6013c03287f50c5218c438982911db63b3470082370001013e0228ec5001e013c013806911321c4c14882a100c501a60228ec5009e009c314863121823b6c76680e91c010126002804924a1018e7008ecd01820002024c045027a1a940138047002a0efc0664045808a004400a802f0d36009c813846d05360a640078d7506da14142b640458022094c00780bf0f9e1ccc0028015008a41bc5084045817e1f3c3eb8759008a00140178049025e15f44f08e0d25390126023857d0109011639986ff008e0014013801506a228445938a95200202148ae921e804f00440138671064205141b14027805e009c6318047000a009c09e802f002202fc3e78733000e099c12f8253002a002c1d280630b560114250812b06a228445ad804916ed018e0178047000a009c00380ea808b009c01783150d4a011404b8606804f00bc00880f9004e003c0029172804f00bc00880f9004e097c02ac02f001e00142b5890b1589009e017801101f2003c002917300aa00bc013801101f2003c002856b01d6242c092840480bb00bc013800f002216bc00a938b27a214fc05c86490a420e8c132819d06d90156017801101f2003c002805d22e5014e25b91a08097147400540478096002c0178717002a00441cf80030656011c01794cf1c6a43748d5404b80aa00441cf80470096018c38983930b1600bc00285af001e014c7068701070617c4860807a80c701a4023800500c627ea034c055002202fc3e78795073e011c0178015000a018c001897315ea4f6c7068ae480c700441cf832b0b160154025802f000a014c70687011e360b247104053800a4942023c011008e094c1dd802f111e04f2023c047214e02fc3e78733005e03e400a800502ba41bc05b4047805e03e400a8052805f001404d8063008e00bc5d94047813604d405f8015008e018e035805580560042026c64d1091012605f87cf0f2a0f8a023c005197a04845a887b914b10116168813c806b1f1c00540058c1203440028035008a0134023805508c6005400580d1017e1f3c3ca8035008a03e4002804916922cf41f18a0680ab04f412980f917fa2fc47478b1d077a3dec18a899f0ad22fd2026c047000a005402580491639011e0238049800a01a2023c047009200540028b4908360342024c047000a034405f87d70eb200545a48067014e281a023c3f1000a00d4022800707d21f343eb8f5f0eb2011c17a801500ce1ef459e404787d20cd40568e8e806b034400780bf0f9e1ccc0028015027a094c02385770069011e8378104806b356c944400581a202fc3e78035000a094c7044005808a0c841308005008e042c91b404781a20114002806b064209840314005a45e03440238035068e00142d78054808f011406883bb04ba1fac19291c101ca50947e084c5049601066c78e3505fd001609a8035068e0344020813312be00141e48048800b25640024041806a034424580be806b0054022803501461f1c16b403581a2011400a804d00da1fec0928071022a439c02380352292214201ac04501a20054026806d0ff601c408a90e701ba01d407c812500fa0a9c02081590092183c1e08d770ce600d473d838702ee31341c8404180ea02fc3e7800b0e8e15cc020407d8de2034400a804d00da0114190807101f2045416f80dd05b6029403a82531e9639ec0ab838702ee0124626932080e3)) (q (ReplayFast.packedGroup 6 0x406a400b8052006401283c9256500063318015000a00a400c8025003e182c000800b0d221f8c3f487330e8e1d64837907b21ee02ec1fa881f04aa438a005c1b9001616d40de807c80030054002833500520064012801d07661d243a68fb30fd200048388167006a003a014c0250dc6007a012c01f0c161fcc06e8505004a01b402b8d1d01120a5c01e402581ba1fcc08a92370216270a011c1bd01cd003e0528027014e017c7bc8012800300040214007813e04e40404003801e0064014800f022a000c0118007011a454c8a7844b02863a4c7a540238006003c12f831d022a23bc5628074801f000c00791910046005410a40238006003c8c885ab1b9e41441228141204e37b4120851b016a181c7cc84b7006d003e00e801f0062146c03a80cf0c1600fc011804e800701d400a800f000610e4902812b003e007401880dd019e182c012804e8007000c0078007022a0f44046914f00823ffa012c60b000a01ac034928500f5003e001801d004a13d400f80310a360064617800f007201d4067860b007e008e03486ef00f5003e00183ab004a13d4007807500b6453c77982a121b2363a007c02500f23672001c029000600540148019004a13d400f802f00ea49e402c82a3001e182c066400f8b5e006400e803101be008c71f806700aa36440078ec680cf36540078ede80b31a9c205866a805f020c014c0150062031400e825107ce10e4017822d005100be06e9006804b00540124029815e3b3a012c02500ea00bc2d784390195009603a80230b5e00bc0188025229e463c26184b7003214241bc869325be180431682ff206a20d2012c0750b5e00bc00f80190a0a182c014802480830f44158869305c212f4303402f803a00bc03a914f0b5e463c01880671cb21a4c02081ab04a20f9c6da805901b23d1a033c02f00ea0054011803107563bd400680b91ffe17a4353927926de015471f81891e5500be03a85af002a00bc0438003001a007c305800501ca032406680290816395202ac039003e019c12b83d300a9021e041802f8112005401880c5010e46446f6814f022e00ba047c6090101021e062822d015e3b5a020c3e704a23caa017ce890322063c6d68f971dad00a6095802f00f603349d08029017d00ae2da80410dba18dc0774003801200ac001402980a200a2004c019017d000e2d68089002a000c0048d1c805300a404e40838006022203bc21d285d01d605f800d000d01ce026809c80e303ac03983350d621454037c0ed0149019e071806880c302dc02e85b300bd00fe028803f0139002e01f80510015003e23d800e80b311f400740578af2003a029c45d001d002e2cf800a80a3126c005404d8b4e002a016c5a5001500a6291800a804b020c9584023805a0092001c01500050016026800500a6007402a802900a2028c011405180ea00a4033820f003a0154011882b0f8e0282011c00b01d2008c026c019000b00140174023815a01d41e480230f361e643ac874d0fce468c9b890190c7208f42dd85bd0d1e0bcc40f8f3d2109008e03a83c917d2028421c80ad009a0a9c06a86630046183c34787e30fd21d1c3ac881f210a4dc41058205057a0b9c31e823d008216ec38f40238c0a007c243860b22be45fc01780710046019a026c3c9076a1d343f4804d00a21a442da806701ba014e079801e80a318dc3448040809b0f248f280d48083164c3cd87990e9a1f9c80c403da4f21eb201dc163012500ce304808a803b1fdc338803b003a0dec05f401d8076186c34f801d0fee191c9f48601007a14a401985c3094618cc86180db238900f693c813f1866170a00ec03b0c36007401e9279027e30c43fb8f6b0c924f44083403d8076007434f80150fee2174083403b803a0064190836300761fdc3248647020e014c9e8403b803a4b6437c83e52185007634f861b003a006401d90731a3a0c6470e403b803e007400c841b01aa178c00a82b501e2018400580950126022c040809b0a2a0ccc97481bd0786205200ec2b501e20184005801f002a007404a80930ff6025c28a809b04ae03546958170803b00742d5861b0d3e141401d86470c024dbc24a82f7222a07e434e403b913e44b4070401d913e02ac89680e1017d006e0458057105e020200cc6a7064a006400e8505003641ca00ec019064a00749fe803d01a5007600c83250d4e007401d80c7044e0dac19286a70c660c2c1b1905480770c94353801d0c66003422780c3003209d43f5824f05fe00ec0ff90a70546022405e8153100635ba00ec01907761fac19285030a163f24181884d1eaa0c941dd80190a163f24281801d001a09d485382a30112054c3aa401d99de2134776401980320034958401987761fac19286a72052132436c81f900320bfc319401980320eac3539029099207e41dd86d9001a1fac04780b10972362408c85b121aa1c440c640198d4e0eec00687eb21aa05cc05990290db2014426481f9064a007487385010c6609ec00c401d8d4e0eec00687eb21aa40a436c8051064a0104a0590ef0099003613a800f07761fac19286a708c6002c00680f90f6e3a0c060839f00ee158c00183c107b2080c06a80890db201bc0208f3b09ea034422e8165014900361dd831500b20eec353800d099200748a8808f0cd64a0c043905280431824031401d801a1a9c264821b0442) (q (ReplayFast.packedGroup 4 0x1c0198001803a002c006800f0002000c1e4805e801f0074006800b245e0f2403f805c801b0004001922f000e1f0a005c007003a003400080030016004c0248be900c9002e00e8015000a0004001922f001a003c0088be900160292008c007002e06f4395400f803a00540028001000648bc0068061003e009c023807d0a2a199419a87bd241e1f8c2f585ed1ab50036007800080130004001873b07921fa43048d61012602243de8be9010a0134352809100ee43e2003c00905e20024000800d003a000c00f801108da03540078061000e0e7c79d80530c160112003c015000a0004004801d001e006406a80530006018400a801108da001c1d58f3a80330004001806e800f0cd400f85e30002000c0448007025e0d343988fbd00e2003e028800e80230004008800d0859004600c8499017d003e0258072800f0004001804700fa00440af80268003000405f8023001e0adc000801d004a007c304809f00c60f2400a8005000e205c00d8e4510761d4c12a820b0e52421200dc3c900320cd41a588170036489c39887e3005a0a9c06b8635022a00ec06a402580320004078808a80470004047801e801f0064000801d001e03c4031400f801e0004078809e801f000400a800501e2022c1e480230101002e0de802a8003009400e92bd0016) (ReplayFast.packedGroup 0 0x2a001400e8001003e00840018001003e00240474003803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32228 : (runProg 6 (evenMask 217) (s32228,get4 s32228 0) p32228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32228 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z754 u111 111),(R Z4937 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1637,Z5609,Z1637,Z1637⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4291 u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z969 u115 115),(R (R (R Z5049 u78 78) u115 115) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1831,(R Z5723 u124 124),Z1831,Z1831⟩,⟨(R u126 Z3206 126),(R Z7217 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4583 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5305 u115 115) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),(R (R Z5856 u114 114) u115 115),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3454,Z7581,Z3454,Z3454⟩⟩,⟨⟨Z544,Z4790,Z544,Z544⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨(R u44 Z2261 44),Z6758,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4084 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,(R Z4958 u78 78),Z801,Z801⟩,⟨Z1659,(R Z5633 u115 115),Z1659,Z1659⟩,⟨(R u120 Z2859 120),(R (R Z6998 u28 28) u111 111),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z270,(R Z4363 u124 124),Z270,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5212,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u117 Z1914 117),(R Z5755 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3293 126),Z7308,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4643 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5343,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,Z7705,Z3521,Z3521⟩⟩,⟨⟨Z577,Z4828,Z577,Z577⟩,⟨Z1426,Z5454,Z1426,Z1426⟩,⟨(R Z2346 u125 125),(R Z6808 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z4994 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5664 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4468,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1083 54),(R Z5250 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1961,(R Z5782 u115 115),Z1961,Z1961⟩,⟨Z3353,(R Z7367 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z469,(R Z4692 u114 114),Z469,Z469⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6534 u28 28),Z2189,Z2189⟩,⟨Z3575,Z7769,Z3575,Z3575⟩⟩,⟨⟨Z621,Z4858,Z621,Z621⟩,⟨Z1553,Z5480,Z1553,Z1553⟩,⟨Z2426,(R Z6866 u111 111),Z2426,Z2426⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4264,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z5022 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R (R Z5687 u100 100) u114 114),Z1788,Z1788⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R (R Z4506 u100 100) u124 124),Z334,Z334⟩,⟨(R Z1127 u118 118),Z5277,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5817 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3412,Z7456,Z3412,Z3412⟩⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨Z1339,Z5389,Z1339,Z1339⟩,⟨(R u44 Z2245 44),Z6724,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3635⟩,⟨⟨(R u7 Z707 7),(R Z4883 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,(R Z5589 u100 100),Z1597,Z1597⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4043 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,(R Z4942 u78 78),Z771,Z771⟩,⟨Z1642,(R Z5615 u124 124),Z1642,Z1642⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6950,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4311,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5196 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1873,Z5731,Z1873,Z1873⟩,⟨Z3228,(R Z7252 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z370 71),Z4594,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5315 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2072 120),Z5958,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3470,(R Z7591 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z548,(R Z4797 u124 124),Z548,Z548⟩,⟨Z1384,Z5436,Z1384,Z1384⟩,⟨(R u44 Z2267 44),(R Z6769 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4089 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z805 u78 78),(R Z4965 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5642 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7017,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4424 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1025 29),(R Z5235 u100 100),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u54 Z1927 54),Z5761,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 Z3306 126),Z7332,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,(R Z4652 u114 114),Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5350 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),Z6206,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,(R Z7735 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z584,(R Z4838 u100 100),Z584,Z584⟩,⟨(R u84 Z1434 84),(R Z5462 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2382 126),(R Z6840 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R Z5001 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1737,(R Z5671 u100 100),Z1737,Z1737⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4474 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1092 54),(R Z5257 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1971 u118 118),(R Z5794 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3372,(R Z7413 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z481,(R Z4734 u78 78),Z481,Z481⟩,⟨Z1296,Z5372,Z1296,Z1296⟩,⟨(R u44 Z2198 44),(R Z6550 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3593,(R Z7788 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4862 u114 114),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u29 Z1557 29),Z5487,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2461 44),Z6877,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4271,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5028 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3032 57),Z7119,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4547 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5283 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z5826 u114 114) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3422,Z7494,Z3422,Z3422⟩⟩,⟨⟨Z519,Z4773,Z519,Z519⟩,⟨Z1355,Z5396,Z1355,Z1355⟩,⟨(R u44 Z2249 44),Z6732,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z4893 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u93 93),(R (R Z5593 u100 100) u115 115),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4059 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,(R (R Z4946 u78 78) u114 114),Z777,Z777⟩,⟨Z1651,(R Z5619 u114 114),Z1651,Z1651⟩,⟨Z2842,Z6971,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4324 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5200,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1895 u53 53),Z5737,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7273,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4604 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5319,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩,⟨⟨(R u44 Z555 44),Z4802,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1390,(R Z5443 u100 100),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),Z6779,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4099 u78 78) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R Z4983 u78 78),Z809,Z809⟩,⟨(R u65 Z1698 65),(R Z5654 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7041,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4436,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),Z5239,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z5767,Z1937,Z1937⟩,⟨Z3325,Z7346,Z3325,Z3325⟩⟩,⟨⟨Z453,(R Z4667 u124 124),Z453,Z453⟩,⟨Z1235,(R Z5354 u100 100),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6410 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3563,(R Z7742 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z595 u108 108),(R Z4842 u100 100),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5466,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2396 u78 78),Z6848,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4232 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5011 u78 78),Z859,Z859⟩,⟨(R Z1760 u100 100),(R (R Z5675 u100 100) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4479 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5266 u124 124),Z1107,Z1107⟩,⟨(R Z1976 u118 118),(R Z5800 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3378,(R Z7445 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z488 u78 78),(R Z4740 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5376 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6602,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3614,Z7826,Z3614,Z3614⟩⟩,⟨⟨Z657,Z4869,Z657,Z657⟩,⟨(R u29 Z1565 29),Z5493,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2495,Z6887,Z2495,Z2495⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4279,Z141,Z141⟩,⟨Z932,(R Z5035 u78 78),Z932,Z932⟩,⟨(R Z1817 u115 115),(R (R Z5707 u100 100) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z3057 121),Z7139,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4561,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5290 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5837 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3428,Z7515,Z3428,Z3428⟩⟩,⟨⟨Z526,Z4777,Z526,Z526⟩,⟨(R Z1363 u28 28),Z5402,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2253 44),Z6741,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R (R Z4925 u78 78) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),Z6920,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4073 u78 78) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,(R Z4953 u78 78),Z783,Z783⟩,⟨Z1655,(R Z5626 u114 114),Z1655,Z1655⟩,⟨(R Z2851 u53 53),(R Z6993 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5207,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u117 Z1903 117),(R Z5746 u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z3259 u125 125),(R Z7297 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),Z5326,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3503,(R Z7690 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u44 Z564 44),(R Z4811 u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1421,(R Z5447 u100 100),Z1421,Z1421⟩,⟨Z2330,Z6786,Z2330,Z2330⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4116 u78 78) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z4990 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5658 u100 100) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2941 57),Z7046,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4461 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5246,Z1077,Z1077⟩,⟨Z1952,Z5773,Z1952,Z1952⟩,⟨Z3339,(R (R Z7359 u28 28) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z459,(R (R Z4685 u114 114) u124 124),Z459,Z459⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5362 u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2185 u108 108),(R Z6494 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3569,(R Z7749 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z599,Z4849,Z599,Z599⟩,⟨(R u126 Z1539 126),Z5474,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,Z6857,Z2413,Z2413⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4255,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,(R (R Z5015 u78 78) u114 114),Z884,Z884⟩,⟨Z1765,(R (R Z5681 u100 100) u114 114),Z1765,Z1765⟩,⟨Z3018,Z7084,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4487 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z5270,Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R Z5806 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3385,(R (R Z7450 u28 28) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z492 u78 78),(R Z4744 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,Z5383,Z1331,Z1331⟩,⟨(R (R Z2240 u108 108) u111 111),Z6715,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4876,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1585,(R Z5502 u115 115),Z1585,Z1585⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z6891 u28 28),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4286,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R Z5041 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1823 44),Z5716,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u126 Z3200 126),Z7176,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4567 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5296 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2053 u56 56),(R (R Z5845 u115 115) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3446,Z7531,Z3446,Z3446⟩⟩,⟨⟨Z538,Z4786,Z538,Z538⟩,⟨Z1367,(R (R Z5410 u115 115) u124 124),Z1367,Z1367⟩,⟨(R u44 Z2257 44),Z6749,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3670⟩,⟨⟨(R u71 Z739 71),(R Z4930 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5603 u115 115),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6926,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z4939 u78 78),Z758,Z758⟩,⟨Z1638,Z5610,Z1638,Z1638⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6937,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4305 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z997 84),(R (R Z5056 u78 78) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1833 44),Z5724,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z3209 126),Z7241,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4584 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5306 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2064 120),(R (R Z5862 u114 114) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z545,Z4791,Z545,Z545⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨(R u44 Z2262 44),Z6759,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4086 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z802,(R (R Z4960 u78 78) u114 114),Z802,Z802⟩,⟨(R u1 Z1663 1),(R Z5636 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2860 120),Z7001,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z289,(R Z4364 u124 124),Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5215,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1919,(R Z5756 u115 115),Z1919,Z1919⟩,⟨(R u126 Z3294 126),(R Z7310 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4644 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5344,Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z6122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3522,Z7713,Z3522,Z3522⟩⟩,⟨⟨Z578,(R Z4832 u114 114),Z578,Z578⟩,⟨(R u84 Z1428 84),Z5457,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6811,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4206 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R (R Z4995 u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5665 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4469 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1086 54),(R Z5251 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1963,(R Z5788 u124 124),Z1963,Z1963⟩,⟨Z3355,Z7370,Z3355,Z3355⟩⟩,⟨⟨Z470,(R (R Z4703 u115 115) u124 124),Z470,Z470⟩,⟨(R u121 Z1277 121),(R Z5367 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2191 44),(R Z6538 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3579,Z7771,Z3579,Z3579⟩⟩,⟨⟨Z638,Z4859,Z638,Z638⟩,⟨(R u29 Z1554 29),Z5481,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2427,Z6868,Z2427,Z2427⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R (R Z5023 u78 78) u114 114),Z895,Z895⟩,⟨Z1789,(R (R Z5688 u100 100) u115 115),Z1789,Z1789⟩,⟨(R u57 Z3029 57),Z7100,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4512 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),Z5278,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5818 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3413,(R Z7458 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z514,Z4769,Z514,Z514⟩,⟨Z1340,Z5390,Z1340,Z1340⟩,⟨(R u44 Z2246 44),Z6725,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3639⟩,⟨⟨(R u7 Z710 7),(R Z4887 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,(R Z5590 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z6896,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z772,(R Z4943 u78 78),Z772,Z772⟩,⟨Z1644,Z5616,Z1644,Z1644⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6961 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4312,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5197,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1876,(R Z5732 u114 114),Z1876,Z1876⟩,⟨Z3231,Z7258,Z3231,Z3231⟩⟩,⟨⟨Z386,(R Z4600 u114 114),Z386,Z386⟩,⟨(R u71 Z1175 71),Z5316,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2076 120),Z5962,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3471,(R Z7592 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u44 Z550 44),Z4798,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1386,(R Z5437 u114 114),Z1386,Z1386⟩,⟨Z2295,Z6770,Z2295,Z2295⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z806 u78 78),(R (R Z4979 u78 78) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5645 u115 115) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7019 u111 111),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z296,Z4429,Z296,Z296⟩,⟨(R u29 Z1028 29),Z5236,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1928,(R Z5762 u114 114),Z1928,Z1928⟩,⟨Z3317,(R Z7333 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z440,(R Z4655 u115 115),Z440,Z440⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5351,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2128 121),(R Z6254 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,(R Z7736 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z586,(R Z4839 u100 100),Z586,Z586⟩,⟨(R u84 Z1437 84),Z5463,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5005 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5672 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2957 121),Z7070,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4476 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R Z1973 u118 118),Z5795,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3373,(R Z7424 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z482,(R Z4735 u78 78),Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5373,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z6566 u28 28),Z2202,Z2202⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩,⟨⟨(R Z651 u93 93),(R Z4866 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1559,(R Z5488 u114 114),Z1559,Z1559⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4275,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R Z5029 u78 78),Z907,Z907⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5697 u100 100) u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3033 57),Z7121,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4554,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5284,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5827 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3424,Z7503,Z3424,Z3424⟩⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨Z1358,(R Z5397 u114 114),Z1358,Z1358⟩,⟨(R u44 Z2250 44),Z6733,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R (R Z4896 u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u93 93),(R (R Z5596 u100 100) u124 124),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u54 Z2566 54),Z6910,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R (R Z4947 u78 78) u115 115),Z778,Z778⟩,⟨Z1652,(R Z5623 u124 124),Z1652,Z1652⟩,⟨Z2843,(R Z6972 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5201,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),(R (R Z5741 u114 114) u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7293,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1206 u56 56),Z5320,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨Z557,Z4804,Z557,Z557⟩,⟨Z1391,(R Z5444 u100 100),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4100 u78 78) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z810 u78 78),(R Z4984 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5655 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7043 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z303 7),Z4440,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u117 Z1062 117),Z5240,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u54 Z1940 54),(R Z5768 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3326,(R Z7353 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z456,(R Z4668 u124 124),Z456,Z456⟩,⟨(R u57 Z1239 57),(R Z5356 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z6414,Z2171,Z2171⟩,⟨Z3564,(R Z7743 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4843 u100 100) u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5467 u114 114),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2402,Z6849,Z2402,Z2402⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5012 u78 78),Z864,Z864⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5678 u100 100) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7075,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4484 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z5267,Z1108,Z1108⟩,⟨Z1977,Z5801,Z1977,Z1977⟩,⟨Z3380,(R Z7446 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z489 u78 78),(R Z4741 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1319,(R Z5380 u124 124),Z1319,Z1319⟩,⟨(R (R Z2237 u108 108) u111 111),Z6610,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3615⟩,⟨⟨Z663,(R Z4870 u114 114),Z663,Z663⟩,⟨(R u29 Z1566 29),(R (R Z5497 u114 114) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2500,Z6888,Z2500,Z2500⟩,Z3861⟩⟩,⟨⟨⟨Z156,Z4283,Z156,Z156⟩,⟨Z935,(R (R Z5036 u78 78) u114 114),Z935,Z935⟩,⟨Z1819,Z5708,Z1819,Z1819⟩,⟨(R u121 Z3060 121),Z7147,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5291,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z529,(R Z4778 u114 114),Z529,Z529⟩,⟨(R Z1364 u28 28),(R (R Z5403 u114 114) u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2254 44),Z6743,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3661⟩,⟨⟨(R u7 Z725 7),(R Z4926 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5600,Z1614,Z1614⟩,⟨Z2632,(R Z6922 u28 28),Z2632,Z2632⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4074 u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,(R (R Z4954 u78 78) u100 100),Z790,Z790⟩,⟨Z1656,(R Z5630 u124 124),Z1656,Z1656⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6994 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z267,Z4344,Z267,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5209,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u117 Z1905 117),(R Z5752 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7298,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4624,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5340 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2112 121),(R Z6018 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3505,(R (R Z7694 u28 28) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z573,Z4812,Z573,Z573⟩,⟨(R u84 Z1422 84),(R (R Z5448 u100 100) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6788,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4120 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z4991 u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5661 u100 100) u124 124),Z1706,Z1706⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4462 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5247 u100 100),Z1079,Z1079⟩,⟨Z1954,(R (R Z5777 u114 114) u124 124),Z1954,Z1954⟩,⟨Z3341,Z7362,Z3341,Z3341⟩⟩,⟨⟨Z461,(R (R Z4686 u114 114) u124 124),Z461,Z461⟩,⟨(R u121 Z1265 121),Z5363,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u108 108),Z6498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3570,(R (R Z7751 u28 28) u111 111),Z3570,Z3570⟩⟩,⟨⟨Z603,Z4850,Z603,Z603⟩,⟨(R u126 Z1541 126),(R Z5475 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6858,Z2415,Z2415⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R (R Z5019 u78 78) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1768,(R (R Z5682 u100 100) u115 115),Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R Z7085 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4490 u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),(R Z5271 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5809 u115 115) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3386,(R Z7452 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z493,(R (R Z4745 u78 78) u114 114),Z493,Z493⟩,⟨Z1336,(R Z5384 u114 114),Z1336,Z1336⟩,⟨(R Z2241 u111 111),Z6716,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4877 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1586,(R Z5508 u124 124),Z1586,Z1586⟩,⟨(R Z2504 u111 111),Z6892,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4287,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,(R (R (R Z5042 u78 78) u114 114) u115 115),Z943,Z943⟩,⟨Z1825,Z5717,Z1825,Z1825⟩,⟨(R u126 Z3202 126),(R Z7178 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4568 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5297,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z5846 u115 115),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3449,Z7532,Z3449,Z3449⟩⟩,⟨⟨Z540,(R Z4787 u100 100),Z540,Z540⟩,⟨Z1369,(R Z5411 u115 115),Z1369,Z1369⟩,⟨(R u44 Z2258 44),(R Z6754 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R (R Z4931 u78 78) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5606 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2757 117),Z6927,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R (R Z4940 u78 78) u100 100),Z761,Z761⟩,⟨Z1639,(R Z5611 u114 114),Z1639,Z1639⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6939,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4307 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z998 84),Z5193,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1836 44),(R Z5726 u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7248 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4588,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5312 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2070 120),(R (R Z5868 u115 115) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3458,(R Z7589 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z546,Z4792,Z546,Z546⟩,⟨Z1376,Z5434,Z1376,Z1376⟩,⟨(R u44 Z2264 44),(R Z6761 u111 111),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4087 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z803,(R (R Z4961 u78 78) u115 115),Z803,Z803⟩,⟨(R u1 Z1666 1),Z5637,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2865 117),Z7003,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨(R u84 Z1017 84),(R Z5220 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R Z5759 u124 124),Z1924,Z1924⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7320,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4648,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),Z5345,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2123 121),(R Z6130 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z580,(R Z4836 u124 124),Z580,Z580⟩,⟨(R u84 Z1431 84),(R Z5458 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2377 126),Z6813,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4208 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R (R Z5666 u100 100) u114 114),Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4470 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5252 u100 100) u114 114),Z1088,Z1088⟩,⟨Z1965,(R Z5790 u114 114),Z1965,Z1965⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z476,(R (R Z4704 u115 115) u124 124),Z476,Z476⟩,⟨(R Z1282 u93 93),(R Z5368 u115 115),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2194 44),(R Z6542 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3589,Z7775,Z3589,Z3589⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4860,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u29 Z1555 29),(R Z5482 u114 114),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2454,Z6869,Z2454,Z2454⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4268 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5024 u78 78) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1790,(R (R Z5691 u100 100) u124 124),Z1790,Z1790⟩,⟨(R u57 Z3030 57),Z7107,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4532 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5279 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5821 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3415,Z7463,Z3415,Z3415⟩⟩,⟨⟨Z515,Z4771,Z515,Z515⟩,⟨Z1341,(R Z5391 u114 114),Z1341,Z1341⟩,⟨(R u44 Z2247 44),Z6726,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3641⟩,⟨⟨(R u7 Z713 7),Z4888,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u93 93),(R Z5591 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2515 57),(R Z6898 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4048,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z773,(R Z4944 u78 78),Z773,Z773⟩,⟨Z1646,Z5617,Z1646,Z1646⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6964,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4320,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5198,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1893,(R Z5733 u115 115),Z1893,Z1893⟩,⟨(R (R Z3232 u61 61) u64 64),Z7265,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R Z4602 u115 115),Z387,Z387⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨(R Z2078 u100 100),Z5970,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3472,(R (R Z7594 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z551,Z4800,Z551,Z551⟩,⟨Z1388,(R Z5441 u124 124),Z1388,Z1388⟩,⟨Z2308,Z6772,Z2308,Z2308⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4096 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z807 u78 78),(R Z4980 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5652 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2914 120),Z7037,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4432,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1046 u53 53),Z5237,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,(R Z5763 u115 115),Z1931,Z1931⟩,⟨Z3318,Z7334,Z3318,Z3318⟩⟩,⟨⟨Z446,(R Z4665 u124 124),Z446,Z446⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5352 u100 100),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨Z3548,(R (R Z7738 u28 28) u111 111),Z3548,Z3548⟩⟩,⟨⟨Z593,(R Z4840 u100 100),Z593,Z593⟩,⟨(R Z1443 u124 124),Z5464,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u126 Z2388 126),(R Z6843 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5006 u78 78) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z5673 u100 100),Z1756,Z1756⟩,⟨(R u121 Z2961 121),(R Z7072 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4477 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1104,Z5260,Z1104,Z1104⟩,⟨(R Z1974 u118 118),(R Z5796 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3375,(R Z7434 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z486,(R Z4738 u78 78),Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨Z3596,(R Z7800 u111 111),Z3596,Z3596⟩⟩,⟨⟨Z653,Z4867,Z653,Z653⟩,⟨Z1560,(R Z5489 u115 115),Z1560,Z1560⟩,⟨(R u44 Z2472 44),Z6885,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4276,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u114 114),(R (R Z5030 u78 78) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3034 57),(R Z7128 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4558,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R Z5830 u115 115) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3425,Z7505,Z3425,Z3425⟩⟩,⟨⟨Z523,Z4775,Z523,Z523⟩,⟨Z1361,(R Z5398 u115 115),Z1361,Z1361⟩,⟨(R u44 Z2251 44),(R Z6738 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z4903 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1604,(R Z5597 u100 100),Z1604,Z1604⟩,⟨(R u54 Z2567 54),Z6917,(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,(R (R Z4950 u78 78) u124 124),Z779,Z779⟩,⟨Z1653,Z5624,Z1653,Z1653⟩,⟨(R (R Z2848 u53 53) u56 56),Z6985,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5202 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u117 Z1900 117),(R Z5742 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3255,Z7295,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z398 1),(R Z4615 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5321 u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩,⟨⟨(R u44 Z559 44),Z4806,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1392,(R Z5445 u100 100),Z1392,Z1392⟩,⟨(R (R Z2319 u46 46) u61 61),Z6784,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4103 u78 78) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z4985 u78 78) u114 114),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5656 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),Z7044,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4444,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),(R Z5241 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1943 54),(R Z5769 u115 115),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3328,(R Z7355 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z457,Z4670,Z457,Z457⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5357 u100 100) u114 114),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2180,Z6422,Z2180,Z2180⟩,⟨Z3566,(R (R Z7745 u28 28) u111 111),Z3566,Z3566⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4847 u100 100) u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5471 u124 124),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2404,Z6851,Z2404,Z2404⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4247 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,(R Z5013 u78 78),Z873,Z873⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5679 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7077,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4485 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,Z5268,Z1110,Z1110⟩,⟨(R u7 Z1981 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z490,(R Z4742 u78 78),Z490,Z490⟩,⟨Z1320,Z5381,Z1320,Z1320⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6642 u111 111),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3616⟩,⟨⟨(R Z673 u30 30),(R Z4871 u115 115),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u29 Z1568 29),(R Z5498 u114 114),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2501 u108 108) u111 111),Z6889,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4284,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5037 u78 78) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1820 44),(R Z5711 u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z3069 u115 115) u124 124),Z7153,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z4563,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5292 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z5841 u114 114) u124 124),Z2030,Z2030⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z532,(R Z4782 u124 124),Z532,Z532⟩,⟨(R Z1365 u28 28),(R (R Z5406 u114 114) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2255 44),(R Z6745 u111 111),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z4927 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6923,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4076 u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,(R Z4956 u78 78),Z791,Z791⟩,⟨Z1657,Z5631,Z1657,Z1657⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6995 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z268,(R Z4347 u114 114),Z268,Z268⟩,⟨(R u84 Z1013 84),(R Z5210 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1909 117),Z5753,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7300,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4628 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5341,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),Z6030,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3506,Z7697,Z3506,Z3506⟩⟩,⟨⟨Z574,(R Z4826 u100 100),Z574,Z574⟩,⟨Z1423,(R (R Z5452 u100 100) u124 124),Z1423,Z1423⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6796 u28 28),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4191,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),(R (R Z4992 u78 78) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,(R Z5662 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4463 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1080 54),(R Z5248 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1957,(R Z5778 u114 114),Z1957,Z1957⟩,⟨Z3351,Z7363,Z3351,Z3351⟩⟩,⟨⟨Z462,(R (R Z4687 u114 114) u124 124),Z462,Z462⟩,⟨(R u121 Z1270 121),Z5364,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,⟨Z3572,(R Z7754 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u29 Z609 29),(R Z4853 u114 114),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u126 Z1544 126),(R Z5476 u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2417,(R Z6860 u111 111),Z2417,Z2417⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4262,Z87,Z87⟩,⟨(R Z887 u20 20),(R Z5020 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1773,(R (R Z5685 u100 100) u124 124),Z1773,Z1773⟩,⟨(R u57 Z3020 57),Z7086,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4494 u100 100) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z5275 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5810 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3388,Z7453,Z3388,Z3388⟩⟩,⟨⟨Z499,(R (R Z4749 u78 78) u124 124),Z499,Z499⟩,⟨Z1337,(R Z5385 u115 115),Z1337,Z1337⟩,⟨(R u44 Z2243 44),(R Z6721 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3632⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4881 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1588,(R Z5587 u100 100),Z1588,Z1588⟩,⟨(R (R Z2505 u108 108) u111 111),Z6893,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4288,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1827 44),(R Z5719 u114 114),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 Z3203 126),(R Z7192 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4571 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R Z5301 u114 114) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u56 56),(R Z5852 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z541,Z4788,Z541,Z541⟩,⟨Z1370,(R Z5417 u124 124),Z1370,Z1370⟩,⟨(R u44 Z2259 44),Z6756,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3690⟩,⟨⟨(R u71 Z745 71),(R (R Z4935 u78 78) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,Z5607,Z1633,Z1633⟩,⟨(R u117 Z2758 117),Z6932,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4028 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,(R Z4941 u78 78),Z770,Z770⟩,⟨Z1640,(R Z5612 u115 115),Z1640,Z1640⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6941,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,(R Z4308 u124 124),Z194,Z194⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5195,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1871,(R Z5730 u124 124),Z1871,Z1871⟩,⟨Z3211,(R Z7250 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z369 71),Z4590,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5314,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5954,Z2071,Z2071⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z4793 u114 114),Z547,Z547⟩,⟨Z1377,Z5435,Z1377,Z1377⟩,⟨(R u44 Z2266 44),Z6764,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4088 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,(R (R Z4964 u78 78) u124 124),Z804,Z804⟩,⟨(R u1 Z1672 1),(R (R Z5641 u114 114) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7016,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4422 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1023,Z5221,Z1023,Z1023⟩,⟨Z1925,Z5760,Z1925,Z1925⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4649 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R Z5346 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z583,Z4837,Z583,Z583⟩,⟨Z1432,(R Z5459 u115 115),Z1432,Z1432⟩,⟨(R u126 Z2380 126),(R Z6819 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R (R Z5670 u100 100) u124 124),Z1734,Z1734⟩,⟨(R u121 Z2955 121),Z7063,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4471 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),(R (R Z5256 u100 100) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1968,(R Z5791 u115 115),Z1968,Z1968⟩,⟨Z3359,Z7404,Z3359,Z3359⟩⟩,⟨⟨Z480,(R Z4732 u124 124),Z480,Z480⟩,⟨Z1288,(R Z5371 u124 124),Z1288,Z1288⟩,⟨(R u44 Z2196 44),(R Z6546 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4861,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u29 Z1556 29),(R Z5486 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 Z2459 44),(R Z6875 u111 111),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4269,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5027 u78 78) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R Z5692 u100 100),Z1791,Z1791⟩,⟨(R u57 Z3031 57),Z7109,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4535 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5280 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5822,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3418,(R Z7491 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z518,(R Z4772 u100 100),Z518,Z518⟩,⟨Z1352,(R Z5395 u124 124),Z1352,Z1352⟩,⟨(R u44 Z2248 44),Z6731,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R (R Z4892 u114 114) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u93 93),(R (R Z5592 u100 100) u114 114),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6900,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4056 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,(R Z4945 u78 78),Z774,Z774⟩,⟨Z1649,Z5618,Z1649,Z1649⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5199,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1894 u53 53),(R Z5736 u124 124),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7267,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5318,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u44 Z553 44),(R Z4801 u100 100),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1389,Z5442,Z1389,Z1389⟩,⟨Z2310,Z6774,Z2310,Z2310⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4097 u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z808 u78 78),(R Z4981 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5653 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7038,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4434,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u117 Z1053 117),Z5238,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u54 Z1934 54),(R Z5766 u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3319,(R Z7343 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z452,(R Z4666 u124 124),Z452,Z452⟩,⟨(R u120 Z1228 120),(R Z5353 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2151 44),(R Z6362 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3550,(R Z7741 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z594 u108 108),(R Z4841 u100 100),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u29 Z1461 29),Z5465,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2391 126),(R (R Z6845 u28 28) u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z5010 u78 78) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5674 u100 100) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4478 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R Z1975 u118 118),(R Z5797 u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3376,(R Z7444 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4739 u78 78) u100 100),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5375,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2235,Z6582,Z2235,Z2235⟩,⟨Z3613,(R Z7824 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨Z1562,(R Z5492 u124 124),Z1562,Z1562⟩,⟨(R (R Z2478 u46 46) u64 64),Z6886,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4278,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z5034 u78 78) u124 124),Z917,Z917⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5701 u100 100) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u121 Z3056 121),Z7137,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4560,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5286 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5831 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3427,Z7513,Z3427,Z3427⟩⟩,⟨⟨Z525,Z4776,Z525,Z525⟩,⟨(R Z1362 u28 28),(R Z5401 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2252 44),Z6740,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z4921 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u93 93),Z5598,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u54 Z2579 54),Z6918,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4072 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z4951 u78 78),Z780,Z780⟩,⟨Z1654,Z5625,Z1654,Z1654⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6992 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5206 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5745 u115 115) u124 124),Z1902,Z1902⟩,⟨(R (R Z3258 u111 111) u125 125),Z7296,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4616 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5325 u124 124),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3501,(R Z7643 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u44 Z561 44),(R Z4807 u114 114),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1393,(R Z5446 u100 100),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6785,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4115 u78 78) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z4989 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5657 u100 100) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2940 57),Z7045,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4448 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z5245 u124 124),Z1076,Z1076⟩,⟨Z1951,(R Z5772 u124 124),Z1951,Z1951⟩,⟨Z3333,(R Z7356 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z458,(R (R Z4675 u114 114) u115 115),Z458,Z458⟩,⟨(R u57 Z1245 57),(R (R Z5361 u100 100) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2183 u108 108),(R Z6454 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3568,(R Z7747 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z598 u108 108),(R Z4848 u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5472,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2407,Z6856,Z2407,Z2407⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R Z5014 u78 78),Z882,Z882⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5680 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7083,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4486 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5269,Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3384,(R Z7448 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z491 u78 78),(R Z4743 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1326,Z5382,Z1326,Z1326⟩,⟨(R Z2239 u108 108),Z6713,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4874 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1584,(R (R Z5501 u115 115) u124 124),Z1584,Z1584⟩,⟨(R (R Z2502 u108 108) u111 111),Z6890,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3864⟩⟩,⟨⟨⟨Z163,Z4285,Z163,Z163⟩,⟨(R Z940 u20 20),(R (R Z5040 u78 78) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R Z5715 u124 124),Z1822,Z1822⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7155 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4564,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5293 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5842 u114 114),Z2052,Z2052⟩,⟨Z3445,(R (R Z7528 u28 28) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z535,Z4783,Z535,Z535⟩,⟨(R Z1366 u28 28),(R Z5407 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2256 44),Z6748,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3665⟩,⟨⟨(R u71 Z736 71),(R Z4929 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5602 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6925,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4082 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R Z4957 u78 78),Z794,Z794⟩,⟨Z1658,(R Z5632 u114 114),Z1658,Z1658⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6996 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z269,(R Z4348 u114 114),Z269,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5211,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u117 Z1911 117),Z5754,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7302,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4631 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5342,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,Z7698,Z3519,Z3519⟩⟩,⟨⟨Z575,Z4827,Z575,Z575⟩,⟨(R u84 Z1425 84),(R Z5453 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6798,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R (R Z4993 u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5663 u100 100),Z1723,Z1723⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7057,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4464 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5249 u100 100),Z1082,Z1082⟩,⟨Z1959,(R (R Z5781 u115 115) u124 124),Z1959,Z1959⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨Z464,(R (R Z4688 u114 114) u124 124),Z464,Z464⟩,⟨(R u121 Z1271 121),Z5365,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),Z6514,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3574,(R (R Z7760 u28 28) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u29 Z615 29),(R Z4857 u124 124),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5479 u124 124),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2423,Z6864,Z2423,Z2423⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4263,Z88,Z88⟩,⟨(R u84 Z891 84),(R Z5021 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R Z5686 u100 100),Z1787,Z1787⟩,⟨(R u57 Z3021 57),Z7095,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4495 u100 100) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),Z5276,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5816 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3390,Z7454,Z3390,Z3390⟩⟩,⟨⟨Z503,(R Z4750 u78 78),Z503,Z503⟩,⟨Z1338,(R Z5388 u124 124),Z1338,Z1338⟩,⟨(R u44 Z2244 44),Z6723,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3633⟩,⟨⟨Z705,Z4882,Z705,Z705⟩,⟨Z1589,(R Z5588 u100 100),Z1589,Z1589⟩,⟨(R Z2506 u108 108),Z6894,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4289 u114 114),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z948 84),(R (R Z5046 u78 78) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1829 44),(R Z5720 u115 115),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 Z3205 126),Z7208,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4582 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5302 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2058,Z2058⟩,⟨Z3452,(R Z7578 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z543,Z4789,Z543,Z543⟩,⟨Z1372,(R Z5431 u100 100),Z1372,Z1372⟩,⟨(R u44 Z2260 44),Z6757,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3691⟩,⟨⟨(R u71 Z748 71),(R Z4936 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1635,Z5608,Z1635,Z1635⟩,⟨(R u117 Z2761 117),Z6934,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32228 ok32228)
