import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 8191237155624174780436) (lf 57349)) (node (lf 12953329821) (lf 128652189450316) (lf 12953329821) (lf 12953329821)) (node (lf 12819292335) (lf 981879282807259180) (lf 12819292335) (lf 12819292335)) (node (lf 14832771233) (lf 134700913049622) (lf 14832771233) (lf 14832771233))) (node (node (lf 9740205138888510980100) (lf 3162479) (lf 8191102050933888303130) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 1035913683047514136) (lf 12416589989) (lf 12416589989)) (node (lf 8412670170696942895236) (lf 8634103146174271488052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164155175485482) (lf 8191020976244990836744) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715081) (lf 774704907143184412) (lf 7453376408669798318116) (lf 10805715081)) (node (lf 16040583343) (lf 119852807929880) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173196812426) (lf 981890277923536960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007253) (lf 936849886690279432) (lf 2007253) (lf 2007253))) (node (node (lf 153933305790484) (lf 98961818288139) (lf 108864000032838) (lf 153933305790484)) (node (lf 135802102669479) (lf 8412670146501176623132) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 1117018059967332428) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 8191102043237306908684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3227975) (lf 8191048005539336503318) (lf 1597573)) (node (lf 12013887651) (lf 119855827861590) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 9372062976718496792620) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331))) (node (node (lf 24740957921293) (lf 3449251) (lf 8781559990880253329434) (lf 24740957921293)) (node (lf 11611234467) (lf 819754091852234776) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821735768159698950) (lf 8043681236124437119030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 981870486713761803) (lf 7305766428382346068006) (lf 10403111059)) (node (lf 12953460909) (lf 7379472334386467536924) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 1035937872303718472) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 7674737322161552801800) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 864791193341919286) (lf 8191264200311683235902) (lf 1286173)) (node (lf 136902151184567) (lf 9150620974244193681436) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040021) (lf 8634103163766457532500) (lf 2040021) (lf 2040021)) (node (lf 3293463) (lf 7453376395475658784780) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 7453277321781414592534) (lf 4630585349)) (node (lf 125906229436579) (lf 1144034161180262490) (lf 125906229436579) (lf 125906229436579)) (node (lf 97322144410151951708749891) (lf 7822320306140008218676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 116557292929035) (lf 114361558630480) (lf 385041)) (node (lf 97318390292621) (lf 981884780365135896) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 9150539923744552026166) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 882793497022201864) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122309) (lf 810742500255236140) (lf 891813892698193962) (lf 46732801122309)) (node (lf 12282388627) (lf 9150395794262824747036) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1144024264971305032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 6493920523659648335884) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682637) (lf 1116992772475125814) (lf 936859780147445834) (lf 121506840682637)) (node (lf 855787295240175770) (lf 819749695282135084) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 999920078253801626) (lf 1053968763756265558) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 747685509006147604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1117019160754192486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042054213) (lf 8412670159695316156468) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 7010393326728413020168) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 116553869885451) (lf 111061412675658) (lf 1433759)) (node (lf 7449485359) (lf 1053952271081603096) (lf 7449485359) (lf 7449485359)) (node (lf 13490495625) (lf 900825483691229248) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 7453232278088559411208) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 7674755358550294872112) (lf 1237015)) (node (lf 1499191) (lf 900805692481929244) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1026937269984591948) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 109960491614280) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 8633977040986658373676) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 1103473177297993736) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 747678908983590932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 8191246162823429537812) (lf 548869)) (node (lf 2617548835) (lf 139646433067019) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 8412697176895033917484) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1103475377529241626) (lf 6913040483) (lf 6913040483))) (node (node (lf 13490069641) (lf 3309935) (lf 909828290133966874) (lf 13490069641)) (node (lf 828759099600830600) (lf 810742494416699416) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 43435608825923) (lf 9150620987438333214772) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857656139978) (lf 720658412878348296) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14027071633) (lf 819740903148535836) (lf 828755801064947750) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1026940568519524376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 1144019866924793920) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404098780955983101962) (lf 1026919677798285323) (lf 111063023288394) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 9371900838335818137628) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 1144040757645852748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 7305676342096147333132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3424585) (lf 891800697216483350) (lf 1597575)) (node (lf 55528894275619) (lf 126453166162006) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171361) (lf 7822239241346715402292) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139264549) (lf 1103492970520854566) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 101166211137574) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 954862082686615576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 927851487757353094) (lf 9371846809433940754486) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584176538450182190) (lf 6493947543058389352456) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161240211) (lf 1026906486276390940) (lf 7453367402570055188518) (lf 14161240211)) (node (lf 12953460881) (lf 8412490002516081475612) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 954873077937373256) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 8191264170624869285896) (lf 2039929) (lf 2039929))) (node (node (lf 156132597514252) (lf 954863185621057590) (lf 8191246189211708604484) (lf 156132597514252)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9371981933915436531796) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 909804097522712588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 909828289865531414) (lf 2483200005)) (node (lf 12148056197) (lf 1035953267949748324) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 8486403092794760036404) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 1103496271471706186) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 909831589071503422) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 954868679756480536) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530700077023300) (lf 1035927976699150390) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 140203773485231) (lf 999887087334047752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 864785695783780396) (lf 7453367404769078444074) (lf 117108525670547)) (node (lf 169328347856932) (lf 7822239228152575868956) (lf 169328347856932) (lf 169328347856932)) (node (lf 1513254010118275088) (lf 8486529204579442917448) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140204310388959) (lf 7305577262904345001996) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117288054694580748428) (lf 105558217064459) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103366039781530) (lf 864785691555921964) (lf 103366039781530) (lf 103366039781530)) (node (lf 14832853205) (lf 9371972930014716657754) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 882793497827508244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3391845) (lf 909809595080851478) (lf 319495)) (node (lf 12282355879) (lf 1117021358502264843) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 9371900851529957670964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 7674476113383164837896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 119856096296984) (lf 828753601907441700) (lf 1187857)) (node (lf 4228243495) (lf 125351037075480) (lf 4228243495) (lf 4228243495)) (node (lf 50033081294923) (lf 8633977051981774651456) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 6494019600652427411464) (lf 2007267) (lf 2007267))) (node (node (lf 47830836387863) (lf 1116987273641295883) (lf 882809992917844030) (lf 47830836387863)) (node (lf 65425170161703) (lf 8412616103305648078876) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698586323) (lf 1144030862041055308) (lf 14698586323) (lf 14698586323)) (node (lf 3326211) (lf 765699906978791436) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 1035937874518523976) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 981879282807177260) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070879) (lf 1103496267042521096) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 7453277320681902964756) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3359043) (lf 909808495569223700) (lf 286739)) (node (lf 6644097059) (lf 1026937269984591883) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 16443179168) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3391859) (lf 7453367395972985421850) (lf 221195)) (node (lf 101166882275464) (lf 94563100622872) (lf 101166882275464) (lf 101166882275464)) (node (lf 56630151028807) (lf 7822284278442500816950) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071985919098699946) (lf 828744803935240200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 900805696441352220) (lf 855785095410728998) (lf 1543675923)) (node (lf 106114751783085) (lf 1035953265466703896) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 8634103152771341254720) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 8191210127429340741640) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671595675) (lf 1035926879670681652) (lf 7305793463174249873470) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 8412697168098940895260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 981901273039814740) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7453277316283856453644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3244363) (lf 7453223278585886048278) (lf 1335443)) (node (lf 55528894275589) (lf 136348770959446) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194305118368) (lf 9371765743541136310324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139018789) (lf 1103492971191943216) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293049477) (lf 3383707) (lf 999890387479543846) (lf 95118293049477)) (node (lf 3288703019) (lf 1035926877187244056) (lf 3288703019) (lf 3288703019)) (node (lf 1035941177349128326) (lf 1035927976699068470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 7453178234893030866952) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46730922074131) (lf 1053928081825431563) (lf 891803992664358950) (lf 46730922074131)) (node (lf 3557187603) (lf 7084360458003596869660) (lf 3557187603) (lf 3557187603)) (node (lf 14966972619) (lf 8634031099575349706824) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 936823496263729160) (lf 25233924200) (lf 25233924200))) (node (node (lf 88521223397517) (lf 981884783385329718) (lf 909834883848290372) (lf 88521223397517)) (node (lf 12819341483) (lf 810742496698466348) (lf 12819341483) (lf 12819341483)) (node (lf 12765570287405265141786) (lf 1035947767908483158) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 828744804740546580) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 7453340372176197894166) (lf 10000343173)) (node (lf 125905692565637) (lf 1117018061242564708) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 98961818484788) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 1103512764549021776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 98965106622488) (lf 999906880153960516) (lf 1433745)) (node (lf 792728653582860428) (lf 1053947873035026456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455614661) (lf 8634058111277509328950) (lf 114912455614661) (lf 114912455614661)) (node (lf 1949872) (lf 7305649318299359805448) (lf 1949872) (lf 1949872))) (node (node (lf 117110136348821) (lf 94563100622859) (lf 909820590197129258) (lf 117110136348821)) (node (lf 99517816152213) (lf 8633895967397272535068) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712329) (lf 8634112164368642523208) (lf 1712329) (lf 1712329)) (node (lf 140204243271902) (lf 666609717644263436) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8117414157133615890572) (lf 1035933476740448320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548461) (lf 8633941012189639344172) (lf 1548461) (lf 1548461)) (node (lf 14832803997) (lf 9150621013826612281444) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 87970863185940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3178857) (lf 882793498230161434) (lf 1368199)) (node (lf 127005875364007) (lf 774704900767711256) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 1053941275965440052) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 6051198663690790535176) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 126452897726488) (lf 828759099465662500) (lf 3288473609)) (node (lf 11879702695) (lf 139646433067032) (lf 11879702695) (lf 11879702695)) (node (lf 99740291179273090748661770) (lf 1026926274868248640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 8191120055436793167880) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 864790093830291508) (lf 104465953521726) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 981870486714155036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 136347495612492) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 999887087602483212) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 1144024265575612488) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1116987273641558060) (lf 12953575607) (lf 12953575607)) (node (lf 1144036915530023070) (lf 1103463281961631756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522869) (lf 909828289731313684) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 720660612841160726) (lf 1106053)) (node (lf 15235063971) (lf 1053958870366240852) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028272) (lf 8634112148975479734316) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 134704134357072) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3252619) (lf 7674737332057157451802) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1026915279751708696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687948871) (lf 8486367065097252634678) (lf 56630687948871) (lf 56630687948871)) (node (lf 827469) (lf 7453160220494521352200) (lf 827469) (lf 827469))) (node (node (lf 10134659219) (lf 954848888546885643) (lf 936849888703545382) (lf 10134659219)) (node (lf 12953460909) (lf 1053968763756265496) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 954873077803089992) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7674728314962298044424) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579283) (lf 1116991671687872523) (lf 7453376422963449479230) (lf 10671579283)) (node (lf 106115288719541) (lf 8634103132980131954716) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419007622332438) (lf 8412697198885266473044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 936849886958714892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7453232285785140805654) (lf 1089541)) (node (lf 11611185315) (lf 1035947767908483083) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 8412580087702768582708) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 134704134553680) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 774704907479523466) (lf 3539327) (lf 909823892490108976) (lf 774704907479523466)) (node (lf 3288703013) (lf 864791188308672536) (lf 3288703013) (lf 3288703013)) (node (lf 40136939708425) (lf 8043735279319965663286) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 747685508200841224) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029701) (lf 1116978478823964700) (lf 8781559997477323096102) (lf 29138736029701)) (node (lf 12148170915) (lf 8043591149838238384156) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1026930672914841672) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 720657313635139596) (lf 2007229) (lf 2007229))) (node (node (lf 88521223348365) (lf 1035927976698888203) (lf 7674755370644922777670) (lf 88521223348365)) (node (lf 12819259563) (lf 8633886968994110799916) (lf 12819259563) (lf 12819259563)) (node (lf 122610245066907) (lf 1035953265466703958) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 675621314945531924) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 56628540137507) (lf 1053968763756265483) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734143692867) (lf 1053941275965358132) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941351) (lf 720652915320127496) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 109960491499544) (lf 999907979665588294) (lf 1695883)) (node (lf 1433647) (lf 109956934729752) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 9150611981338590085174) (lf 114912455614601) (lf 114912455614601)) (node (lf 974947) (lf 6494001586253917896712) (lf 974947) (lf 974947))) (node (node (lf 954862087519248530) (lf 981879282806915083) (lf 7453340386469849055280) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 864776896133988380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 9371999941716876279880) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 109960491532360) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 900814489246040108) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 9150639029324633423974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209157) (lf 3342697) (lf 7453223280784909303834) (lf 40133852209157)) (node (lf 11208532105) (lf 85767007469592) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 8634058110177997701172) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361843598295112) (lf 7231790284410349322248) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 9731940489) (lf 136348502523928) (lf 936849888569327652) (lf 9731940489)) (node (lf 12819226795) (lf 1035944469373550616) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 8043735284817523802176) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691))) (node (node (lf 100065692762246) (lf 954862086109429812) (lf 999906881764573252) (lf 100065692762246)) (node (lf 101717107957911) (lf 1116978477548535836) (lf 101717107957911) (lf 101717107957911)) (node (lf 186922681647124) (lf 1117012562409111628) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293449) (lf 6272640659568023879692) (lf 3293449) (lf 3293449))) (node (node (lf 10805829789) (lf 125351037075467) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372703) (lf 8412670155297269645356) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826977) (lf 134700913033236) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 7453340371076686266388) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 882786897804951572) (lf 90117)) (node (lf 12953329809) (lf 136348502523980) (lf 12953329809) (lf 12953329809)) (node (lf 12819292319) (lf 1026915279752052780) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 134702523662358) (lf 1712289) (lf 1712289))) (node (node (lf 9740205143286557491204) (lf 3244399) (lf 7453250302382673575962) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 1053928081825431576) (lf 11879620745) (lf 11879620745)) (node (lf 1026937276495052932) (lf 9150611980239078457396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411962059) (lf 666607518621007880) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 810733703893778460) (lf 7674755351953225105444) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 125351037157400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8634058124478159274122) (lf 1026926274868330560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007221) (lf 999900281473581064) (lf 2007221) (lf 2007221))) (node (node (lf 153933305790472) (lf 981883683873701940) (lf 1071965575314260038) (lf 153933305790472)) (node (lf 135802102669463) (lf 8486457122796149047324) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804037) (lf 1144039658134208588) (lf 14832804037) (lf 14832804037)) (node (lf 3260685) (lf 747674510937079820) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3260743) (lf 747685509140365334) (lf 1138823)) (node (lf 15235113123) (lf 119852807929867) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 7084369478396991160372) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 134701181108260) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217805837) (lf 3473785) (lf 936833391868379162) (lf 42334217805837)) (node (lf 15772000427) (lf 864790088797028376) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520195) (lf 8412616117599299239990) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 720660611901636616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 981870490002604060) (lf 7453340380972290916390) (lf 12013723795)) (node (lf 11879686289) (lf 774704902915325980) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 1053952271081635912) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 891787499989942280) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 900819990092513334) (lf 909831585313407038) (lf 15944730714125)) (node (lf 16711622839) (lf 9150638988642703196188) (lf 16711622839) (lf 16711622839)) (node (lf 16711852233) (lf 9150611997831264501844) (lf 16711852233) (lf 16711852233)) (node (lf 3326231) (lf 891789699013197836) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 855785094336987158) (lf 1409392645)) (node (lf 12148121765) (lf 1144034160575987723) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 900818887292551220) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 134703328591940) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 136348502523915) (lf 122058140024926) (lf 647185)) (node (lf 103915460059301) (lf 1026920777309929496) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 9371900852629469298742) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 891800696276959240) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 819749693805658123) (lf 909828291207708714) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 9371756723147742019612) (lf 1466531) (lf 1466531)) (node (lf 12396576851988690042896) (lf 8412697192288196706376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563640414) (lf 828743704692031500) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914386137229) (lf 1144014369970962486) (lf 8781587038866296668234) (lf 103914386137229)) (node (lf 104466222563498) (lf 8412535047308448284716) (lf 104466222563498) (lf 104466222563498)) (node (lf 990912328639266970) (lf 1144040757645852758) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178789) (lf 765699907515662356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3318163) (lf 891795196571336726) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1144040757645852683) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042086981) (lf 8486457135990288580660) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7231754255613330292744) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695903) (lf 116557561364504) (lf 1071967772726902858) (lf 1695903)) (node (lf 3154468903) (lf 1144024264971190296) (lf 3154468903) (lf 3154468903)) (node (lf 14027399305) (lf 900825484362317888) (lf 14027399305) (lf 14027399305)) (node (lf 679987) (lf 7674593206973476683784) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1035922481624170540) (lf 8191264192615101841456) (lf 30238247673875)) (node (lf 34638307680295) (lf 7822320292945868685340) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151171) (lf 1035944469373550668) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 828747003226963980) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 981894678989979720) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 9150485875051465343020) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 134702523547656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 828755799856988180) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 891794097059708948) (lf 155659)) (node (lf 2885984291) (lf 116557292945492) (lf 2885984291) (lf 2885984291)) (node (lf 140200551833775) (lf 8634058105779951190060) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806339) (lf 1103492969715548186) (lf 6778806339) (lf 6778806339))) (node (node (lf 900799099506311300) (lf 3342703) (lf 936849887898239002) (lf 900799099506311300)) (node (lf 101166882275492) (lf 819749693805658136) (lf 101166882275492) (lf 101166882275492)) (node (lf 47833655337027) (lf 9371981916323250487348) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857656139946) (lf 6124994647185017716744) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14027202705) (lf 819740897712504843) (lf 7453250308979743342630) (lf 14027202705)) (node (lf 1369121227842879504) (lf 1035947767908483096) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5167996941) (lf 8412697187890150195264) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1026919680415924276) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 1026906483659030556) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 1117021358502264908) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3457353) (lf 909815095725998102) (lf 1204363)) (node (lf 29140078338053) (lf 128649974693899) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115557105825) (lf 8043600170231632674868) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806309) (lf 1103496269055787046) (lf 6778806309) (lf 6778806309))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 891803996422455334) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 98961818288152) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 954863182198439990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 7010456377123196321800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 1035913685262712860) (lf 7453376409769309945894) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8486276978811053899804) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 8043735289215570313288) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 909801898499457032) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279038238836817932) (lf 954863182198259723) (lf 891820485338775620) (lf 1279038238836817932)) (node (lf 16711688377) (lf 7379508371979579588652) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 9150639019429028773972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 8781559983183671934988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 936849887629803542) (lf 4630683653)) (node (lf 15369412773) (lf 1053967664244621323) (lf 15369412773) (lf 15369412773)) (node (lf 13624729795) (lf 8633977045384704884788) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103503968053215306) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 94567060045848) (lf 891820489096872004) (lf 1187979)) (node (lf 103915728511117) (lf 105558888153112) (lf 103915728511117) (lf 103915728511117)) (node (lf 99135754491495030974873608) (lf 1053942375477067830) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9372022478413690945710) (lf 87970057879560) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136283283) (lf 900814492534374444) (lf 7453376411968333201450) (lf 117110136283283)) (node (lf 169328347856916) (lf 819740899860201500) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027448521) (lf 8634103157169387765832) (lf 14027448521) (lf 14027448521)) (node (lf 140204310388927) (lf 7453151215494289850380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615939732) (lf 105562176667712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465551409306) (lf 7822284272944942678060) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853149) (lf 9150639022727563657306) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 891800697082265620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3408231) (lf 936831192845123606) (lf 581639)) (node (lf 15503581351) (lf 1117021359777448042) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 981883680853770292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 8190984947447971807240) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 125353386082328) (lf 7453232293481722200100) (lf 1140957193)) (node (lf 7449468967) (lf 126450682920984) (lf 7449468967) (lf 7449468967)) (node (lf 58829979623499) (lf 9371846814931498893376) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 828755799051681800) (lf 2007251) (lf 2007251))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 891817192172601406) (lf 47832447000599)) (node (lf 65424633159703) (lf 8486403079600620503068) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 125351037157452) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 882793497290637324) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1053952273028038728) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 1026915279751970860) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114587343) (lf 1103503963624030216) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 855785094202769428) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3457347) (lf 8781559987581718446100) (lf 548883)) (node (lf 11208532131) (lf 1026937272601968724) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 8634103141776224976940) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 134703329050692) (lf 7181459523) (lf 7181459523))) (node (node (lf 352267) (lf 3424627) (lf 7674728324857902694426) (lf 352267)) (node (lf 101166882259080) (lf 954857684640038936) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630687899719) (lf 864791189785149494) (lf 56630687899719) (lf 56630687899719)) (node (lf 876645) (lf 7010438362724686807048) (lf 876645) (lf 876645))) (node (node (lf 1812111379) (lf 85767007469579) (lf 882806693175001126) (lf 1812111379)) (node (lf 11879702701) (lf 1053967664244621336) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 855758702970912776) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194837147) (lf 1053941277911760948) (lf 7453367415764194721854) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 9150566931048665137180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1053958868151484500) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 882806691430170636) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3260747) (lf 828753600967917590) (lf 1597587)) (node (lf 10773132750418740527108) (lf 139647037456470) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305052832) (lf 864790089602433076) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778560549) (lf 134701986414640) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 891806195445710890) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1053941275965161496) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1053942375476985910) (lf 1646665) (lf 1646665)) (node (lf 16040943847) (lf 7674539163777948139528) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004465171) (lf 1053928084040663068) (lf 7674755353052736733222) (lf 29139004465171)) (node (lf 3691405347) (lf 7379508363183486566428) (lf 3691405347) (lf 3691405347)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 16712130745) (lf 999873891047030792) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914654638235) (lf 981884780365135883) (lf 8191291225207982391364) (lf 103914654638235)) (node (lf 12685041835) (lf 8043591158634331406380) (lf 12685041835) (lf 12685041835)) (node (lf 122610379350219) (lf 1053962166686400598) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277083) (lf 7231799298206673846292) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 8191210135125922136086) (lf 11074084997)) (node (lf 125906229436549) (lf 1144039658738401380) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 981883680853688372) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 98965375057944) (lf 107762877792324) (lf 1695889)) (node (lf 846773498580123788) (lf 1144019866924613656) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13490512069) (lf 9371927874227233570870) (lf 13490512069) (lf 13490512069)) (node (lf 15973613744) (lf 7453223270889304653832) (lf 15973613744) (lf 15973613744))) (node (node (lf 117110136283269) (lf 94567328743468) (lf 8781559999676346351658) (lf 117110136283269)) (node (lf 103916265447573) (lf 9371765730346996776988) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 9150620998433449492552) (lf 14027399313) (lf 14027399313)) (node (lf 140204243271870) (lf 8781316788803793485836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 1053947874981527616) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 9371810775139363586092) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 9371981942711529554020) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 828752501322055700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3211625) (lf 891800697484918810) (lf 1630343)) (node (lf 8486322024707295297670) (lf 819740897712504856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182403) (lf 1144013269855027252) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361843598311524) (lf 6124985639985762959368) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5435957257) (lf 126450682494987) (lf 7453277329477995986980) (lf 5435957257)) (node (lf 12819243183) (lf 116554004594712) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233317385855918090) (lf 1035933474257207360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 100615985488019) (lf 900818890580885556) (lf 891820490707484740) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 1026906483658948636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 981901281160872082) (lf 139646433149004) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 87970326315020) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 116553870311435) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 1144008871808434220) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 1103466580496564236) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 936849887495585812) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 828747003898052630) (lf 1138821)) (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 21475369008) (lf 9150620983040286703660) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 16442982504) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3375481) (lf 7674755346455666966554) (lf 1400971)) (node (lf 10994736874783114616842) (lf 1035922479140667416) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 98530627489893313900199942) (lf 900819986133090358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827437) (lf 7674521149379438624776) (lf 827437) (lf 827437))) (node (node (lf 10403094675) (lf 954848892238331932) (lf 999900283486847014) (lf 10403094675)) (node (lf 11879686289) (lf 1144040757645852696) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 109956934762568) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 8191237149027105013768) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698143899) (lf 1116991672963498036) (lf 7674737351848366751806) (lf 14698143899)) (node (lf 12416639157) (lf 9150611967044938924060) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248573974) (lf 9150566961834990714964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 101164465848332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7674593214670058078230) (lf 872488965)) (node (lf 12148056227) (lf 1053962166686400523) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 8486367063997741006900) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 16443179112) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 774704907278172292) (lf 9059893259) (lf 107764488863812) (lf 774704907278172292)) (node (lf 3288702989) (lf 900819985864507416) (lf 3288702989) (lf 3288702989)) (node (lf 57729796874311) (lf 8412670160794827784246) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718439) (lf 765699906710355976) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074117) (lf 1144000076319801372) (lf 8191291208715307974694) (lf 46730922074117)) (node (lf 12148170899) (lf 8412526031313100505116) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1035937872303800392) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 6051198665889813790732) (lf 1810621) (lf 1810621))) (node (node (lf 103914654638229) (lf 1035927979182309430) (lf 8191291226307494019142) (lf 103914654638229)) (node (lf 12819259547) (lf 9150395803058917769260) (lf 12819259547) (lf 12819259547)) (node (lf 122610245001371) (lf 1053967664244621398) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 720660612706942996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 882787997316579350) (lf 13221601413)) (node (lf 56628540203047) (lf 1053968765970890854) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 1116991671688069172) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 9060319256) (lf 108862389420102) (lf 1302663)) (node (lf 3288719403) (lf 981894675969933336) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 9371972910223507357750) (lf 13490512009) (lf 13490512009)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 954862087049461892) (lf 1026915279751708683) (lf 7453376415266868084784) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 8412580074508629049372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 9372062992111659581512) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 7453160222693544607756) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 954873081225707592) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8043681230626878980140) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418639) (lf 9372063008604333998182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 7305658332095684329492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3391851) (lf 828753601236353050) (lf 40133852274697)) (node (lf 12416589991) (lf 85767678558232) (lf 12416589991) (lf 12416589991)) (node (lf 1026937276696404162) (lf 9150566944242804670516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 136348770959384) (lf 101166076461092) (lf 10805715085)) (node (lf 16040452267) (lf 1053958868151468056) (lf 16040452267) (lf 16040452267)) (node (lf 981897982089117834) (lf 8412670166292385923136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1108019663920054450) (lf 882806691161735176) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100066162565254) (lf 954862082686615563) (lf 107764488405060) (lf 100066162565254)) (node (lf 105015777091751) (lf 1144000075715411996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531270608053633044) (lf 1144034160575987788) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 12953329823) (lf 125353654517836) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117047) (lf 8486457131592242069548) (lf 140200686117047) (lf 140200686117047)) (node (lf 14966988961) (lf 1103475377126588436) (lf 14966988961) (lf 14966988961)) (node (lf 3211583) (lf 7305793440084505690132) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7453376399873705295892) (lf 155653)) (node (lf 864779649745649808) (lf 136347495530507) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 17114325175) (lf 1053936877918928940) (lf 17114325175) (lf 17114325175)) (node (lf 122060556337312) (lf 1103492969447112726) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 9740205143287027277830) (lf 3260783) (lf 7453277323980437848090) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 1116978477548142616) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276696404100) (lf 9371972909123995729972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407411962027) (lf 8781316786604770230280) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 810733698323546123) (lf 8191264186018032074788) (lf 14026940553)) (node (lf 1450033) (lf 128649974693912) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 1035933474257289280) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 101164197412872) (lf 2023543) (lf 2023543))) (node (node (lf 153933305774088) (lf 981883680853491723) (lf 936859785516154954) (lf 153933305774088)) (node (lf 105015642841255) (lf 8634031075386093895708) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803989) (lf 1053968763756265548) (lf 14832803989) (lf 14832803989)) (node (lf 3293453) (lf 8781397853597086302220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3293511) (lf 101165808402454) (lf 1204359)) (node (lf 8338730055520019054755) (lf 126452897726550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 7379517383576880857140) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 1103512761596231716) (lf 15772442787) (lf 15772442787))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 891802896910827556) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 900818886352863256) (lf 15772016811) (lf 15772016811)) (node (lf 127007486189767) (lf 8486403093894271664182) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438291535) (lf 6125012661583527231496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 1026906483658555399) (lf 855775195645329446) (lf 14161207443)) (node (lf 1581233) (lf 7822194192156302082076) (lf 1581233) (lf 1581233)) (node (lf 7449862223) (lf 1117002666804346952) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 8781541966586139164680) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 100060658843659) (lf 936853183077679166) (lf 1279038238836817932)) (node (lf 12953526453) (lf 9371999917527620468764) (lf 12953526453) (lf 12953526453)) (node (lf 2040009) (lf 9371972926716181774420) (lf 2040009) (lf 2040009)) (node (lf 3408153) (lf 8781541968785162420236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 882806692101259286) (lf 2483134469)) (node (lf 11611185285) (lf 1035953267681312868) (lf 11611185285) (lf 11611185285)) (node (lf 13624713411) (lf 8043681235024925491252) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1103496271203270726) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 85770966892568) (lf 12349341800) (lf 647199)) (node (lf 95119232770189) (lf 1053942375476805656) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 981884780365398070) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485287) (lf 909815094786473992) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980732527781374738436) (lf 819749699509993516) (lf 101166479114282) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 7084369465202851627036) (lf 1466515) (lf 1466515)) (node (lf 1513254010252525584) (lf 9150566955237920948296) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1720444884563640382) (lf 7010429357724455305228) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572181645) (lf 900825487650652224) (lf 999910174930747466) (lf 121506572181645)) (node (lf 104466222563482) (lf 8633895976193365557292) (lf 104466222563482) (lf 104466222563482)) (node (lf 999919527894007962) (lf 8634103167064992415834) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 792721505279934484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3342687) (lf 7674755344256643710998) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1144040758518464614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 8634031088580233429044) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108012517094375590) (lf 7305541231908302716936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 9060401176) (lf 114359947558992) (lf 1695919)) (node (lf 4228243499) (lf 116553870311448) (lf 4228243499) (lf 4228243499)) (node (lf 936859236700815496) (lf 8043681241621995257920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1666396739890462770) (lf 8191102041038283653128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47830433718291) (lf 1053936880133685292) (lf 909823888732012592) (lf 47830433718291)) (node (lf 30239992635415) (lf 900805693153017884) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 1053958868151468108) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 7453178237092054122508) (lf 3293443) (lf 3293443))) (node (node (lf 12819112095) (lf 1026930675263766600) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956087) (lf 954857684640301100) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070927) (lf 1103490769484300296) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7453250299084138692628) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 7674755343157132083220) (lf 286731)) (node (lf 2886000675) (lf 116554004594699) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833759) (lf 9150566939844758159404) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 134701181567012) (lf 7181492323) (lf 7181492323))) (node (node (lf 1138699) (lf 3482023) (lf 7453340374375221149722) (lf 1138699)) (node (lf 96768164659336) (lf 864785690750451736) (lf 96768164659336) (lf 96768164659336)) (node (lf 56629748359235) (lf 9150639001836842729524) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857655943338) (lf 6272568599774962565128) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7674638256168252833928) (lf 819740903416971292) (lf 828759099599880230) (lf 7674638256168252833928)) (node (lf 1369129474381430800) (lf 1117012562409111576) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388872717) (lf 9371927879724791709760) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7453340364479616499720) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033204142090) (lf 1035926879402246196) (lf 114361558171728) (lf 10404368998033204142090)) (node (lf 7010591510958326464662) (lf 1053928081825906716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470487) (lf 1144042956669141068) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 765688909446594572) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3162443) (lf 999887088273571862) (lf 1335435)) (node (lf 55528894341157) (lf 136348502523990) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 8412535051706494795828) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 134701315325990) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3416479) (lf 909818394931970086) (lf 95117487743109)) (node (lf 26941055131685) (lf 981883680853491736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035937878814244998) (lf 100061330112566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503584176538449985582) (lf 7231817306008113594376) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1220629) (lf 1035913683047514123) (lf 7674737338654227218470) (lf 1220629)) (node (lf 3691421747) (lf 8633850931400998748188) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 8412670170690432434248) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 8781559980984648679432) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 156132597465100) (lf 100064618528822) (lf 8781541999571487998020) (lf 156132597465100)) (node (lf 1116998273120780468) (lf 810742496027377708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275530) (lf 9371999948313946046548) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 1071933684510949388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 101165136936982) (lf 4630814725)) (node (lf 15369281669) (lf 1117018060974129252) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 9371846808334429126708) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 134703731245130) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187975) (lf 94560952975371) (lf 909834887606386756) (lf 1187975)) (node (lf 103915460010125) (lf 1026926274868150296) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532526851584983048) (lf 1116992771199778870) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040730801) (lf 1071944681372106760) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516339626117) (lf 94563100622855) (lf 7674755355251759988778) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 8043600157037493141532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027448521) (lf 9150611991234194735176) (lf 14027448521) (lf 14027448521)) (node (lf 140204310257855) (lf 7674512144379207122956) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414157133615939724) (lf 1026926277217255488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581245) (lf 864785692227010604) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 9372063002007264231514) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 909815095591780372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3457383) (lf 765699907918315546) (lf 1122439)) (node (lf 15503646887) (lf 1144050653854679160) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 1026919677798563892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 125351036649483) (lf 828755800930730020) (lf 3288473613)) (node (lf 7449600047) (lf 128649974611992) (lf 7449600047) (lf 7449600047)) (node (lf 58829979639883) (lf 954868679756578880) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 7305676339897124077576) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 819754097288069172) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 11437260579116744491030) (lf 8633977032190565351452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916691) (lf 126450683002956) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 891800696545394700) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 1117002667811340360) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608588390430) (lf 1035922479140929580) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587295) (lf 134699302060040) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 882806691967041556) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 936830093333495828) (lf 548899)) (node (lf 11476967587) (lf 1035944471588290644) (lf 11476967587) (lf 11476967587)) (node (lf 21475369022) (lf 9150611975841031946284) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 134703463268422) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3473779) (lf 882790196339834906) (lf 614411)) (node (lf 58826892337187) (lf 94563771711512) (lf 58826892337187) (lf 58826892337187)) (node (lf 56630151012419) (lf 8043645207327418089526) (lf 56630151012419) (lf 56630151012419)) (node (lf 876621) (lf 7231799291609604079624) (lf 876621) (lf 876621))) (node (node (lf 1812127763) (lf 85771235721244) (lf 891813892429758502) (lf 1812127763)) (node (lf 1450159) (lf 1117018059967332376) (lf 1450159) (lf 1450159)) (node (lf 5436465223) (lf 9371972915721065496640) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7305793433487435923464) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 1053941278180196404) (lf 7674728344649111994430) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 9371927859933582409756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 1117009263874195540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490065) (lf 891813890684928012) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7010510428015306260502) (lf 1597603)) (node (lf 10773348923200854310916) (lf 139646433148939) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194036617376) (lf 864790090273521716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134550210374361710628) (lf 134703463465030) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 702640716170477700) (lf 3441023) (lf 909820593955225642) (lf 702640716170477700)) (node (lf 3020251149) (lf 1116991671687872536) (lf 3020251149) (lf 3020251149)) (node (lf 44535120453701) (lf 1116992771199696950) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 8191047997842755108872) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004497941) (lf 1116978478555529244) (lf 8191264187117543702566) (lf 29139004497941)) (node (lf 12282405043) (lf 810733699934355484) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 9371900862525073948744) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 5534689831825006821388) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86322065875085) (lf 1026920777309929483) (lf 936856481612562500) (lf 86322065875085)) (node (lf 12685041819) (lf 8412526040109193527340) (lf 12685041819) (lf 12685041819)) (node (lf 121510733373595) (lf 1117012562409111638) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 855766399552307222) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1144039658134208523) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1026919677798481972) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 5534653800828964536328) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 100064618266648) (lf 909835987118014534) (lf 1302667)) (node (lf 846771849111306380) (lf 109956263641112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 8486529194683838267446) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973613744) (lf 8191093033839028895752) (lf 15973613744) (lf 15973613744))) (node (node (lf 810733704834072708) (lf 954857684640038923) (lf 891813893100847152) (lf 810733704834072708)) (node (lf 101716973625493) (lf 864776895462899740) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 9371981927318366765128) (lf 14027399313) (lf 14027399313)) (node (lf 140204243140798) (lf 720658413146783756) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 1116998270033264704) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 900814488574951468) (lf 12953559221) (lf 12953559221)) (node (lf 52232909938767) (lf 9150639028225121796196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7453223277486374420500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3228009) (lf 909815095994433562) (lf 1122313)) (node (lf 11879637157) (lf 864776894657298456) (lf 11879637157) (lf 11879637157)) (node (lf 125908377215173) (lf 8412697181293080428596) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 6272559592575707807752) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5436219409) (lf 126453166161944) (lf 891813892295540772) (lf 5436219409)) (node (lf 16040468655) (lf 981901273039798296) (lf 16040468655) (lf 16040468655)) (node (lf 99740291233317385788735498) (lf 1053947873035124800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 98961147199499) (lf 909834889216999492) (lf 819742003734659206)) (node (lf 11437512784544503480342) (lf 1035913683047907356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 1026940568519524428) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 828752500785184780) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104918) (lf 9328836684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 954857684774584364) (lf 12953575583) (lf 12953575583)) (node (lf 14967087265) (lf 134700912967692) (lf 14967087265) (lf 14967087265)) (node (lf 3408183) (lf 999900282278887444) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7010456384819777716246) (lf 1204357)) (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421881) (lf 9150638997438796218412) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 1103473179177041956) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3408249) (lf 8191264180520473935898) (lf 1663115)) (node (lf 10994736874783047434250) (lf 1053936877918584856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 98531217785703672605851654) (lf 7822320307239519846454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 630829) (lf 8191029983444245594120) (lf 630829) (lf 630829))) (node (node (lf 12013707411) (lf 85770967367708) (lf 101166210678822) (lf 12013707411)) (node (lf 1450157) (lf 1117021358502264856) (lf 1450157) (lf 1450157)) (node (lf 6375989323) (lf 981894675969966152) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 882780300735184904) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 1144013270459334708) (lf 891817186803892286) (lf 14698111123)) (node (lf 136901614297269) (lf 9371972895929856196636) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038389123694614) (lf 9371927890719907987540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227927) (lf 7453340366678639755276) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 8191102048734865047574) (lf 1409359877)) (node (lf 15369281699) (lf 1117012562409111563) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 8633941016587685855284) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 134706147819630) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 139275) (lf 98965106622475) (lf 108864000491590) (lf 139275)) (node (lf 3020201997) (lf 100060658843672) (lf 3020201997) (lf 3020201997)) (node (lf 44535120453641) (lf 8486457137089800208438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 792721504474628104) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 1144000075715018763) (lf 828759099868315690) (lf 46732801155093)) (node (lf 1499315) (lf 8486313007608072929308) (lf 1499315) (lf 1499315)) (node (lf 44535523156041) (lf 1053952271081717832) (lf 44535523156041) (lf 44535523156041)) (node (lf 16376365244) (lf 6124985642184786214924) (lf 16376365244) (lf 16376365244))) (node (node (lf 121506840682645) (lf 1053942377691824182) (lf 936857581124190278) (lf 121506840682645)) (node (lf 12819194011) (lf 9371756731943835041836) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867210) (lf 1117018059967332438) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 7453178241490100633620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7453376400973216923670) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1117019160485757030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 1144013269854945332) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 6272523563778688778248) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 9328754712) (lf 936859783905542218) (lf 1433735)) (node (lf 3288719399) (lf 1026930672914726936) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 9371981917422762115126) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 7231871349203642138632) (lf 974899) (lf 974899))) (node (node (lf 7822230220957683957892) (lf 1026915282369413164) (lf 7674737344151785357360) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 8633941003393546321948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 116554004594764) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 7674521151578461880332) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 954873081494143048) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 8412616112101741101100) (lf 12685058205) (lf 12685058205)) (node (lf 69825364418591) (lf 1103463281693196296) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309867) (lf 7453232284685629177876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3441003) (lf 7305658335394219212826) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 981870486713761816) (lf 11879637129) (lf 11879637129)) (node (lf 954873085387358340) (lf 9371927873127721943092) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181262891) (lf 7453151213295266594824) (lf 7181262891) (lf 7181262891))) (node (node (lf 11879456909) (lf 139647037456408) (lf 7453340379872779288612) (lf 11879456909)) (node (lf 12819226791) (lf 1117009263874179096) (lf 12819226791) (lf 12819226791)) (node (lf 1053955576127045770) (lf 8634031095177303195712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040053) (lf 891813890416492552) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 954862086377865268) (lf 909835988728627270) (lf 819742003734659206)) (node (lf 105015777091735) (lf 954848888681562140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 1035953265466703948) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 126450682920971) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200686117039) (lf 8634031084182186917932) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810641) (lf 134702523645972) (lf 1810641) (lf 1810641)) (node (lf 3244351) (lf 7453367392674450538516) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7674737328758622568468) (lf 286725)) (node (lf 1335331) (lf 136348770959436) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1116987273641639980) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 134700913082394) (lf 1859683) (lf 1859683))) (node (node (lf 13490004101) (lf 3285391) (lf 891813891624452122) (lf 13490004101)) (node (lf 12416589961) (lf 1144000075715018776) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 8634112153373526245428) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 5682272789415183171592) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 810733704162213916) (lf 909817291662245924) (lf 11879587985)) (node (lf 35737416622125) (lf 139646433148952) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921869) (lf 1053947873035206720) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 1071957875511640072) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 981883684142137396) (lf 999910180299456586) (lf 1269787)) (node (lf 105015642742935) (lf 9150539909450900865052) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295802005) (lf 1117019159478976588) (lf 14295802005) (lf 14295802005)) (node (lf 3326221) (lf 828755799320117260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3342663) (lf 855771900197453846) (lf 1335431)) (node (lf 1351717) (lf 126450683002891) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 819754093328646196) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 909817295420342308) (lf 81000833945388945089052676)) (node (lf 15771984035) (lf 98961147199512) (lf 15771984035) (lf 15771984035)) (node (lf 127007486173379) (lf 8633977046484216512566) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438291503) (lf 6272586614173472079880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013756563) (lf 1026906483658555403) (lf 7305793449980110340134) (lf 12013756563)) (node (lf 1450129) (lf 774704903586414620) (lf 1450129) (lf 1450129)) (node (lf 14027448523) (lf 1144024264971223112) (lf 14027448523) (lf 14027448523)) (node (lf 1144050661371723958) (lf 7674755336560062316552) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 156132597514260) (lf 100064886882358) (lf 7674737355146901635140) (lf 156132597514260)) (node (lf 136902151184565) (lf 9372062967922403770396) (lf 136902151184565) (lf 136902151184565)) (node (lf 16644735176) (lf 9150621005030519259220) (lf 16644735176) (lf 16644735176)) (node (lf 3424537) (lf 7674755338759085572108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 891813891356016662) (lf 4630618117)) (node (lf 15369347237) (lf 1035953265466703883) (lf 15369347237) (lf 15369347237)) (node (lf 14161584323) (lf 8412616116499787612212) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 134703462809670) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 85763786211339) (lf 891817190561988670) (lf 647215)) (node (lf 103915728511141) (lf 105558217064472) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 1026920777310191670) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485263) (lf 936836692550746120) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626131) (lf 864785695515344940) (lf 7453340383171314171946) (lf 99516339626131)) (node (lf 1482805) (lf 819740899189112860) (lf 1482805) (lf 1482805)) (node (lf 1513254010252492816) (lf 9371927884122838220872) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563509310) (lf 7231790286609372577804) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6936696433977169445004) (lf 105562176585792) (lf 999913473465630800) (lf 6936696433977169445004)) (node (lf 104466222497946) (lf 9371765739143089799212) (lf 104466222497946) (lf 104466222497946)) (node (lf 1810651) (lf 9150612001129799385178) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 101165808386068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3514795) (lf 8191264178321450680342) (lf 188423)) (node (lf 15503515811) (lf 1117021359509012586) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 9150539922645040398388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 7453115184498247565320) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842271574581133446) (lf 119855827861528) (lf 122056528953438) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 5771984920) (lf 7449468971) (lf 7449468971)) (node (lf 1663051) (lf 8412616123096857378880) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 8781397851398063046664) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 1116987274648551468) (lf 8781560002974881234992) (lf 30238650343447)) (node (lf 34638307581975) (lf 8043681221830785957916) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1117009263874179148) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 693631315408535564) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1026930675532202056) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956079) (lf 94563771973676) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587355) (lf 1103492968507588616) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 828759098391920660) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 8191264177221939052564) (lf 548875)) (node (lf 3422871587) (lf 981901273039798283) (lf 3422871587) (lf 3422871587)) (node (lf 9371810785588483047582) (lf 9371927868729675431980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913024067) (lf 134701315784742) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3359091) (lf 8191210137324945391642) (lf 106507)) (node (lf 101166211170440) (lf 900814488306286616) (lf 101166211170440) (lf 101166211170440)) (node (lf 47834058006599) (lf 9371999930721760002100) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207784521898) (lf 6493929528659879837704) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1204243) (lf 864776894657298443) (lf 7453277330577507614758) (lf 1204243)) (node (lf 11879702701) (lf 1144034160575987736) (lf 11879702701) (lf 11879702701)) (node (lf 5436448781) (lf 8486529200181396406336) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 7674701293364533772296) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 1035926877187244043) (lf 130854232637544) (lf 10404368998033136959498)) (node (lf 9076653869361651925158) (lf 1116978477548617756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1144050653250650188) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 828759097855049740) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3195211) (lf 87970997403670) (lf 1597579)) (node (lf 55528357404677) (lf 136347495612427) (lf 55528357404677) (lf 55528357404677)) (node (lf 869299194305118384) (lf 8633895980591412068404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1103492970789290026) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3359103) (lf 936839992696242214) (lf 95118293082253)) (node (lf 26941055131661) (lf 1026919677798285336) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177416278150) (lf 1026920777310109750) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503584176538181550126) (lf 7305604282303086018568) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29138736029715) (lf 1035913685531148316) (lf 8191246172719034187814) (lf 29138736029715)) (node (lf 3557187619) (lf 6715425576528734748700) (lf 3557187619) (lf 3557187619)) (node (lf 13893198023) (lf 8486457146985404858440) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 8191291192222633558024) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397525) (lf 100061329932299) (lf 7674755369545411149892) (lf 88521223397525)) (node (lf 12819341491) (lf 7822230229749414133804) (lf 12819341491) (lf 12819341491)) (node (lf 1558295504352788506) (lf 1026940568519524438) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 720658413683654676) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 7305766419586253045782) (lf 9463472261)) (node (lf 125906229502117) (lf 1117018059967332363) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 954862082686812212) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 134704133898320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 94567328481304) (lf 936856485370658884) (lf 1302673)) (node (lf 846773498580123812) (lf 1035933474257109016) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12101532530700077023240) (lf 8412697182392592056374) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1949904) (lf 6125057697579801018376) (lf 1949904) (lf 1949904))) (node (node (lf 117108525670533) (lf 94567060308012) (lf 8191264189316566958122) (lf 117108525670533)) (node (lf 169328347742228) (lf 8412535038512355262492) (lf 169328347742228) (lf 169328347742228)) (node (lf 1712335) (lf 9371972920119112007752) (lf 1712335) (lf 1712335)) (node (lf 140203773386943) (lf 8191020978444014092300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414155484147122316) (lf 1026926274868150283) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 8412580083304722071596) (lf 1548469) (lf 1548469)) (node (lf 1810589) (lf 8634112179761805312100) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 999887088139354132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3539303) (lf 855771900465889306) (lf 1237127)) (node (lf 127005875298467) (lf 1144050654123114616) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 1035926877187522612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 720657313366704136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 125353654517784) (lf 7453250307880231714852) (lf 5435957261)) (node (lf 11879702699) (lf 136347495530520) (lf 11879702699) (lf 11879702699)) (node (lf 99739700883462732043010058) (lf 105558888251456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 7453250292487068925960) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 819754091852234763) (lf 936853188446388286) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 9371846795140289593372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 128649974693964) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 909815095054909452) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 1117002668079775816) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070564040734) (lf 1053936877918847020) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612319) (lf 1103512759717183496) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506485) (lf 891813891221798932) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 999880488116797460) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1035944469373550603) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 9371972904725949218860) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 134703731703882) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3506547) (lf 7453376403172240179226) (lf 1155211)) (node (lf 10994466657705893576714) (lf 981879282806915096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630687883331) (lf 8412580088802280210486) (lf 56630687883331) (lf 56630687883331)) (node (lf 876589) (lf 7305586267904576503816) (lf 876589) (lf 876589))) (node (node (lf 5570224147) (lf 954848891969896476) (lf 909828290939273254) (lf 5570224147)) (node (lf 12953460911) (lf 1144039658134208536) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 9371999937318829768768) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 7453367386077380771848) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 1116991672695062580) (lf 882809987549134910) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 8486529180390187106332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 1144030862041071700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 1026940568519524363) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869298094524989600) (lf 8043645206227906461748) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 134703731900490) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 774698310208405636) (lf 3506559) (lf 891809493980594224) (lf 774698310208405636)) (node (lf 26941055082509) (lf 1144013269854748696) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1144014369366573110) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 693629116385280008) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 1116978477548142603) (lf 909818391173873702) (lf 46731190542357)) (node (lf 1482931) (lf 7822230220953321111580) (lf 1482931) (lf 1482931)) (node (lf 16040714439) (lf 981894675970048072) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 5682263784414951669772) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230797) (lf 1035927978913873974) (lf 999906876395864132) (lf 121506572230797)) (node (lf 12684976283) (lf 8486313016404165951532) (lf 12684976283) (lf 12684976283)) (node (lf 122610245066955) (lf 1144034160575987798) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7453160227091591118868) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 1368103) (lf 1144039659006836836) (lf 1368103) (lf 1368103)) (node (lf 42336097181763) (lf 1035926877187440692) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941383) (lf 5682227753418909384712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 109960223064088) (lf 936857584882286662) (lf 1433739)) (node (lf 846773498580074636) (lf 954873077803057176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399367) (lf 8634103147273783115830) (lf 14027399367) (lf 14027399367)) (node (lf 1704112) (lf 6272640657369000624136) (lf 1704112) (lf 1704112))) (node (node (lf 954848892909928580) (lf 94567328825388) (lf 909828291610361904) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 7822284264148849655836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712273) (lf 9150639012831959007304) (lf 1712273) (lf 1712273)) (node (lf 140203706269886) (lf 828744804203675660) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 109960223096904) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 7822320301741961707564) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 9372063007504822370404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 738671709728833556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 87971265839130) (lf 13745036271621)) (node (lf 12416508069) (lf 900805692213133336) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 8486484157588052852788) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843598311496) (lf 828743704423596040) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10035389090457605734408) (lf 128652189450264) (lf 909828290805055524) (lf 10035389090457605734408)) (node (lf 11745452199) (lf 1026937269984591896) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 954868679890862144) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 86871553228934) (lf 98965375254580) (lf 936856486981271620) (lf 86871553228934)) (node (lf 101717107957927) (lf 1053928081825824796) (lf 101717107957927) (lf 101717107957927)) (node (lf 186922681647172) (lf 1053962166686400588) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227913) (lf 7453223273088327909388) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910173) (lf 119852807847947) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 8043735273822407524396) (lf 17114341567) (lf 17114341567)) (node (lf 1827025) (lf 1103475376589717516) (lf 1827025) (lf 1827025)) (node (lf 3424567) (lf 101165002719252) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7453178242589612261398) (lf 1335429)) (node (lf 15235080355) (lf 1144030862645379156) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 9371999926323713490988) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3424633) (lf 909811794104107034) (lf 1155085)) (node (lf 11745468587) (lf 1116987273641295896) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768226848774) (lf 900819986804178998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1639368545190641708) (lf 675614717875765256) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 14161191059) (lf 85767678558219) (lf 1071957877524906022) (lf 14161191059)) (node (lf 106114751766673) (lf 6641602571436743295004) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 1026930672914759752) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7453376393276635529224) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043492070650799079562) (lf 1144013269854748683) (lf 7674755366246876266558) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 8634112140179386712092) (lf 12953526455) (lf 12953526455)) (node (lf 1745097) (lf 8486529211176512684116) (lf 1745097) (lf 1745097)) (node (lf 3277079) (lf 7453367388276404027404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 900818886621462580) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 1103492972131467326) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 253969) (lf 109960223064075) (lf 111063023747146) (lf 253969)) (node (lf 97318390292645) (lf 954863182198259736) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 8634031089679745056822) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 101165808287752) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 810742494416699403) (lf 7453277332776530870314) (lf 46732801187861)) (node (lf 12282388643) (lf 8633886960198017777692) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252525640) (lf 1117002666804428872) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2089087) (lf 6272559594774731063308) (lf 2089087) (lf 2089087))) (node (node (lf 103914654638221) (lf 1116992772206690358) (lf 999907975907491910) (lf 103914654638221)) (node (lf 12013887643) (lf 7379517379178834346028) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867162) (lf 1144039658134208598) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 738678309751390228) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 7674737329858134196246) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1117019159478976523) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505183301) (lf 8043735278220454035508) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 6493884492663606050824) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 116557292929048) (lf 999910178688843850) (lf 1695879)) (node (lf 4228259887) (lf 1035937872303685656) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 9371999931821271629878) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091))) (node (node (lf 954862087519248516) (lf 1035922481355735084) (lf 891809490222497840) (lf 954862087519248516)) (node (lf 9002857885867424645268) (lf 9371810766343270563868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 981901273039798348) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 109960223178824) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 8486403088396713525292) (lf 12684992669) (lf 12684992669)) (node (lf 12913148743045081579550) (lf 134700912934920) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 8191102047635353419796) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 7453232287984164061210) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 1026906483658555416) (lf 12416508041) (lf 12416508041)) (node (lf 1026930679425286276) (lf 8486529193584326639668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 7674512142180183867400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 774704900767711243) (lf 7453367401470543560740) (lf 14026940557)) (node (lf 16040452263) (lf 1144030862041055256) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398212746) (lf 9371900858127027437632) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007269) (lf 909828288926007304) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 98965106901044) (lf 936857586492899398) (lf 13745439023113)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681532436) (lf 1053967664244621388) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 128649974611979) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117023) (lf 9150539918246993887276) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810593) (lf 1103490770289606676) (lf 1810593) (lf 1810593)) (node (lf 3277119) (lf 7674728321559367811092) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p35768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d8e085852b01cd4d86104825ca6bf0d9c933535d82fe01f29adc81d0ee5494e06492530f114d6618a80e6a6af1ebc40f535583420812996c43f26594a2694480c8a6a70b8c933535182164d329a7c81f105f22ac417534d81360bbc07344ff813a13fa9a5c0fd01cd4d1603280c90f1222a43b98081000e49a2191c32301cd4a2e064928b02dd20862fb86d68f1b03243c4878d115222643b98821268a126a281c09d0a054d2603882f101cd4d1e2618540a67f075c048933ea68b002404053438a5617c29a0c36724e94cfe08a836725914cf601d80a8a6774b2c3ec533981e2146c99353358a26019421f9334a66f019499ac4bd09394cce07885210c8e4c9a936d26d01911e4e3c980c8a6631d041f7532f81921e24454877301014cb633f84f4a657033c06a80b4a6534b2c41e5327897e4a9603292a4a64b1e24064532385560c2a934d26904bd4c6698c80c8912322b444886e4a643110c98fc58708f947f602e91fca637019498d531d80ca021298dc03f00f94a560329282a4eb019494a88630fa20974008800724e94a5603287790f424a52944d28904c54c663c787ff910e1ffa98bc11503aa024c1b3818926024a343d85279802e032493c875ca62b218c3ee531382324c3a988c2f50d954c3e03781f102ed206644c8818a61b046496c48279006209a985c8630f694c263c580c8a4f7032493d8188a60f0bd43675305a5ea106a981d2cb0f014c0608a816c852f024c14b52ff910e1f6a97ec83f10061e1a97dc0a525f31f744318784a5ef025c07e82c925654bd644f8808a5e74bcc5598c65026e2cfa979d2f3026a04f45c252f395f604fc54152f18aba49823b6c76d108d4bbe383872c90af22b442b52eda51a1f6244fc8a1113d4bae3c880c890a3214443388b6908722b442152e985f61b42973d25706914b96192842ea5c70d24970c7f1101e229c39752df81f64a12603cc0d0bae301a96ec52d01cd4b6e07c8766a4c7033c06a9262a5b301bc0f7837d02e94b5e211810104094b5614c92d3819249e43eb52d191521f52967c0c92512499a966c8990f994b2e44c8776a57301a495c52c980ce032494581708ec31f343b088830d554b1e1588298a58b0d2495ed2570e591dfe95e877ea5870ab4960c299257f1f5c95ed29306154aee028920aa57300f403e5259a4b21cb295bc8ab0efd4ad63ea829ca567016405952b185c24a5a957c09300d2083494d8299255b1f2c955c8ab0fad4a2694487cca55301a494d528781da0adc1854767812e013c059475b8f921f443ad87670ee6209494352a78f1a0322952c0c90f121e343ad87610ee62084943d28701014a8e064849d0f1a4a8644c8820a53f1f444318824a53b1f94185529b841a097a94cc43f0b22128294bc0c90f121d6c3ef830aa52b01f4002816ca52722ac3f05291813a4a3e29380e6a51b22643ce528b8f3a4a2644c878c8fcb1d9c3f2528780121272942c0970372498a3ccc8a90f314a0e03e9265819249943b95281910e1eca938d2710f9149fe0ea816ca4fb22a43e447af91561eba40ec8a9103949ee3d7927991561e2a936d26d0f2149de08c81748f3f1e7c44387cea4eb05b403e92738f3249c645487728f2f22ac3cb526f864a10da8ffc09d23fd49b612e926b8ece1f4243dc8ad10f549a63e880c90ece1e42933c20d04b949964548788a4c7015c05951d9a3aa1caa3fcc70723b11dbe35d8752843f1dbc3fc421d843a087c37d52618af2496e423872f0edb1db445248af8e0e496c3b8c771115d497e19286d6a4bb1c24337872aa4b71c1c3a352598696495e44e87eb915a1faa92ac89d0e5d492e381924a8ed7227c3b5880908251dc63b8889b0e5d494e3ad88390a8549462ad8578a49f0f7439e524d8e2a124c2ca524b866a0d62924c12d06951cd637e8734a48f1b8c1a552458e0e1cba10bc217006d490e4228578a4831c4c3a3523f900a1fce45887f28fdb1fb420a876b101148f645788b10fd148ee196834aa47305ac1b8489391261b9291bc7bd108b2284422485590aa22c43dc47a98eda1ea291ac841246722c442a52318ed61fdc1b8522f9082212e458884aa45b04d454c522b878a0f1c1a182a8a4531ef4913c8a10fd94896194831701cd488e11182fb055148860b58596a43f0bdc15446398dfe18e290ec71307ca0dba90dc55b0aed486600e803308f9485e1e283c90136085417c82a8a42b0fdc1e2435186a204740aa51e9889647a2909c09d0a5e112c2814001800e000416e825f24230c2c3e488a90fbd483e1e883c8a41b0f5c39e44a980e612a2905c06d0202022a904c823240f221c3cf5205879e0cdc1ab520381b2037c01b4217842e086437d520180e614bc25451ff8a62140a8fec35502a947ee036810923f3138c04551f7820247d60f18204a3e71b3c36b82f523e314e407351ef820247b603684e1011547ae1aa815ea3d3027429784fa8c03180439e51e78e06092c31f45f58bea1cf28f0c09d088a47828f2c52900e6134422184aaa3c701b408284df0115478629384faa3bf14a426c84a88483094c1208036a3bb0f7c39e4869915a21a28edc65b2391154e2a5855301cd476639691d78e8a475644d91d3916222ba8e8c70b0e5d473e094819ea39b1c34397456b8ad615b401b51cb8dba0d228e4c21b05ee09ca264c4930991) (ReplayFast.packedGroup 6 0xc2a908c06f03c605d43e4c12307951ece15782ad1eed1e7604981d7261606223b3c10123ee1d9c1eb9367085d1e2616f910b20fe075c3c490ac8f234a4c3eb4789812601bc0f181750056007408781191fba1e247bf80ed055e010c0d192fb05351e2608080b50202024c0d081890f66221c3ed937f053502160428789224645648a3908d219202443c8879d1f391e8687e828522d91e7616e8091041a1f223c8c10105ba01b4027916d050a1e4487e808b234603d4156919f255e136432391988f23083416e8285258643f23c4c789210a443c89f90410122075c08a806905d208341b3829d26fa1f643eb87dd113222ac431879d0ff61ed40b883eb07de062420885d7034242e48b1810103ce08123c4c2df0f221e843c4903f1f160d9c3e88801a1de0a148a147d181da01a410482b7242209723c4c2df012608343c48f5b0f930a743eb88ab0fc20abc076830a8f130d9c106809300d20b7c3c447a185be442c83f90391efe024c0eb8067022a03b4157829b0fae1f7445588630f161f843da80c9031206840d190ad1fba040495d8309082208140f3913526d2148489984d922551e4616f83c124ce420c81f81d706ce42d402791430f2203d48fd914c8f230454048806925821f443e4886311521e443d087b50fbe03240b892b50342062c2ea8800a58301a4142936121dd499e16f92c1203e0d9c106809300d2499c3e688990fb20a641569079050a4222960c20d012601a416f829d0fb21f5c3ee88991156218c3e687e10f6a4b0407a935f041a01a402780f905be01b4832808b20d2136412f864720b94b060eb806905be499c1b3902b271a4ad607c93230ecd4a160eb806906ce4c021e0c04f20fe0f0407a913323f642b21e0d039022a075c885809305be0f040d081890f66221c3ed829d041643ac3eac285222d0f0607c82df0ece4acc15592be810b0f049ae912322b242348a38f0d20a201a416e8091041a0754042817f21923fe407d9284810b4ad47fc805701e2083404882dd00d21f5404292c101fe467c26391a28fab02443b988a90faa4b1a960c0f125824e0604b937f855602da95ac0f1041a024416e92b90ee622a495a5285a50a17e415591a105321f5c455878b26d2180c8cf537d81224e229aec3c126fa443c8858ee120fe40e404981d7022a4d740c490ad0342024c16f80fb25664e0c3eb88ab0f164dfa959c093012e0a7414d820b05564acc875535d81e2024c16f87b10f66226444387770fb60a7414d8007055642b403292df26ba3f7298cc11503ae03c4032809305be4e040c7938b0bb34c6496481710bb21e849bd83eea633175c2ea931907dd4e0603280930f621ecc44c88870f3a1f6c980829b02fe0aac85692df1fb94df61e0806905d24df41b3901f20823a6481f809103ae083414e87d90fae226445587770f9a1e2c12f86412702419c2fc902aa71b02440d081b90312044c7db538181e203249b4852120ca41748f29057008202042629068a6fb0ba4034937d1d624214841901f01e2024c10681db24ce49d483a87cd02fe22647de87d925be0aac14c537d85d201a4048938103ae0ba404b913f207e3bbc07890b524ea03ec0bf8fe50372015c05a43ed8dde1a3a1e0d37d07820fb4887910b1dc241fc7bf82df0126075c157829b0fae22ac3c590ad27064dfe03282df26d24ab6301913287db0d9c9bf901e87834df4956937d078202440eb83ed221e442c77090391efe0b7c0328115055e0a6c3ec87d7113222ac3ce87fb02e20fbc2eb938ba15a4e0e2fc913487db075c048806905d20fb477a913f20823e44106811501d600ec14e87d90fae2264455875f0f9a1e2c00b8265019210e424a86410a22456c258c07309610fb6174806901220fb49c0c20d0f130a743ec88990f9a499a1f6d03f1dde3e2c07890b507da17e40eb82e901e249d40bf8fe5228642d401d80690122453c9c086030eaa453438d9369075a1e241a38355115243bc3e18209056e08ca9c0c0f12702075c17490b500d202444e18603229a4da428b8789267e4a2445485910c821dcc8a580810966130c256844322910fb620883ed100317e48a747fda51a1ff21f6c11505d201a40eb809127020fb43fe88011132218c3ce879102e21754064538185d217642eb933ea6fb448c8ac908d228e3c347ce82dd01224df21e0d38307824ab683f90851eca420c03482e9011e4ab21e0d3830122075c9c081d701220ba41e0913f2082083408a9389831e4c2e97f829c87834c2c1e0538787a20f1a985d387022a4c2c2fc90b4a6170ba403481d701224c2a9c3c2e900d2024481f8f5b255b499c15792ad05354e1635a8756a7074e0c83f8367203d4e0e04881d726fe4e06887910b20723dfc16f8115055e063c14d92ffa5fe1eca9bfc09105d20d9c8208e99207e3d6c9bec0f1041a0abc960537b90c620029bbc2e900d2075c1f5937724cd4c2e933818f26161f429bcc73b085d4dde3e688990ff90f061e083cb0dee1a3a668d377222d0f0666885c50b821be439d83c0a6ef0d9c8244837900620da3d6c8a90f594dd60198482a6e702640f69362a3f301b48fc537183c6039a951c4bb25454b4e969829ca3c701548f1536f855a4a5a9b6c2fb0d954dae034825ea6d303d428b80c8a6cf0a14167478f8f1e032298bc069262d4d96085852901cd)) (q (ReplayFast.packedGroup 6 0xb741b0825d04c6082487787df007603b404882dd00d2200493a9308a533157422e8576900300ec07688010eea49d695b82bb0149200696380808fbf06840d192991fc91f4640080ed05ba011410482b704ba1f2c93e92b70fbe029418481a1082247da3b2d147071a40fc1b0809103ae03b416e876525ae22823b2c36101da0b740eb8091022a1f44777927502fe3f9401d848f041243bc15d8641007603b41b087652587068494fc77f01491d968fe887f00664b5c2cf85f9095a4b248a785912295123e034825d0f9e49ac903877925d605c428880810eca12cc247843925851f4616e82850fa243ba94cc11923f912261e0808506c24a7c94c83c1010a47ac8418eef216a0b748a381d7012201a41b080c91fca044c244820921de016407d80f125ae4e0494b52d78bf2180c8a7851722994b1e288864109661244257914a891303247f2803d01e20b74034825d0f9649ac3bc92eb0a2202043ae84b308721224961c4a92295032602b80c8a5830a7495587fa8ecf0d843b352af82261e7294cc3c1010a0d8494c929fa2b244fc1cac2e511590e361c686f307294a6602780f9078202141b082dd23d6022c94c9143258249f43ef938106154a6625982dd018603d48a691e309b245248a8914b0876191c944c26324d34a7c24e51eb87820b7404288b186c222b61068767a5360fae3e592ab05390f06891910b221e0b941e08f7f055e03b495f829a8783448c885910f010a0d841e08ee1215a41fc98c903903c6075c1f5876703723f723b3d07f03ae4c6481c81e30ece0fae07d82e5040a4acc20887db0ffe0faa3b3c03d20fe044c98c903903c603c403281d705ca02440d081c103121ec43da87af25964dec984817701020fbc2888033024a12cc39f84a90b8644ac2f886030a4212f489d43c1a246443c1e090ad0ece22ae0df83c68bb3077c2ec478585ca1e12454c06924d1228603492889133025499c489785ba4cca3adc06b0eb51e76172879c912b03cc9a34893812a4cb2447c2e9267d223628e9298911701cc9b248898a2a4cda443c08f2679220617192ae90ff01748f5408180ca020203ec06500f9020e032808280ff019403f41898122062212ec06904b902a604780a88157023c055429981260a620c5c0910315063e048818e893b01ac24e40a5811e0292278c09509e1126e035849a894301ac250449f80d6127a0c6c09103190986034826084cb01a4132426380d2098a0b8c06702e105be033816e82db019c0b644ef812a13ba279c09509e5029e04780a6853b024c14e44f5812a13d214dc093053521d64508892909f22844274829914220a23fbc8a10fed1e9e45087a68f7722b43dd475f91321d7a436c89910e91f1e44c87c690cf22a4992475991521d62416c8a91101203e454882c901b203c40647f1901e1fc23e0c80f0f811eae40787aa81ef219c07b485b90ce216a423c867108d1efe43387be88832234220482b911a21b2401c88d10551e5645887948ed322c43b4469f90061a7a43cc803111521de401887890cb200c432483f900620fa40dc8031035218e431888890c3218c43b4817910e21823aec8ab0eb9204e45588168f8b22ac3e246e5912e1b92408c8950dc91e5644786e48d3f21fc34f4441902611023b4c811088103de3ca80f6802f1da400b47658eca005a3b1c763002d1d7e3af80168ebb1d7400b47598eb2005a95cc1d705ca0faa94dc06926a549fe08a806724fd49de02d932aa447079496b521f8136488a902c09b243d0d4602e8350a3bf01cc8ef44fb813a13ea05dc097017502de04b80b68c771bfc31d435b8e060d6a1aec70306b9476e03891da89fb027427e4501813a1402139c07104e50aa604d82a8895701cc255417d80de05f2045c06d011502ce04b80b28173025c05c417780de05da31fc6ff0c7d18f637f863c8b131c042c443598e060d621afc70306bd0d5e3818356a39f02648e7419f8132067a256c073095912be03984aea4031c0c90251ef889648028e4c05523dd1f5e03891c88f13013c064c1b90f11021604280c924ce43223e6ce7d0346399a0e4c1e300de49da064c0850192484485c40c9810a03240e447778eee3f923c5c623006d1dde08c817980de05e20bdc06f02f50c0e364830284bf1ddc44c87e30619032612f8085257242b483a806f01924b0c7e640c985be024c106829d0fae22ac3c587d911321f343bb875f03ae01a40898ec501e200f4064929b002e020428886410872123425984ab21a94b0e08c8178a573484404247dd81e24ae23c4c0fb016b025c05a425f810a097c842910f227e02440eb82e9041a0a743ee88630f6a1e247c892c3217205d603781e302e94b0e048810f023206240d18fe88f1344fc174820d217201bc0f1876702ea0684087879c84bf02143c4825f0393499c85a41c783921cec0e3526780de078c0bd425fa422097c83a9267217d4ad608781190f3a4a4e7b781a31f99499e1069267055e0ab41428f76a4cf0b7c049829d0fb222643e38f6f01da1e140d1926700a23f323c2c093053a1f7443187850f3a0014052526783423dbc0d18fcd023205541a38355214e0114119425f841a024c16f829d217e083412f82ad050a429a12fc7d711561f843ec88990f9a013c07c806905be01bc045825f24ce03d486e90e109b2191c86a526785be) (q (ReplayFast.packedGroup 6 0x6228fcc1a12253021407e910b056244a489191f1884a458e0f28204a2533b8497b90eb007e03f417292b30fb24b2c041911701fa10b489b84c5225249dc102515b867a0f228abc3df05a90ac61589116a2930fd4073513f85e607cc9b1510f83e63e42244c20b0532122411a50f38c3a1a3a85cc43b0935421635b80e685630a1c042c0850562455a820c177006612a27f4c36125350ac604282b12285204616e86450d55110622088109f230c048f84e318a6a12ba3c4c6170d1d0ac604282b12111050e29a84a8810b02143c48143221e38c485c47d585661f52718d13f210a02447c88e31084643cc77a80eb007645247f4930d2082075408a915b22c306ec0de873ca2b7079410682e300d2081430185f901a645848b192690a2e1dcc95388a901021d7c32084b3091a10e4255915aa29307948a4817f258641028a4c03b01d64522879d13f05c63e44142922321e6068415987d501de180c8b051c38a1a029a400cfa10c8e3ea20a1c1430f1220048418f65041a470a400c14305ba01a43c4808505623e2c85a80ed03ca2004777929f012207543018f8b0076453496b88670ee647e4040529fa58640fa400c0ed05ba0a1491190ef03420adc022929e828741fc0a1910a8f1302143c48801221e3bd49d190b8a75714a425453a986921fac4038412a74f4c6403e53a3a27e4e7c06490411fd205fc01e93a28ec705bc9038762a747180c9d153a5a656020a9d1d16101e64526171932b00f920063c480852292442c77788011fca032485a51f9898e4542400d0b51002453407f803d210603c404882dd00d2025c0f28423273e40fc0ea817f07821f741b0877310ce47e48a985250bf6453a8fcc5110602039c20780730e9e452c290914e900342d4078908301220b74034809701f647e49cf903f03aa05fc400539f884603ec0f28205037e1f428fcd39f0a2a01cc8a542cd859a1cf20e2c0ff038a02d28a4d14901f647e29d0c44308f94e0601a847ea65749a43b951f9856241d28b2c009093545268a4820d05b61e2404282b11d6241d40f28423040a03240df8fbd0fa2407c0bf932a8f131e2402780f923f145260a1907e8f1302143c4910f217203e40279165227e01b404b81e522924e0444051678b2205c28a4c6450c8e459c9af915a8f131e24885914922994e7e28b939ea29303d402780f901160a148a890ef270245229cfd39f03e6453a9cfc5110a32039c1809152a73b1ebc0c4514984120b7418587e30f8e4b349b58647229613548a4804d0c6208d23c4c2b120fe426c10680f5050a1e2483c539b806209529ccc44309614e5e0dc8204a64b01f401d8f96a4d3083493447b3898e180c7d342b182861ecc07882b126494e5621d90d4a727190425853918e9e17c29c7c1a125ff062497f829ca717437428c851721c61d3c86f5389a59602029b0c1d52612145c2fc900ea6a714dc99dc44309554ce638186fd07594cae3ee93198ee649a6968829ca3731e543f447b3828646e43d951c3855e03b498c47b3a38603d40768e671f4e478c7cf8f97041a0b6c14287b31eee0a6402687d90f8e08d43188fa8a38708349a993611ccd46e60a182db23723b1407c804f011612cc99d80c301ea43748f184d9219a438486a843b0c8e49a495451b982864cac07a91b90c063c9a8dcc0f501f6021404b804f23860a149c0808b00da079444091b909b245f68c4864722f9470e1459223037e03ec02782cf016d46e68e086470c8a46e49af91c2a65703ec0a1932b26723b4c02c938126494e0e1068093230a462482481d509b645f4323851511514dfe21d849ca6d314a42585365837e18029a9d353050a4d929b3c5510dad4d961068f9726c30abc98c535f86024d7629b80e6a6a708343d99318a68f173c99fc3d3039d4cf602b80b4a6774ce48538285217d4ce6106878985b60ab43c4533780b203ec16681bf01654cce3a78301081d4cae995804f01f64e02996c03102460d6412a527fa5361e7c93f532b82864c96106931985b61e220a1c14321594c2e965807ca60303fc05b52fb898e44da97cc7730f5a062294ed29d0ef14566105803f053221fe99d807c8fab011410580a525f20a620a1c08502863dfc07682af03ca4564875887f1fba068c02180a50f024b2c3ea8ee100fa05fc88b903925870df40bd487fa22e3dfc8ac90eb01da0abc0f282db08464c3414290391dc200ec97d80d302124b0c89982851dc23dfc8fe887f0066161c2cf85f9225212a489a84c30a1a44ac2c88d1aa5f700ec07682af05b64b0c102515981da0abc16d9158a58f203420a52758892111c37d527383b2219a1e0c07d24e649fa0a1d11707823b84078808524ea050c0648fdc8287108c07d81e507c208140d081bf028640e43e8c7d125b1050e01e811303aa05fc03e87730eea1e643cb816d02de050c196871906920dbc95fc7f30fd149d607891eb85b60ab48acc20b0f134afc14c43c18f123f741e091168fbf05d43e8c123079112263e387d887830b6c14290eb226e0ab4105804905321f6495587c70fc208d4185863101ea44a48f19132810b02141e08489227e456410682e50ecd1d960d192ae891312248f590b4891302141e091eb210612247c58765228e0d843e88eef0fbe450a400d2650fb91f7e07681d701220b7403487df24d64b5c97547df83ae) (ReplayFast.packedGroup 6 0x454c17a80e703e2453c28b86cd2299393637787349c970cd41ab4e0589b6022a24ac311010a3bbc248c28722850c4614d80850622125424893188c1f14d4258449189223f54171932489233f5424881d503b20b8c04b860f1f2249a43b9931d1c0a01bc725913f1c9a440a725d1051c9647e2702d0f71c0a47e2726c0fd012e0bcc26384bd20d24c848808e4d23f1440688285352201440e8818e4923f13e4607e809703b203140e982f305c64b5486f806f26423e4489f853521c6437486a864b097a1d6c9544fd585c649a43b9931b00fa4c7401c8041007a3f52248d10709214e9e3b9851710cd4cae22193aaa64b49a43b99324a20f0b8c9959106a64301bc0f780e6a20f4c6c03e931d00720014020803d1faa0b8c10690f7271e4bda87fc4c720d13f562598281220e43fc9908fd4a20f0a0488084bf220d12561888495010a0a6c98cd08905c6083498c931b050241e2213c4270e794cee01d84c30a1a01fc981d303014d1246171820d09214a7e3bd9159907e151a7d0d3bb1f2d152e0f1854a9eef3ddc3b28fd49f3f3d6c3b28fb68a9710b4102449586220a6c171820d010a12540eb854b1f3a00ec9d3454b83ae4ed4171820d0a964b7c7fc803d274d125614d831105c6083424a849189220a72220c7ad08811246171809300d21f6495592cb259a4c2403e931d25521444020803b096612443208f9f26763e8224ac08505360c4424a916d092a4564307c2e3041a4c6498d449585c608340498069253e0a740d087d925564bdc96592cd26124c6c03e931d2552144402084b30922190487f933b2201110608981a30eb2062c05381450c1e12542b3845b08814f5e106937706c23e5c0e493bb8eca3fc28acc28121f9152e15582c922b243f2188c29b010a0c442a58784a143149428b90a10d9a426a2a5d3bb0a964f5c9edce991dfe4f660f784211d8a08143e8c3d30fa14f5e77f8ec527ab10840f29317a6aa4f322a5c54b262e4f029e9c6170c714c5e1718425050e4c5c8fb81a10faa0a0c87b531783ca109417193550faa4f3498b454b8a964f029e8c6b50d191d863b092a8a7830a1c85f52d583aa40aa2a5d2d50a964efa8adc40f07a6456a2a5c1e500da0bcc1718097009e4e7c073808b0966152c934883927814f3e171820d012601a496953c185e6025c07385110a8e46128c3c1d9230d4b5696a81a127824f3617193cb841a075408a92fea5ab0794179922320920b8c106806903aa3e5c0368093012e4b6c07382ab0a224b52188c08506224eee08181071d890c4604283110f0b1e1475847a1885a42223c2c28721110c4614d820d010a0c443d08fe927763c3415a8784a7770b8c3ea8283050e43da98bc28320613fa604f82e3041a06849498ec52192014414e87d9251a1f1c942902b256a0a0c0aa90a7068e011415982328f430b8c10691f50f423c343b29317053a39f474c87d9277607223d0c2e30faa1e84171820d0f3a0a7408787d9259a4f247f48174a3eb027c171820d0342068c9de8f0d0f9a0a743ec87db251a1ffc942933723ea3a629ded3bd05c6083414e87d90fb64b343ff93c923ee10b499b8ff0a7930a1c89cccd125350c461889139278f3b1414d8085277a0b8c106879d262e0a7408787d9259a4f049e2d29b27870d840bc53c1850e412289cc31105360b8c106808522723c34733879d262e0a740898e990fb639f40f187ff03724cdc102513986220a6c171820d22723e743ce9317053a043c7ad87d902ea4eee9668fe8a2730c4414d8085050e44e40dc93b1a2da0834796c79d02263fc2188c08505360b8c106809300d20c449d893b527763c347338097053a1f64955928d26124a142888e9900de039c0f88f290a2e149479386cd1e594eee9dd93bf850e3e5a9dec28722d94eee0d093b9809e02d29dbc31925b54ec618881a105360b8c106809300d244e47868e6703ae025c14e87d925564a3498492850a223a649b8c06f26e144e614d82e3041a021489c8f9d053a1f6494692851eb647dc9d6c42b078d44e6171820d25b60aac14c87d9251a0c648fb828722da4a148244fab83ae0754828431183420a6c04283111f56399c894d13927613eae9da82f505c60834049806922524eb47d5929300a20a7495593090a463e8426c808aa2530bd4171820d00d24eb48948fa6a75b06849d653b583ae43229d9d28d25094ec60d092db1d890c460428311275f038410253ad861e4b6a89cc2cb078d0c46188842d1f2e4b6c77f512981263e747d581d70a324b4a14dc08522160ac477091291efe0a6c89c80eb007601f43ba92b7056a029289cc1a1215a041c8f8513785ce4a9a14dc2b11dc244a47bf80eb221641fc891929f20fe442c1588ee122523dfc075803b010a0a6c03e45498b52063a14dd0ad2246075c17280eb00ca02443b9877b25a2219c41f829b014644dc2a491330d9a44e429285fb226915262638548a66f104421692b906c207246685129a25242b296bc11503114a7e94f877300fa0014003879ca53f0b943d692d1253e004414e5129a252445a8fcd2f7266e070439e5129a3f2025c1588ee1221641fc042912903723f74089803d25ae1dcc03e808301e644cc9d6879d22460bcc0f2888b225612fc89b53ad84164e8e14090eaa5af41fc08987ad253e448c9cf9039256707540c4529f83ae)))) (q (q (ReplayFast.packedGroup 6 0x17ac8c393cea0734ec40524fdd820e3f748f891069fbb041c171804f276e022c8fb93829eef3ddc7c8c2871d613dde216844f020e083403482870f6608140d08f9127b23a640ea85f91e52145c9e747b383a607940f38f0d0f663ca2714cf9d0faa43f22fac79d1eee044c3ea8f4a889f3c9c1439184814b0294856436386f20e0c158c44f089a1bea052c2b11dc2029407992ac814b445c95682b11dc2021405e907f00ca0d8c7ee85f51efe10b40838e2903ca08140d093a300760acc052878125964bec0404e298bea3dfc216810722464e8c0eb82e504161f540c481a10a2e08140f391348beb10b40838e2925be06e495782cb059217d410291230c0243ac89a81d32266082c3d9c51703110d8e083806520fe044c0bf91172072152c0d086030bf244cc89a81d90a2e0a6c3e891228537024c172927a8313024c17292d28183040c02881b9016902f6042829b031203a406080bd1c5e0d8c77780f301d642d48a68f8b0fbe420c3d990ef0502450a3d9cfe5007a025c10487b305e60794445914b22a212fc323808323eb49c49b547b38412451c8fa903f228638bc3d951f586ce4a143cf825c86c7021405e84908623070405a40bd831202fc06080e9053602141b180f301d602f4705907521363d941888fbd0fbf4b7c16586008623025c01e831105e607944459269212e1dcc04184bf213d0c468468311203e422470587b3a6ca152a188c36702224a6c3cf816c817b06241b180eb018203a414d8085017a3dbc18887b31f3a3e5c0f28425261a4c5c7ad47b3841a0a743ec928d259a4a148948f5a86233d2c01e92690ee6020c3d98fa8817b06241b180f3018203a414d8085017a0c448fa90dd217e015c0e28e170502429c01f81c30fbd47d621292ae862302f402b818906c603cc14d820d018203a404283112192385c86e81c5053a1f6494687c7250a40ac08c91f50387070c39e51f580ae4bdc0598155214e0aac1a3803f04650c4610692df05560b2c14c87d9251a4b3494d836103920c448fa921199a245b28fac42d26721802188d19f250a419205ec18906c60a6c04280bd01e602fc06083111f9a437401e8113041a4e3c3efc2f321c24e943c2c097098a12fc86690d524ee222a188c0f3017e030407483110c064612188c42503ca4e7c188935523e9123693a847c8623079421293171f6d02f60c4836301e60a6c10680bd018201a41888fcd21ba044c01e829d0fb24b2c966875f0872020c95484b3091a19043e690d4862306241b1829b06220212215c42b0e790c4606083110ecf08343b39210862303a406080f30f0a02f41888113007a1f7c10680bd018201a48d192b30042016c8c984c501061dcc93e8759255210ec320936923314ace71f92b325ff0704976c1bf0e794ace07480b48fbf0834034829d0fb24b2c94692cd0ebe020c94292a9087212cc246864120ba1f3629484aa86233fe41888fb68f0b08348cf900d02260a743ce87d903424a3494290650a9646121b1c0850f0a0624074829b010a0d8c3e687df25663b1477f930d27aa3a62959c287256642fa961c15b0ba20732959c28701d210940f28283040a06849e691f901823e5c87b906901de011415991850912478c3189056a55f07949cb527f83de47e608c81769fd338dc39e47cd81d21f7c7f487cd279a4f6a7f4c287217e0a1c2128fe9268e47da7f4c1e5084a03a49aa93cd20911f7e07487df1fd23b128fac113041a4bfa8a9c4d709513fa677f81e5084a4e7c98b8e988fbf03a49e093b903424f340df842503ca0bcc8ad806d012e039c14390490eef1f7c1c484958bd60f021b1c3631fd24f1a1b1c363010a0a6c0c480c101d21ddc24a8eff01820a0c8a78f9d21fa468c0778045056612248cf863123c6464a8a7c20d053a1f6496693c922534a6c1b081c8892b08340608287092a44163b381c88eef04b40dc87769fd30d8c096829b031203040748085220a3fa489493bf1ccd44a6042829b031203a40608363025a44a4882c1a10eef4ef43bb8efe86c70a6c042818901d203041b191052761441e8b6820d1f41441614d820d010a062407480c106c6440e1438f919e1a4abc73e47778a960a1c24ac20d1e1a3a6494292ed05390d8e24a90bf092a3bfc0d091f506c647dc20893b727ae3e721b1c20d06c63e5c96d82ab05321f648b693b32091125624a860b850e3b1224ac1a10a960a1c1b1cf0d1d320c461b3927e83130a6c0428311092a0d8c0c4914287831b043a8436b8aba16b20c4d0830eee06247c5803b00fa1dd495b836b014a1a74053436b8842068485a810722c506267f2930d207e04540ea809100d203f4140805721de082401f931b07821dcc3ba836b06ca1e643d687590f8a05bc2b18189034202cc1558233046a0d2c30591b88eef420c3bb8f8b034644047c8903ea20307bc9614777a1061ddc7c8903f273e42d27c8c03d00fa1dcc3d6811325651dde07e84210342458c85a43638622450c188829b092a021484191471f220d8c7c54441834242d41b4c1070a950d8e01d807d0eea1e5c95b81d700d20244174877310ce49f49a0903f050243bc104910126d60d841b1836908821dda7c8d1471f22420a880c20926363f56938825c9f2303f404b82e903ae4d0481f806f012201a414090ef22a2082498d877324fa219c9b585110c8a) (ReplayFast.packedGroup 6 0x3ddc7b280ef21350e56227839507d63ddc77f43eb810a029422783950bea07948fc83ea889f0e548448603072a0a6404283eb089e03a43b281e3084a0bcc102915b012e06fc3bb9320889f0a641ca8765010a0e5477f83eb089e068481c444fa76e47da1cac0a505c608340428f91089e4414042829901d2029422781e3072a0a1c9ec444f8c060fae042860b07d60a6407480a5010a1e2c05f80e9050e10b474c8f27022a03bc73392af0bf21e821f5c0850c160a640528085089e3bfc0748765009e022c26d83ea889f02fc24485d90226113c0f281e7050e1e86171820d1e1a3ca41b3829d26fa1f643ed928d0ffe05c42eb83ee889f113c077842d01d208142e787a1050e399a3d0c287037e379c39e460b8c1642fa3c5c5f5084a079410281b90ecb46140778f968beb3bfc1418cd1257606e43d945d9850e3a62244c2871cf90e56074820d085a08140d0910285330a641ca907486c7135c0bc836327550e5614c8489014a02f404285f5072a17642fb927f0ec91e160f781768ecb4b54171820d0126437c87086cd21c6149432288a88bb3021405e80a509120a643b285f50bb207d408c82e3041a0a743ec92cd2789195e01f80808bb3176408c817d06c2195a2ecd3b521920b8c10680690126176481547658532021405e80a5091217dc1ca46258c4a1e2a32bc2e311590e561718069072a195c0e981f3012643743d090bf254e4b2c14090a721c200fc26380808caf17d432b91f925aa1e849e746578bea4c4c1ca82e3041a4b549e7851125aa40ac9c581150fa217c21cac5f505c608340348093276a1d9432b811903e20e548cf91a10a2e4b4a1cad3c30729195e2fa8765276a08340348305219207d40c485d30f09194632886570df51e1610682e3053a1f6c3ff87d9251a43748158515022a0d9c9be817125720fbc38885610b2a106c40688528ecb47e49da82e3041a01a404990c903121d9487585d9822a0d9c9be85d921bd1d9610690c9276a01a40c4820d05c60a743ed87ff0a2240ac08a836726fa0fbc2d4873f0be117d626a90bf0bea440426a82e3041a01a4864829d0fb24b2c3ea80e103e222ac089803d0eca1e748708f6f03421e1404048ab841a0b8c864829d0fb24b349da80690312144471f92a909ae190425747d5a76a43240c485110216135403787d50eca3dbc2fb809721be039c29282f521c51f569da90c90312144426a85f71c7e135c82047d18b524df22fac069041a0b8c85f84d5220213549da90c9031217d40f887a1a1ba145c86f45f58a22135403785f50eca43747b78519012e03f487182f501cd17d628884d500de40342fa851920264c3c17a802b26964ad22fac8ab20191356815817f1f990a6624480a505c602f4042829909aa3ef43d085f503ca078c0f3908d203e427485087d08beb17d484447d185c601a404981db06ce4b3a2fac107040a06840dc82811eca1f5483c44d5820e05fc01e9089203e152c30185f92136427426a87d12119135628b82e300d2024c0ef92a725960204263909e8533180c04280bd014a12242fa8107053210940f28205037a06ec26a8fe89c531c0c39e44d58bea079421282e3020e08140d081b9261a4f2c7964299820e135414c8e2903a6078c0f38f9f22d938a610281a122da08343ce810f022a05dc824429985c6083403480931c52074c0f181e71f3e467c8d0851725d64c5414c82ab25be3e7414082b321f93e7e171820d00d2062414e87d9259a425c8754e29820e0b8c10281a1037238a4171820d0f3a0a7408a87d9259a44a4796cf5b0faa0a0481844d585c6083421684d522d917d630185f49c7f3fe4807900503ae14840c445f5820e17d479682f3084a0794102915b0b9e4cfc71f82f3012e41fa71fce3f20913cb62fa820d22da3e842fa916d020e4eb479680e121593cb62fa916d275a0834083820503423cb271fc17f1fe117d6083842d0bea079410285cf267e17d4171939f1c7e41947db803d24d21dcc87f80809c7f07540bf900d0bf24f3c455c517201d17d6171820d00d222ac2fa8ff91f3a068c714c2811c5117d6083829d255638fc7cf854b03420a042fa4e3f812605fc9b0900c915710b408388ab215a3fe471f817f20a24bfc2a550ad85c6083403481d703120a7428887d90fb64b349409097215a078c0f390eba0ca145c83350ad812e0814073806f2719425e1b3929a9157041c07088ab040912262448fdd9fba3b12848c5d10e790fae171820d22fa0fac9544fdda7820212244c60309113dde2a892ba8f6742b47ee4489810a041c05282e3041a01a47bb84891d623c9c3d99091040a06840dc8e670faa3b4c1408efea123109478684d5a5824cda244c0a505c6021414192bb21d641e484f80c11eca01141598489110218c4323909109aa425a875c085050e0a0c05282e319a206840dc8f970faa43da856c2e3229d334695d82870506041c0608cd123e23f72668c2e3041a334414e84110fb247dc96691389fbb0b8c7ce90fd234601141598489110218c4323919309aa4662668d3d719a24dda7bbc085014a3ddc77f8085014a3ddc844808500da02947bb81071fba42b488382f3084a07948ad85cf039e0f7c36786c10d6a039c500869d12c942b604280a51eee3f740d0810705c6025c027808b2706078c81c82f3084a456c83fd3210a22)) (q (ReplayFast.packedGroup 6 0x1aec3908750a4ff1c24395514b8db61b748a5527b8b9e181293bc72307f61d52936c3ab0e6949a630a86388fbf18ec31c80610fbd490e2388477006d48de0d692370af948e600e9374a4630f9420a522f80b602ea879c09d013643ca8fcd109222e19fc88f51f78e3a1cd2127c0970136093c16a51f5a3ea02021f6c09d01360fb28f8c13724a1441634b896a8edf1c843b750598d3629427c3c2b71f0d3d7688289009eb341647ae85051eb14166283850920b11b9637288470aed464e2e883d92325441604e809b220927ee34e89faa39f1a843a251a38d661b428d0c24b0c753f0e2e38fc2a33f25744a95199827a461a8c9c7010e79257604e809b12b9461e970834a92bb1a6434a895d0f1225928bec24705a145b61968135069541b61ec8097013245b27e1c09d0132179c2e04f69813641b47b481a31f853da604b809b1ed145b62e78201039927ee04e809b0d2e1a6c4fd51298aba15e24bec09d0132172489448d3a2da25f4469813f11c525f609b813512f945b64648907027a246a8a7c7192471453638c816b026e165c9178578a29715e48a3c34b22871fc44245139812e00ac00d80992586071a899c09701360b4a894c5690b85440e1ed910294030f5c500506d813602648365123863a0b4a885c03b091f146c24751058d2e24cc3c4869b1251280604b809b220927ee500878913f5441e04e809b27a1441618c82d2a207090c16a50fd8e1a43f287fd231116943f61b8872f043e229a87bd2bf06e123ce1eb88f2a1df016c05b50eb8fd60af41a742218442088c37d50e381260b6c97550dda6020f7c05a50c980d208243ac50b585d2077c95350ad81da3962853c0fd058202da850c70f0e89427e083909d83ca039a84dc107212f079c073508f9fe6130c7f6508d8a6e12ba841c053011541fe81080e701320f2283cc5070a0a3d1a829cde7239941462e786fd14b10dd608480fb1e990db61b686dd06e9412633f91eaa08300ec28380a6a07f01740ad50398cb609ca818c1d525ad40ae99485428d5b19fc356502181360be4073501f8222045479b501d8eba1dd2809c0672515403e157820d052d3fe6030803694c7082c15982968f231c9437d430985b60c243c8829694bf148c321849c948f07a4090817c947314bc5234a27866a0f741ac4a1781fa02da4dcc3f1067a0f0a4c7d1d30e8524b642288b491e70c6421b48ab84860d5a42cc5cd0e79057e38f873482b3057c00e81588fab1f5450b8859125a024404788f3144e04dc2ad81ab246e15e23eac7d50b42297a42ccff914721f5452f88ab14c6024404a85a111e6289c50b87110ab6175c2fa8f9d10b2216c09e884f116e263c2cb874702c205ac1f089b90e3e0cf41ce8390a00b0be42074ff987a6172c3ea8a5f1fd31bf439e4a47889612aa242c2470f3911ee23d802109091f7e222847c8fab1f7c3ea8a469f230cdc1e445b18bae16c24fec8430aed1f7e3ef89fc92c315a42c447df9f2222744b088570fbe3d927f2c24f06b93f760cb81ce9f6f0c943684fab865a0f941b844478dea18ec31c8061088e11f27d3c2a3241d3e8630b86889f3f08042184f9d812202542fa855d24862162758c5cb1d613e46455924514c53dde7bb834a9f17186c30c80369eef1b743974f6f8ad216f27b2c6ff0e790c8e18983229e5b0f4439e4eb1832e16fa724c6c30d82039c66885570c0938fe36180e69c5f1c2c3978de7a5ea1052668c1ff03f2039a4b0c69d07a2258252cc3d30e7922b609f81aa8fbf024404a85c70b9a1f7a455c7d5148e27f434a869d14b2258430b87b28fbf28e42fa8a168fb30f8420a47d58d3227f23e8c6e90d111ece35a87a185461a2a3cec6170c751e2e15183c28eef08541544767863210ba3b2c091011e06a2305c52b0aae039a2fac55d0b5d17660348825254249ac953800d26d516e604a851f10cd152e22184d3095114f602d80b489ab14f40ea84d48a7b14f480e81dd211d14f60ed81d703be408226ac1d903ae414a248d2b7103d123e21f84bf09131274227d35b010111060f081ff03850fae0338591111a48240b84299808203c426280808467187434441c99d8a03ac7b74175824205d20e1c5b9239d02f632186aa814b076c1b3816c810b110c0a14077810a02f403b910b014a42d2060c773010102968a184911dde03040528e2f01e603ac8a687df1f150296060810709223bbc8418e2f04663e2c01d81c3207e4c342a581c90882451c0dd836105d20a04877820904ba02943e5926b256e1de405380810a7a18048a641c389223bbc84180c104663e2c01d842d020e024471781d5022a0a640e1914703ca0e568b0820483870ba40e1429984120a048774233885a041c04892df03724abc164854b228e43bc81f8fab05d2082401f811503870d9c24740c189223bbc7f2817f207e041c2a585cf267e041c2a58e2f25d90296048806905d2075c9364077817a0214052829901d20304079807701d60e5486e8f6f217e0b8c10680690466015c0e28e17038602d2119d07509aa3f3411990c925b20074091920f07920f4c05942338226385c049879d053a068409a87d925ee1f1c3af90a704660aac059801d00b60d8c9ca90cc872b180c7d391851c920e54832817f201a4b7c16585ff0e790e56171939f0ecd03067ee8299010a113c1ca8eb10182) (q (ReplayFast.packedGroup 6 0x2cc43f8781014e0a04852931b04121dd43ae879708ae0514865857508f921fe0398f6d01d604b49f48e46816701cc7b680eb00de40a403890ab025a4fa401e90730166431c0ed93f6816701cc1de90b301660acc14090a4816701c403990ab041a0b8c075887f052d02960dd807300de40a40888071215604b46f493e90fba0b743b992d10f320294863941901663db483983bd201e42ca059c1bb1bd201cca0c81a1025a4fa403890ab0fba1de43f282dd01e2033400c932301655066039806f2052044409693e900e242ac3ee87750f2e00f425981450aea502486584c521b5505e82f84c720c5501e3b9930b8f5a40c2723c03d2615390672084c51c8d4fe603893f8a7c717f439e51ab805200642e6847c9bd337a42ff807300da3bf46f2900781b6033439e842907a608126f4c06d00e63b0a6eec07300da377478a8f2109823c8a6eed3c51e3a12d479841bba00e37a4039806d280e37749f191ab1d8606ec73d51aba7c6377403691ab1cf206ec76051ab80da12dc8d594158c063b2a8d5c4b527c6377403691ab03763b1aa03d0071bd24ff6039806d280e3bf29f1c025003217f42e685cf02ae46aa9e2c4bb27f946ae03693c51cfd3776036802500321c0c380815b1bb9401e80391ab0bfa180c039802500323f2c85e8e1527c546ae8d584c50986401c03991bc837706ec39e540d856e02a28d5d0071bd2503403991a7a34e131c8d5540d80e637a4803860321954d061b088a0a00f12fc25e84b91bd246d430190d29bd337a4259802900324d04803847d0b0e503425e84bf202a180c7e8540d80da12cc014801908fa161c2c1847f1bd601c40378e6d1ce63a0c2c886470b42289439e940ba6fa18541e687250c76092c1d65405908615ea803c07300da502ca069405200d06ce0d98204a827082412e540d89665032a05c4b3281650362c39408a81701cc3018fcaa7e30f4c0cf5341896600a400c934108f94f8642487f1069d4d0603680730b0e4fc473b531f9cee3fbc25e8ff2a55303c416e886720261dcc002807ca353083445450d185c6298a804c2e325510d4e0ed93408377009400c8353037605523e2c7c50fc137ae01480190e021bfc2404de9a01201b48688de90bee17f4781806d1bd64f826f4d0d1201201b4a05940d1e664024868940b096617cc6f484b500da00a400c91a9263e3bea9f0d3e10e7937a62f9900921a201b401280191bd24f8c78054119e4e1424734540f832e0cf41e2540d896601b40148019097612dc98f8f18a817434480484b300e601b401480191e42502c260931f1e294e2e391938aa817434403680731e45434603990d1098612e4a0580730bee180c86c540ba37617e486b50d1a01243442fb84b300e600a400c940b263e4f0c8bb540ba01243442f991a9804a00648d4870127c546a60128019277638a40ad50d1896600a400c91a9097a4c7c8d9860321a146a6039802900324c7c8d454098052006423e54079e0a12dc77d53cf913a1fac91d5009a79e01cc804900700e601b4a02ce7b098e402a804d3cf00e617dc80453cfa79e12f425f90150bee405a9e7c06d1d0201b42fb93cf1cfd0846108820f0f29500e39594018f2a226a9ffc76d0e554f86012801927c14ff625b8f18a7f7185431d53f980da0a329fbc2e926814fd647c87f911f9199e3f5834e8cc7199c3778662a7e700ec94153f19fde12fc7fb53ef897245da8aac00f094145068a082af22a941ce83981a31ed94fb63b6921aa7d71b8c36e8594a7d301cc037902902fe3f2a9f3c7070e854f96104935aa72b1c849ca534fa69e13ba9f1c73d27c30d4c1e98154a7bf10fc27753dd83aa4a5a9edc70125154f667378ea39cb2068c75153d7a7863bf29eac07300da3bf425d8f04a79f01cc0368e83097639ea9e6c3a32765122600a800709114f2e039806f00da3a7c25d8e96a79301cc0368ecb09763b0a9e3c46910261dd29e2c073278a12f42618ffaa78b01cc0368e7b096a39e29e1c4bd098645ca248c491014d0e8638f83a10e694f060b589de84b74c6c3b9825b10cd4ea619693a8a77f0f841cb53bd80de4edc0368ebea777009400c815707ba056a9dbcfc702fe40929dac17f20953b260368ec8a76701c4037871f067a0e4a9d8c3e524824eb620993a5901a22e27dcc7eb06953ed67da86471f714e8e1e981d0a73f05ac9cbd023205e191c814539580e601c435d8666a71f12fc835538d87ee4abe1e68432a55b4ab4957538b80e201bc2029389867a0e5a9c1c8f111ae124c472537d80e601c49bbc6150cc94dd638d8734a6d304d47d75365827a49429b0c67f05394d6e16e88a88eb71d6c9b542258dea1be4112535585524d2e19e934787a20f1299fc1e902ed4cde104933185d64daa992c54126434e2441e5319809e03e40455317a40612aa989c53709554c3e30e8690a61b034c068874f0d954bee22284faa5ef044c0d1818aa5db1c8c3a952e18b56063a96fc1df05da4cc296cc1d5022a05c296bc06703ba4baa96ac0fb036202ca969c4530df54b3e2dd91e8a5870b8c13252c19bce1cc295cc5330d06114c27e52b599a249ea4dcc3cd13714ace95992b514fe04f45c052b5826a04fc57b52b3955e2cec09b8c60a55f231446f813f11a14ab69568903027a245a956c137026a25e242ac85503514a2e1e6873ca50b) (ReplayFast.packedGroup 6 0x32022bed2470af9521ea4394950d261a646b254959ac21a546d0548787a2521ca48c5c71fd1522e18e86d6a90f5244a4194870d26525409f948b292f1a646c5548ba2961cbc44e87eb248e522aa4ac69916ed521ea4894832932525409f9486a92b525ca4a54999baa36eca1f8b98a92f452c3978695113a35ac2ad948aa92b1a546c0549388c6486aa48d485291f320434c8c58a91b112c29784fca917210c2bc8577027e52245cc846316ed522634994878d2a2dcaa42c6950d263152a41c5cb032e16fc3758f2ca58f4b1c45c5481848e0b3aa1cc4452871502ea058754a8ff0cf420183c2a8fb1c1c3878dd0a8f7483c1e181eb033d51e619692e6a8ef0814302544187ae5102a27d44f0e5d495e92b87308b5b175c2d65421813a00dc0aa9420a8eb038c207547388a618e2a38c0a513d9271605289c4a8df0f9482949eb814a27aa982d3050e5d51b609e92f0a8d71a4c6e35469863a0b5aa33c71307ca1d12a32c0330042056aa31c3230da9500e3068709280551863908668a8bf114c22286388447088c10a863aa3730cb48dc923aa8bb0e440f4c1e90242067aa2dc72f28b322743f58843284d515e3f6923aa8ab067c9a35453830e4d1aa28c13f069d2a1e09f813d150d513e333889c87831c6c1e052358aba17d491a857694eb04fc09e8a74a4a703d4929543f8ab650faa26c75528971b9c39e52618ab6498292dd25b0afd512618f82d6a88f124c32654458c1a1a8c340544388c2486aa20c31905ad50fe09f92618e1649829e7d3cf239950f60f080e6a8770c8436a5439848e18f24b9c0a512e550de123863ea86b091c31d5433848e0b5aa18d3e10afd276e05289daa8031c2c397855b065a5002a17c6931a7950b626b8662a8571c6c3aa54298dde18eaa13d2470af14c9607993248537075c14d418983ae0622996c119265942ce29990b2a16b01a485a43eb83ba0faa05ec5230179476638591d8a37714ec8dd540d808a50329e2c4bf27894b860ec92e0a38703bc8e1509f85e6427a8a6c55b229916c62b085b0a67703bc99d542585ca0a5a449c51b11252236035888ca7d317249f4542383c605da99fc121267d42b607890aca0730bfc81c541f87ca4902999c1f32665437607f90dc862303ec188488781d6221a90ac3cd24294ed619b93b4849f0f6c127495d8d3a25720e1c1ed0385071602b81c4a43f1a1490f5419a832507c05b5421888a1622a0fc01f00420aa407284fca83b192c3ad541b8b7e1be41e4541981a2034c154803509f9505e29c82fb01cd505629a854aa45348a41a5540b8de60f0a3b6c76d23a14ff6100927aa7d3065c8ae53d58e6a198432f85350a9609dc31e53cb867a0e3a9e4c7110e854ee638e926c87f70fec97653b5879e0f0a9d3c48904c14e3e37b8664a70703c43ad53318df20e4a991c337079e0f1298dc0ff01711d6e244875aa587083496152059abe1a745fb51d98ab616626edc7150e161c446ed51bb897a21fa8d5c7250c2a197a8d3c3c9057e485a8cdcc471a5a04fc5b4515f81f24ee28aec5690b7d44c63108036a18f1c1c8ec8742a16f103c1e683c8a1671a1c27e509984364812807c04d098218c423450078b9e4772781c21304e53b8e15182ce9d133f9c73b82831fa5391e90682049bd7008425445838c1219aca0141bb8c964cc2052c1bb014a160c6f584bf0c063906037902e9bd701bc03681bb0b0637763018e888b0706ec2c1806f00da4f2c74d47dd8f021f1c11a4583814a06ec03784bd271d06ee0528583097212f425f81bb236a180c2c180a5097e12e40dd90d28b0706ec0528583037637722c9c1b10169160e30187dc86a715742bb41bb9c820d4c05281bb00e201b42c9817f1c8e160c6f58eb91d8e191c2fb8a250b223b226f5c07100da180c77186470bf228942c88f2e8b0712cca0485a10b0637ac01480190e7a502c23f4e4780da50547984593814a12cc03980710052006423e847f0b4223949c188f90b22164c331937d0d421c8447e87718ee21d0a720c0a509660d4c8d58e411bd6401a720c4bd2791385621f90c89bd31acc33148e7852e4c5487147dd80da3b0425b8eca8bab12e48da4353837604b41a993bd00da029403785d51d2212f430193b48bab06ec1a9817f27fa0d4c0dd817f025a4ef425980db019a175410291ab00da378c52c45d580da0d4c0dd817f0966378c8d5928a86a701b41a985d527aa3c022eac06d00de0d4c74880a511ca16442fb8f0286a7029425e84bf231a0b2e30190c4816707742c8816e814b37a403980b3014a4604263860322fd02ce0dd8de9014a180c059416d83ba05b2059c0b301b60334039807100c60b2c0bf811111760d4c21182050bf2068470a84c7225a45748dd82dd01e21f740ee87730f321eb4433816f0baa062c4738197213138560bf807300e2018c89891bd22be46fc16e80f30fba07749d34353859601cc0388e15226246f48af919d05ba03cc1a94e1580e601c4263912d22ba466c16e80f106a50b2e039806f282d02ce05982ca90ff469c26184c52379115e140863a859717fc21680db019a296410240b3896601cc6f58e40814b37a40dd8073217a029485b80b308ae0b2c86d80731c2a131c9f190d688af033400c80b6816701cc0379029022201c4855812d27d200f42598063005200647b6808f01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x562e34c8bf2aa9f489421b51318c3e44c2310c6212a9d4efe42591d30ac2175c2cb874702c24efaac4c197078921464288596ab0f0e7c972423b8476092401b44a38e4a09b430f84a30cc95616207830105fa198aac1c6971a21560660a86971ba955fe0969250a5fb4bf42a0557d8d764a14368913f0d9d307634d86931839239e16d88e6a56303d495852558e1a4952abdc3270aaa1b4a95fd2bf069555e64219250aaef0cb409e834aaaeb0cb438c8874aae71fac3d2535d80e64d72ab8c0350ae555be1d49374aadb1b5cab5c28309c955a60e581cd00ae056aab3c13d228d559631c863b09ba53ba8ebd1d70e5d4f5630a93d4aac714c427f4253829a094c1ae556187521cd2aafc4e1051d073eaa4805b039d55769218638a00b0f2480283c4aab71c3c69d447788ee18f2a69c13d29a5556609e834eaa5f0fdca9755578a6213f2aaac45d2435554e3508750aaa31b042a686ceaa9f099c332554d842a54c2aa5c5d30ea952b6a56869d0d2a2f12a56ccb30d2e2f025fed4ad0d3a1a545fe54ad9aca1a5c5f25123a95a448aaa4c1cb039e03ec05b5547803e00d423e47918dfe18543c85545849a18fa46bc0a511ad550e1a183c2aa831c1c386870919b954fe6468c5b09d631eaa9ec3c5078e026c1a1553b8132026c1e3434386860d1401b55398132025c0e755378e1a1c2c649552f878e0f1404d86f32a5d527ea4f952aaa6b0fdc2185533960a13ac573553185de0aa2a97c3f724560f1c17d8752aa5b0f0c90f86faaa570fdc3aa4d8d888a13f260fcc1f0d2a1a5c5f94c1f983e1a746c654b384ee1cd26c5d4b31b1554a6392826d0c2a1982924c5590dc649229d6d3ad0e894f262eb93c8aa4f175c9f355258cca1984a91c5370951548623a9268a49349242c452c5844e4b122d6c5610b59547e19e84050789547619e84050785546e403841aaa330ae45f75517888a140292bd257069d545634c8cb2aa2336ec34d8c04a9bf22743f594df2a221a6ca89cbc522da2a72a88ccd722da2c4aa83c6a10da12f4634d8bd0a97704d4a2b542187920f1417c82a8882f5084a5d942109fe105c38085cd14b2038c2e69506aa1f1bdc1e1548187a25202a10c4170e0217249459420a4530cb409a92290355543602f847eaa17186c11e863aa843105c2b485c927d252842df819b2841542630d823f0c755086a8384fd006a00a40109420aa0f034c2939476aa0b0cf420083c28ed71dac3965503881e0f0aa80c33d079553fe11693a987ca4ea26dac55b1b6948d62319234a96304f42bc4417882e52c2a7ec31d26cd4956196889124a953ee09e945aa96352c427f54f9814606b2a7bc2a907852ade09b8ab6a9eb1b9c374865ea97752ec27f5147a28e15faa79c86110491936249866f0c9953c60cd84090b7e1bc43aa54ef85021b5a326c72f114620ac32654ed865a1c5c3ca54eb864e1b5aa23c60d0d46511aa74c86d254d539ea7394e90d363682a74c69729cf2fe43498bfca60f4c1c36b5311a6221b5aa72cb210d2e2db2a71cbef0572104aa70c4570e6953763928392a987185439294c2a9af535c34994dca9af535c5cc4a77827a29daa6fcb2d0d362e62a3cd4792399537634d8b2ca5c70cb497154db864e039aa6cc69329af1a5c594548387a6065ca4154d5813e06b2a69d14726c9534619286d4a99f53145dc869b190153360b594cb90921eac0c054c98df20f2a9acc32726b1531e38f83a30e695316349869717694b4e38d875097ff4b4c5ff54c18d421b3aa5fc059017552f618286d2a8171a5459152d3845a2fbe1968348882f52f420b940b17dd114622892d2a817502ca5ed45f296213f2a59c695296552ee19294a2a9671a5c5f854afa7f6198c13a86d2a817105ca0554ad8d2e1a545d654878e6a521613d86d0a90716fc375873c9aff502c5f74c13879a0cf41f883c497df304c34d869917dd304e609869d1afd513634e8b769b17307434e8d8aa8171a54349869717d5448e5dc869d18b133f602c80b4882f0f4404e9483290e530420b8fe90b6a0f1c1e4833d19fa448c1e084fd00520c8c07394bd05a5448ea6094bf081d33f606780e309fa008405a9122882f52141e89487082e502ca4d944d07c252cca5794bb0d2a414c6554417a90a0f44a419487297e52b46328dad1b562e1467e87070e5e105c45354ada90a521ca5654bb8d2a33b2a56c3d12902529220bc7f1101a0f4420b841b06560c14a568348a94b1a543498d60a91f19ac93f5485a9065214a478b77294a1bfc34c8b98a91f529437f948f027e516ca5d5489827e516aa42d483290a5222a61c26d0cc95226a5286ff29115216a5286ff290a04fca5c945ba296516aa60c0d101ca0c4c27e82d3004202d2a5fc321296d52f607f86d6a9030c74a40545787ca515a20bc7c1101a0f4490783c3030e0f840d48417013e0c1416954bba92e3752a5cc6950d263602a5bc2cf05a61b5c12294b581fe02d2a56c227059d521ea569486a96736ac65f905319f952b618e82a1294613f4014803308a652b43ef54b18a4e14cc36754af8d2a359aa56c09d248618e431f845304a200daa55d15f05ad52a6a2f84fca94f0c1498254a58b8e3cb2a51c5270a661b52a50c571033a16faa26c3f7289a1d542da949f8de64852a4ec52709f9526e20294998e461d52923cc550d2a) (ReplayFast.packedGroup 6 0xd5c5d6832d09b22fc43858951129a474487e889b0fe60dcc174936b0f9649542b185650eb9552e1ab8bad09b251e45f853ed85fe3c0a95fc4d917e24afc5f6866b17d611d45f2845517ce1db63b6921aa57f167c22a8be517ce13645f8894f12a658acb398bf29f57144c2a14e4d80c2095226ccbe709b20d5c5d685a117ca156c1d18a91178204f40b5832d0e3239341a58bf30fd21c6c3f9884b06e2552c2cb4e4d865a0eac5488bc902d64afc7d544d989b216845f244d98e6a2f9c38e8bed0e3e2f0438286ef06ae2eb42ad85a515222f540b5813d0cda124c5f585990c72213422a940486af0d5c5f884d917d60ea439a871d17da19b42d28bd489b30ea41258e4d0c750d5e1ab8bc109b22fb4335866f17d62f548f3845508ea2f945f393ed239913661ab8bc1129e254c8d08beb0ce22f5426c8bc928de58ac5f956878aa21b3a26cc94f12a60f5419295ad074a4b940f284d90d7a1afc10180e689b355ec369854d01ce0bf433184d905215a161e7835c873b1acc6bf435786ae2fc438f839c86af0cd41cd968506ae2fb2b42c39b066a1c0c4a789530e4a09b41c991a117d619c45ea84a3240208ec09286fb0c3a35fa1cec39d0e690d5e4a789530e1219ac3378beb17aa092c3ce835706b618ec31f950b0e7604b4921847502362f94b4192f117d15a0e37a85bf0b86114caab56818a6213eab3fc61d0cc1528ea5186b70d1159e61ea9678acfb0c949fd86d70da218ec31f852d0c2e1b2cae482ff051a015426f808aacf70f341e3843303c258921ccc399249559e61cc8e4aacef0f5c1908432aceb0184af25673a7da49129c1c64b0c8a4602920c2dd270543fe38990ff24814a3e0f0809902124a3ab38c0f50a854cbe032932eacdf03d41858543107e1f9ab02c18b2c0a01fab36c09b05ee039ab35c51b087e126ab34c4d10109459e0ee9166accf185c34556658d6a1b42b31c6b50d1545762e4915c85130c14144565d8e1a5974971554b87c2552ab30c0f10101597e1f0963ea05b20642344ec980de3b247e7817f20595976113828c9397272c1f289acacb7065cb2cc3d30789595e09f923aacab0cb4b1056538ab61652b28c8910fea0dcab27c3210dad59360398071222a164488d564b8fb20e5ab24c17f1d954326038806d064a0a42060c03f21920302b23c06f00da3a7ab22c0f30305590e2e4873ca03b4074040564186421b42b1fc07300e201bc392963dabfa1bdc1cb478b87a21e2aadfc61500e601c4adf563b8f420a8ca87563985f608849aa55ad87aa56b2129c3dd04a53b8e1e88ee2a81b03b4a0655e7879e579ab1bc1192845096e034825aa7ab1c749ea444f800e005428d84bf089e126ab1ac4c3008201faa8dc2bb21d6546ab0ec5c72c3958ce33186612c63187c254562f8e361d44180942aac5b014404548ab87b622aab15d57d0edd58a631c950b2485589e02f847cac4b042496e56239bce1cb2b10c135230d38fe3608e3eac3f0bd484d43fd87fe0ff4073561d8bce1812a9ac3cd2a694c4698886cea34318548d05449815e5122b0dc099013a170ab0cc39104ee0e5ab0bc2812c11585618a86bf0da5584e37886f302555846392826d2a4903e607c80b6ac1f18642398638ac1b18fc31d861908f9442e075910aac1711e4aa25609871a09d431d86f70dde0e42b03c3d92b8158163d78774ac07196437d56018fd60d3c89155ffa7f6185413695fd049a4e82afec7250cc957ee37f95b6aab31facaac55f980be056aafbc61b0c75376e01b81952a79370e6ed8dc2a27b0f740e881cd028e44f2afac6b90d153afe9db8ebe9917322c3378c4cabe71acc345513d813200da876c09901360f227c3d13d1f0e43b2af2c09d2bc957c62ad8d36abdf07cc1e255eda3de198aaf5c2ef05ea1a2aaf4c0610c71470e02391c2abcf0cdc1ac55e5888a00daaf1c5010c32111431e55e1822205ba3c2c3930f0a0e3a3f6c7ed0691577e37a85c2ab2b033caca55dd86021b2aaedc7131f55563eaab85c29b6b563c6da8d9a8327064c2df537d8de64df41a155d99aae1a5469255d78e4a571c37d55d585b62262ae9c393024a1beaae8c4bb098e3bf2ae7c63b0dee186430d835d2b9b051c01b55c7867e571aae5c05b2601572606880d30d95571e1a08036ab8b3a7c2c88f22a3af1c1c8eb47718e0e1dc2954c0692551570e2b085d7249957062e7873c823f1c9c37d411d823a047c37d4ccd8e0e3332adfc71d0cc950e62e585bca8370f94613515b841a06226e1c7091b8545261ef861705461a2ca1c9149032e172ca0d83c706021d3c0f9915aab7b15842d754398dfe56348a4c2a30c2e1a3c3458533287213ea1f9c3f3229156ee2e7920c863f0f7c057831f05a5252e052894aab730344067840e8513089c14455b78b9e2962adac443095941fe2a7855720fd56ce148908305154efe38893beab63173c3808a58a443175c91055afaa821caaad6c3a524dd56ae179840eab5310143b755a787a6173c71455a584760d5aad1c3e5082534062ae855b1a0148862b09220ab27118cac955a18036056ca9c559f989e117c620559d8e2221443a14ccd8e221c4c666559b8ba64ff2accc3e52b2f4b1ca33559581a617c2ac9c4611a4939262e78e490ea156462e78fe897771a6c5dd558f8aba15846ca558d8b964a2a629c69918a5)) (q (ReplayFast.packedGroup 6 0x264392837d070e57f437a85c50e6a28fa41ac0d5005605da26ac641119e027404b802f003602647438e551d3a3a642d5852103b210fc26a82e705b63a84747883509de20c441992a12502127497b84b3096e39b474a8587090120d604e8e99012e395428386cd1d35135604e8e99087e026474380971caa190404681d90a423aac6ee8e9a831b3bac32088cf00d6027404b808d005e006c04d809926ae3c9473089d91cd613545318e871caa3a3474e8e990b560b94290843f1d563a6c0c684ef0a123a5426e847e831b0b942d58835106620dc98a92810f264b840c680a100225092755c06b01de4a8a735c957013a026c04c85c72992170a531cf2523ee39844ec8641012e00ac04d80991d5639ac75a8ef105ca3b4c40f92ab0f5e298c8188ed50342068c8fe8e809da70274794843f0a3600bc00d849d096612dc23f8f1a9d57076c320809d005e006c04d85210b223aac77782e51da6128424f843b09663c5c786c5a109013b4e04e809b1dde025c733852100d6023440f92a125564a9c53180ed1da60a0477a4eab8c82025c04c888d103e1ebc7868eab1cae04549704f0d81360264753811521593aae320888d254214840ed806b011a02641729387254e03b40778ea91d6609ec366866293b3190404e80991e1a3aac4ec8e93270e3c42730c0d5005605f24ecc09d1e1a025c730802f003616942d084810bee3c3c9e2850713b14e1e08a8ef69e4b1c741d18f24a6af026c04c950126ae3bfc9c383acad770c74168538781324c8a9abceeb14de4d5c3928f24a6af27048688eff13a943461f28ef88ecf0f5c3b34f2584da199437b838e9e0f026c04c93869dff026c04c83cd078d3bae4a28f2526ea29ac04e809b1dd63bfc35d867f1e0d3e4604d8099079e3e42856c09b01323a9c7468ef11def223475ed35725c139a604b8ebd1cbe42b407a86031cd13af607680ef1dee180c75e4f25928a3c9435d86629e4b025c04d827704f60b446bf49bb8d2629aa4a2c7210c3a5aea467c9bb119e43cc4a28a6a92af036406a85f0928b027478f8a512d6a281cb7589ef08be3c52467c71d0e6a1c7404d8eed012e0ea44ab827b04ee251477982d11da20ab446749578c82026404d8eed003600b476f866520121bdc3e592ab12ae3b44907825492af026c776809721a239924a2c0d500560e8c0be8e9701363bb404b827b04ee3bcc1688ed1055a25140b58956937700bc00d89bb2de23c94b7996b508fd5bce04e80971cca3c7c78a850901aa00ac1d1817d11ba269c4fa816b1d2d5bc6528866d2ddf5ad44f756ed94d61a4c52856eb805e006c503848309d625f451f56b5805e006c2a896b509c93c969ba873501b2035c01683ed0e3e1b2c1398a299e4a191476f49bb94c2035401594c7137623d40be8e9702d628a2160c3d105820bcc1e481eb01cd5ba630b803305460d143d08789241e14cc0ce84faadcf026c04e8788adcb0a8c1e88ee305aa03f405a56e387b6090c1674133866204cc1a54aa18202420a539caa1157e04fc53956e18dfa1c042d356df8b5631eab6ed3490cc1083e104820f06915b6e1048260a57b1c3495e8beeadb31a6468c56d7903a2052b6ac60929d95b4e0ed95e0ada303ccb1a56cf842a59d2afac6e92be95b3620b85bcab3f1bfc38087032b3e3182b65c70d2c455b2634a8914ad8f1a4c6d54b878d3234925a0cb87027a2d02b62c6991b0d32d634c8cb4ad871b0c36856c18aaa53aa876c6ed0e7243b2b5fc31504d20a42579c5550dad2aae5558a7b027e2bcaa96c725072d45c688e904d06ce45c21dfc1e703c2527a0e1c3bf038654b2b5ec0af05ad424638083df2121088611082a8ad771b1432f5381803e4e029ead3d525a5587e29c961ead730eb414556b78a7214c411955ef83da57ba97fc6ff25fd5ad6241859f08fd5ac603296b0ad670cbc1a556b180ce01ac74b48518e2221443a356af8b8e173c0cf40f9809e03e2980c059260157ce30e95f2ad5b17442c44e4b8736392ab55c6b304655aa604d82fb2c495a9e8b5864722215076291941ca78f010421e8509278e5a960758080ad4714a425756a1873e09b4145569f87fa1d52b4ec7f7109e0dc49d2c6e30b3141c69d292309ed741c40d18f6a8fbb29444b5822d13350ade7e28fbf008b011415b87dd28190b3616695ca82df04540b7559187b2564280bd0170b22402ab4dc5a9033d4cae268932aad3300ec03f56978a4e3632b4ac5cd27b55a4e0f8817aad23018401b84731c995a3e31b8e4c8613082c1568308ad1b040c36b51ed80aa47b2b45c05102b55a260bd8179019e007404555ff8a5e112c258554b8c8a4cdc3e988770ce94b8e2ec849d257f003c94ec0151151495634b86aaa1fb1494358495380ce01a41b9494f87ae0c64167494da51a1d7c2b195e089b3171c2f385be83df07bc0bd4357827a3ee2114c4d917e22f9c3858357175a08a45ea86710cde2fac5f692690c2a4fec11392e317825844b0795fe845313645f88be704522f248e888a7101a4d9c314c30508351596078929d010108a695f894f12a60c941148beb0dfe18e47db86d70dea1bdc377854d0aaa0f341f9952c84530c9426c8bf11522253c4a9866b17da08a45e0839f04da1c9425182910516014cae383f1071d08a626c8bf10cd60d5c5d6954b046208a43148be702d6) (q (ReplayFast.packedGroup 6 0x12fc43f49018b9e00ac1e985a12b411f7647380d5019608143ee48e781ae035404d8099074249b477f86f30e3642da3eec7dd0b42234a3eec01b0056055404e809701321f74276929301ae025c0168f391f8e03ac01d83a3091e190432382731f811f7600d802b02aa241ca63809b01322434196834b0fd21fbc3f988470fba0f841e583c70df21cecb0d85a1124644a448d47dd860e027404b8fcb1e72442c7e643078e2e0dbc3238fca831b4f8c36b407780ee1f74b738307031a036404d80992a02233caee86d08fbb01dc0c694c7063a1f7220fd6e70d2e29aa1f6c3df22710e1604d8099067a483a183c18d298601da0c6c077031a0c1c1c2828327f50e16192838527f609d45144385a7f61dbc14089bb138227548688a6e860f01dc0c6809b01320c1c4f783cb0de61bdca70430780ee1bfc06580d707da06341c295b71f220c1c016827301aa025c015801b0132103c20f828102aa081447393d9125d239e04b809b0132274448086471dda3b444738e7a9203025c04d80991dae3b3c73988e785663a8c48047ddadce239a20fc077031a0c1c06b802d04e64dd45308edb0c8e3bf21c2c077031a0c1c04d80991dfe107c1fb838507910fb618e818c860f026c04c8307286a1bdc907430785060a1c192863b0dee5b9c06b80d5013602641e5840f26ea239a0c6c0772dce035c06a809b01320fb45248307031a1f741fb90b70de649b4473d10514d51f761838f9107c2035c06a840f0fba035c0168273012e026c4e0899b12d6298438b832d2d72089c1428bef0fd21fcc1b7864722823e52276d0731f950c1e04b809b13e9063603b818d1492252406b802d04e65b9c06a809d011a00ac04d809902fa39a4473896312ca0c1c7798ef51dd23aa476c8e8f0a360b8c10681d511510c1eb5880772dce189c04e808d0136026418382af09da3a9c7778e8d0ce6075428d94e892cb027404b808d0136026472e8e671cca395c72f8e5b1caa083428d81d526b5239e04b896511ce274673286471cb5259677986471db1239eb58809d011a026c04c84ed0c8e3b5c7708ea51d160abc16d851b27b913b6b58809d0136026478f8eed1d5e3b7c74b82e3041a0abc0ea811512ca0a5c47387db09da4a040c7494981ae00b4524827307da0f8403b809701363e4452883f7134225c44e8832d0e2e06341468949044e0d243f487f306de191c7768e65055e3bca528ca4907da035c06a809b0132103c85b8385870a1bcc9368a60949301dc0c689bb12d61a745034a2981ae035404d809926ee276439090b687db0fb44f7c0772dce29ac783910487db01dc1f68eff13de26ec4e88385104250aa4f7c07707da27bca1586d7145257ec7838f5c94535b9c2fd8a29013a026c762867d1d7528a604b80991d463e44783899512ca546c72c49ef80ee5b9c06c80d713761b2c368438581ae01dcb7380d90d9600b41398a290c8e0e124ddc6150e3a1994a5993fa934f0a349fd827287db269c1f647dda6ea032c00d87dc934f026c04c83cb0de61bdc39a82850c751f76142808b09c218fa1f6d6e714d644140c6c097013645f203bc0d70196006c016818d00ee0fb404589bb04e61f744d38eff1f223c1c4f749a7812e006c04d802d1f22269c12a89f587a20b4a4d3cf91133612cc47d802b00360a2cb5c8423079a44e449c8155026a269a3eec3ed1376298406b802d04e60a0c18e82871f221f7487a864721d126ee1f689bb14a127be12a96b89377026caf989ba93b31bcc9c743ed8036032c04580d913b24dd439a871d07da138c98849d9850e006c06593670115269e7b48fc11f96191c804867710ee1f4a48ac01b0056055406a817d134e27d448a88dd12ee05ac9b449579e7618c47a3447f8b8e170a03bd4c7031a294404e809b2dda19ecaf9868f14c21bdc33689ef08fe027404b809b01324d9c2a88a07050609f418e828700ee1f747ba850721f111fe1cd88ab08fd233e04d8099080a540223fc69b12d5063623f818d119e255ca638a5092af11fc33694c72ddd233ea638a6088ff0634467847f070a191c52489d912ae027404d868c93b3035c06c80d5013602644ec438581ae036406a809b01320e144ecc6cb09aa1bdc85b83ca870b035c0168273013a3b8404d83851dce190c3468a5a88ff11fc3238a490c8e441c4abc69314b511fe06b802d04e60354015847f02fa3a2a23fc0d7005a09cc39f847f106b3b942fc8eb888ff026475281d5013a3b8421f851b005e006c2c885ab0bc6217c950849b096612dc23f8edc89ab027404d868e870b3b5c33f8ee6831b035c06a809b01323bac0c683850de61c9485b438593b2255c26a818d1dd6233c06b80d5013602641c286f7216e531c30e809d147e29ac51885911e5213ac503438593b2255c26a818d1dd6233c06a801b005a199441a83852b0a28047c893b90fba095451885911da920d604d8665031a3bac06b80d5013220d24ecceeb031a035c06a809d013602642e385c30de21bd437c8665106b09b485b44d58c82233c04e8097005e006c26a88351caa3a644ab85a912fa276474a96b50901276621f851b096e14249a7849c92af3bac4ab4835831a3bac06c80d5013a00ac04c817d0be20e1c2e395df2bf913560c6809d0136026426a8ea71dde3a3477885ab13b1135641a84d493b30354015817d013a) (ReplayFast.packedGroup 6 0x3d324c3c50d0a0a3d2a4bec0f3264225920aec05702b925c602f815c92cb14147d5495d85d64d124a4c95d05a91ab617386ac92831c74499c6b32cfd004e009849a925f483c0f583c2925b2a045c1813d167924a615182d2924712fc2274907950e2adc5a148fb8dee1a1485b487f820a58b2213c5f7084d17ce53f869914f11346af586b90da1109e43f86cf0d661adc35086d7260e174c268842727a616842f98fe911f6237449194c70ba61d0c45a890715be2b5c56e8abb0ab61824aba83cf1549248e69c891b8d32346a483c5d30e8622d442788b3120e277464e92211a5617a4a6d49079086156cace816b19464d9434d8c2507b62efa47dc6cf0d660e1469a8d551a822b8c38a94c71952156c0b5914d0b2e2dbc42683dd10864d9462648dd8e22556a440c69b0d3f1a645ea44279102134436786b7260e1b5c47d909b08aa21fc35986a10ba60e142d085f30d3e23742f881f103e6109c56f8ad715c62b6456d87151235109e1c284271a6a351c6aa8d410aba0d4c38a88411096165c0b589071951109e49484270e6a3afc382812d0e8622cc42183532be215ea213c30512521bf4399842712461d0c45988b9108620341a9841b19c924a66948d2b0ac256740b589071939248e38787132712329248dc743125a0d4a440c91b0dad21fe36b888110fe246e08188f580aa022a43fc4d10d9e1adc98386d70d6638c443f888111f6426c47a84bf09763b1a483c71f271123d626886cf0d6e4c1c36b86b31c6221fc44088fb213623d425e8eca91eb134436786b7260e1b5c44088fb21364392440c6cf0d6638c443f8881278a23bc8da84b91e6123be25e84b51e39220636b86cf0d6638c443f82871102463425a917a910312dc25d917690ff220426886cf0d6e4c1c36b88ef1e4621fc47d88f529b523ee00d802f2dce3c3247ac88103ce436a477c8810dae0a1c8c048818dae2204081808b050e01548b984c122fd220601188810dae1b3c98386b709a2426c76148dd8dae13442f4832723e51f7e3ef847a9103134436786b7260e1b5c011909b098e435a34fc2750f3a531c139801f006a1202268c5a1014a50244eb93d30d3227921f6d5b704090e1635a92d30bee1b3a184c6150d761c8447d865e856f134431c42b584da0a4203bc0a3027e06b2011c88106120fb418482b700ee1a7c4be8f91120e234c011894912e1008e0118f690e52025c2088fc71e720eb41c282b512811a7e34f8881812e026c881892e8d3f220415b830900ee00ac00d809b02aa262c34f866b2be62642440c2b7061200ac00d96e71102055434f4881849e24ba34fc987120e25dc4ca84eb12450ade1a383090056006c48d897d11ea06840aa892311ba23d409a801b00560d1c0d081550612248c7b4809711de3f1c79c82b50a16220434f8787110e061473787a5050a0a1c3f596b3056d22067b480971e720ad403b866b0c5e22047df82771f8123be09a896491bb01dc04d88e911ba13ac47b96e711dd248e04e809701324a4c83a48f58612025c04c88f52dce248c0e396c91265248e1a383090056006c1f6815491eb0d1c18488f507db0fb449748f5813624a449195f30d2624ca477c8ef2be619ac47a491b92360d1c18480970132006c015815b038e234c03b809d0136266c9e895f313761c1ca2d944f0c5e284a4ddc07714ca19ac52b499b81320c241a38097003600ac0ad81c711a6246c03b945b294a286248dc077068e0c2404b8099003600ac0ad81c711a6246c04c8347012e006c015815b038e234cb73899b28b628624cdc347003600ac0ad80970132071c469896592ca19f47b44965813a025c04c92931f79246ea2d891a9293280449743099f2203540658601061208144a4895d125e258e04b809b22ad257600d802d10ed252606a80cb061208143008f91003600b44a4825507be44ca4a4c09701360b4449743098c023e44065802b0036026c01684111402080412a8155064a3bfc211829301161544184859f11a50c267f98fd31fce3f8c07a83088c031bfc4a48eff079a109430086d69293035406595fb040924be4fd895d0451248e03b892f0cd624a2473d071283d008e4be8023012e00bc015801b005a055c0ad85cb227921de18e825480ef01dc06c802f10ee16942544877940e026c47395f310ed240618e86d091f7036401786bb22a61b3a473c077005e006c016802b262e1544503948b12b9232650388778d2a29aa3eec32526cd01de7c88076860f027404d930e82c71bcc37b865e80ef058c1c280770fba25ac18380770fba41644b5444f807619e4b52841f90ee1dea183c0770fba107a0b1c0770fba266c4e0832d00ca01d406a809d012e0234015801b11f605f4464893902aa04d491d87e90fe6239c77f83070846058c7d88fef1e863fc408a844e860f0f8404e809701324edc4a484ed1ed23ebc183842125260754aea8fc491cf006c015815501aa05f406583ad040a3afa464c0770fba23241e9953a91b305fc7f548c98b9e266c4e088fb065a0f841e99539025a0d2c4918a3082c7019404e8097011a026480d90891ec6421c0b1844f82d610fc075803b097e113c80e47dd91ce1f74a63890101aa00ac0be80cb012e006c04c8155040a252446484ed097e23642d188d31f7525267dd817f20311f7648087dc92471c640b590f6921b)))) (q (q (ReplayFast.packedGroup 6 0x3cdc7a2809105d24d12544c0f31e5112ae320888f1e922a2472984db111e3d2407180cf09563c46010808a951319044478f4903a6038c5448f95095628e42218f4b1e8e02547884a899ec62a2479e4f958c82223c7a481d309a63d1c020932f012a3e52788c041265d223e4478f109de712d485c488f9e720d8c7a685151ec63cf400881e103ce07947298f371e9e3d140798591111d0d8e1b18f2890f3255c79c43639ea20d8c0788f4110f21b347a943639de63d8c79e81d306c63d2432384bf25c62a261748a891e890d8e7b18f3d1de6074c6f88ef11e96025426b88791ea62a247a28fbb1e6a548c01983631e853eee174836711421904846495d85d62572779cca91e9e14847a4851d1de53eae34385490a053e56aff8f4a9ec7074c79c895703c2079c0f28e531e6e3d3c7a2887901223d4c7a1827b04ee3d447a08f3b01e20b7c01f8f0d1ec53da626b8a389e1b131c7864f639e9a3d8c7a484bf0a424cba7b1c65b09ae5a8a7aec0f11e533ce44ab8e529e4b0b841864f1f8a963d2278ecc9d1e893c3628b932e9953079c79c48799dea3d446548f3d05d619147868f351e72079c0f28f4f1e8a1d041b382630fa621e43574ca999523c4679a8f0d83c63ce277ac5230a32147c7a48f4d1de73d2c778c4d723dd3bbe2c8849e99532a246544eed84c2394a654c2611dda02446548f369ddb394c7a282ed03a63d0c79c827b04ee079c7a08f511e763d3c078803f0a4a1d0496b932f10c612fc26284c70d5e3d247a38f4d0c824792775cf411daf09ec7a14a8983ca3ce2408c0730046039c81082d905fa0bcc79f8f3d1e82083476b936b0fa621e4408867f15123d2a774c5110a523d3426380f30a8d3b9e079932e9dc314dc2584ed9897e191c9d34e8f820e4dc272ec513087a13c26a3c27d1cae3d024abc01104c309fc7a1401192ae004476c8f48802317e47a791c91e8e255c79e8f51004604040368647096e10ec290849d104a4a84935883d20123cfc17d80111e6a078c9b896250a663d347a58e5d1e8203d44b240119e7a3d4432391c91e8e12dc21d85f91e9e148424e882524d6402479f8823240e255c00883671e863d14142828703ca3cec7478f4080230984008916692af47247a98f471ea23cf46a389570982180c7a64d479ea20404029908323f6136c7a68d471e91255e79d89572a9519dea7986769dbb12cc26284ab08863d1a76cc4db24160084a914e8f85f6026c080806d2d523d3474780e69daf008c32386451e924d7c7a9479f85ee3cfc04982f11e820bfc7a9806705b2039407080f50a321e4c98488790f5e1aac357867f0e7e1d047a58f4f0be216a42dd8f37203e063a132c2650f3e4b6276acf35070e3d12185c2db06153b4e93880809da3041c79c4ecf9e9657fc7a44ec788424cca14bc2db055a0a5a75dc5911cd105d60ee81d91e6a3cdc0ba8f389d6b207464e91db0fae3d24320849f1d5f12fc7a84eab83e61d3c3438ea988fe17c2753cf4304ee3cea2dbc5b71e753a9604982e5254d3a8e16e82e31e824d4479f4ea186ea3a7628b8e9b8bf23d3a74cc44b23bd3a5e93a8ff886ff3d0c1bf8f349d2b12ec7a84e8f84120b7407a85390a663d3c7a58f39012a14540358e551d1e2094950926b254e09740ee81d906c23cd40ba8f369d1f10fc746c49d1d0f191c7a84e7b82020dd47298e551cd700fc7304e6982fa3cd2732c01d2415398607980809cbf0b7c7a24d2b9a5612726a3d1c91e8e10ec7a987e71e820a0c6a34e5d850e3d0a72dc0f50a8d395e3f38f509cab12f425a8e5323923d1a27fc2fb0a661a1c27e84ff006a16d479682a886170ab41854ddd86fe3d0a6a3c6431e8e255c25b8a5f1a5753cc33a4ca983c23ce264ec37b1e8530960348793115220dc00a84f48d530ee439f83b1234e19ec36386a91ea52fc604991a8975f00540dd4b8381ea0bac25e941c967b191416e8207001a0054003820d1e7e0be415482ab077a0c2c79b87e325424b2c52f80811e92394c59e8f4f0a4a07645494b3d80e614d40f9902102023ce2592c64515262c7e049809115773cfc55bc3bd1e6d2a4e16e806911524bac94b8207041a218c1558f3f0d560ec41de867b077250824aec64514ca2572544c52f00e6191416e90211e7e40243e988790d5619eca4645b7850a3d0a2d9cf4d0fce3d248f485b70b663d122dbc1df03ae3d3c2dd8f368b673d343f38f49089601cc0e980231be22a2479b81d503b23cd47a785b70b6657fc0bb817b003a575c30e96829513191406283bd1e7e4024540d1590fa529c67a78a6f8bf23ce2532c003001a47d2531c0950a264d12436c1db267e3cd23f3c2e101ea1f9c18586430a2a21b4441925490db0b8407a87e70616190c25d886d0d3619d23f3c4bb01ea14548ac87e6817b3d0417080f5097a507479e80bd14c309dc7a140bd9e823d4425e82e10a2a03d479d803f01021dcc3bd882d107e02f434a967094b7148c95c8f5294af074c0bd4a5187be02bc0e84a498d32317250cca1914632a6434e8ae894531a6cac54a198d36284e34c8a9093df27bc4cd49f5863a5b8a4f7c69b25652756781829293a3473466d492f87a224ba4e0c69917e126ee4838afe9337266c4dd8b25027a2c7a4ddc135026e2eba4cdca9314e204fc54441938b96064a4c8d0791ffd261e4c3900d0a12) (q (ReplayFast.packedGroup 6 0x3d141308f3d00d2048479b8091024a048c171810f006637c43a5874f0df63d3c0ec8fc51e9614743a4c78f25024b822a9c74b071242da1bec37d0a932a2427acf4d0c063ce21bec1891e8a13d47a1837d14ad13d628882611e7a01a40908f3701220b8c00e878f25d64a9c940926b254213d47a985530a5e149c7a48f4d0c962ebc28880d3093a22242a4455382423cdc04882e30a22098479e80690f1e4a0427a8f53254e4a84069810f003a3d2c9708f4f0a6a14ac7a48f4d0c9610fc99a849d0a93394c259808a89eb043c27a418982423cdc087855310664a040c484f58a7214cc7de418990664a042a987db02423cdc0eb83e104c23cf4048812502460b8c01880111be2062432086511e92152479f8d4709ea19ec3438f4f1e9614842d58c248a93075c171810f006608345f89009031e146c3e585a91e964aac14ec5030cf60a7227acd470d0a1a1c37d847f0e91062601580250022039c41992810aa61f6c0908f3703ae098479e810f0066221478e81891e963b3c2a491fe831300cc2a98f1d1dc23d243ed81211e6e024417181d704c23cf40348123024a00ac012801101ce22143c9883725d64c541f08031087e13d46a38f3f041a509434b818889eb01a40088df10cf613d42d487490df61a1444947498e9217c278ec5530fb6048479b82611e7a00cc01580250022039c44288332502043c7a78e5f1e6e13f4767c0690cf61a1c449d15b1e7d22167708f490a2a3faa419c5530fb6048479b81d704c23cf40348091024a048c1718df10f1e20cc28a85131e923d2c32895fe9067154c0908f3703ae024417182611e7a01a43ed878f005600940088511102f3fac07347db804a00ac00880e91512039c2968f4c8aa7048479b81d707c2098479e812305c60094015803100223d4c2a980e91512039c7a685290a56149c7a48f4f1e96192c3a085ab0fb6221441990fd112619ec6a38f3e8fb72a247a6852b1e9e149c7a585ab0186205c2f045539ea6154c3ed4ddda53a12823edc1211e6e024417181d704c23cf403486b125d6218c6ee8f4f0fb63af63228f508fb71d0417190fd0cf61f6a6eec6b10066183c7a4969304c23cf432581211e6e024417181d726811ac6291851f1d9d154e7a982611e7a01a40908033004a00ac00886411bba1c843ed86b10a32148c7a68f490aa64eaa358c67b0c823d4c79b81d701220b8c975878f10c64a0435887411e9e5adc0eb810f002215242f847db82423cdc0eb83e104c23cf4034812305c600c43ed4ddd8c823d4c0908f3703ae0f841308f3d00d2049409182e3006237c437d861d0fb7351c79f820d0fb60a7433f8f4b17e200cc28884fc8fb70244171810f0fb64aac9409309031e148c28f85a91e92484c7a54d47a68e0aa2130cddd04c119762918d471ca612f495286558c863d42130c125024600c46f8827304c23d241c3c6550cba1bea130cdf1024a048c01882731e3e3d4c32081211e6e0b8c78e82611ca60e1c291810f15123d34293852b1e963d3c7a8843f097e3af424e438784c20e1c7294f1d9be20494091803104e63c7c7a98025005600440738f1d1ca6351c0828f4c9e3b00ac012801101ce03a40928123006209cc0908f3705c60e1e6f88f1f1ea6148c32080911ea212fc52b92a485c70b641c38fe91ea600c41718f1d0d6609ca7fcd16714e13fae1ba8f389e3b0b8c76b8f4105be3c727f4cfe905c50e1e17183871ea63fa61708eea9f7b3d3c72fd2e11e9513ce7de8170870f0b8c16c810f006213cc29685370a7214cc7a68f491e9e3d2c72f827306c23a541c38f350b22459c7ded2092cd50e1e01882e305b2397c1398df1024204941c583871e8a58e47de4fe7868204841c38e8c9cbf13cc29b8f490a663d2c21f85391e9e14b47a682e3018e043c019801d004a00ac6f886411ea212ec24e881f0f5e0d0c9708f1f02523cda279c02b05b2009400880e705c600cc00e80311be20d0c2798f1f04e61b2c19384051cbe3d0278fc6532c0513ce019802b004a00741a182e305b2043c0188011024a15c40948f350a063cdc7a584f30c82196c7a48e8d1dee4e447a74e8da68e42641e544f384e61b2c20293552a010b8e16c8025005600c40088f3d05ba0b8c7a08f3f1d1a13cc19182a889e73cf41718f3f05d23d141de8e8d05d63d4c00884f31d573d3c751c74f1d5615c42f844f39e7a0b8c79f82eb1ea61a1c7a5867b05d23d141de8f371d1a00947518f4d018e043c2d592e10f6e20dc27a84f3087e3c7c83c4e8d9e7a0bac7a985331e9614dc7a4843f0a723d3c0128ea31e9a0b8c79f82e91e8a031c08783bd1e6e4b843d892a11d2a3a32751c2eb1ea600442968ea29fc71d4437786889f8b1a0c27e4fbf83be295c1be8f449dd31914175936b0fa620fc774402d806200447348641005a099c79e402d9f7e00b401380111f8a024c04a8f3f1e960bbc2978fd39da2039a7e2c2eb0a322a2410388a89f7f00b401381dd03b63d3c79c8f450a6a427a132c2eb0b22192c1324fbd85ca3cfa7ddc6410cb622247a44f958a320bb49534f6385ea4b72447cf3f06c7024c9b74011911e00441b18f4d1953131c7a8401186c63d34008851719523d3a447ce53111e3d2407180cf09b63c44254401180223ce2255c83f0a8100461b18f4d151212ac7b18f3d03a600440f081e51ca6) (ReplayFast.packedGroup 6 0x3cf47a180c51e92148c0ea82e30122019c975926b0c960a0499b8f3a8aa703147a4852303123cd40ea82e30122058c79e864b11410fae0628f4903123cd40878025005600440748a8901ce3d3429585271e9e0fac7a54163818a3d240c48f35021e009401580310022058c2a980e915123d747a68f4105e24d247b1936304e6149c7a98f4f06c23d2c7a8864307d5154e2a981891e6a075404880c51e920b8c32f8f531e8609fc7a88e530c864c9a32fc09103123cd40ea82e300ce058c2a9878f240e03147a4810f00620bfc13983611ff1154e0628f49004a00ac00885230a2a3d4c7a682ff2c4a3ce20b1c1631ea10df60628f4903123cd404881d5021e0b8c964859114e1058e0c380c51e920624012802b0022058c17f837d0713144428a881686fb0624062818702c60bfc3ed864103123cd40ea8091018a3d241718f4304fe4c9c7294163ac26058c32f86f5025503160c48f3500ce1f246f88553018a3cf41be8f3703aa0b8c04886a925d6218c98487af0cb63d4c320810f00660074012802b00220d0c1c38571031e1abc35583890cf6484c39f85f11f791aa62a980c51e7a09ac012802b002203a454480e70a523d321bec12702520e1a062c8791ca6154c32080c503123cd4019836706fa3d1405f81dd03aa059c7a78f370a6a0ef479f900924fa1dcc3a5437d806600ac0c48f35018a0d9c7a282e30aa619043e488791ca61f841b080111e860df47a0842111163d34544840f00ce2fc479f83bd1e6e0244454934525d6082425988631e761aa4254437d8aa6204429b82e31eba1f2432088791ca62fc479f81891e6a03141b38f4500660ef479b84a901220df2408c2e31eba1f242a9864117e23cfc0c48f35018a0d9c7a28f531526024455b47e185e60be47a08f3f1eba2fc23e4c511018a0d840c48f35004a00ac01880111dea3ce47a990391e7a0d9c7a283011d42039a3a5d31d096612a23a4cf4520423cfa2a9c0330aa612c2358c04112fa4b3c7a54651877a3cfa2d9c2e30fae3cfc049932e8aa703141b081891e6a00cc01880e50a2214d4294853704e63d3c7a68f531e7a077454484ad0966136c2a98e52818b062479a806705c600cc06285110a6a14bc2948f4f1e963d340ee809515121e4c41f85b3095a12cc26989651e8d16ce06285351e9e062479a851103ba14a47a68a8905c614bc7a5809500ce1e4c41f80d3003a12940458e531ea2131c2a340c58066031425444fdacc2001c12e40c58966062479a8033002237c427e8f450d6202fc06281d51e723cdc09381290b663cf425887490ca20dd4130c2611ea51d2617180330962190454082628b670bf42d946b189fa3d1425982e30066009401584db0962394c32084d71e723d3484f8a891d3a1ac227ec4b303123cd4171803303b612c432084db1ca6135c79c8f4d1d3a2a2427e86b18d0a3cf432d86d28d0b299445044fd83123cd403382e300661a1417882f305de3cf47a28f3f03b6024c27e92a71512454c7a64685804a00ac0088fd28b6700ac012801101ce062479a80331be207740ea8f4f1e723cdc2208127070e12c2292ced71e7913f6966939325850e2629a852f1e9e16ac7a5430d86ce09720c4c189061a3d4c17d830102421f22186c189061a3d0409082f305de1f22186c30d1e920e2479e818901ca00cc13584b0861b0e2479e88791ca601940908f3703120bf47a282f71e7e3d7418680d101220b8c08780110a464bac14d87e5034213f420882051e7113f67ae8f2487133d7418681211e6e024427e8f4f0a4a0e247298ebd1eba16ca2dbcf5d0c9616ce9f285b68aa725747a844fd85c600442a985190a46147c3588f4d1e923d2c32096691d323d1c7298f5105321dcc93e84fd04c5154e7ae8f2907130c340908f3701220b8c0c480e5006600441c48f490c96228427ec36102f50e2625884a90c820df62599344861b062407280d102423cdc1718025005602fc06281d903ae3d3c79c8f45221e255c17e8f531ca63cf41868f491d5e5072186c01104c320447a8418980660094015801104c23cf41be80e701d20c347a983891e9613f47a48f3902123a3c7a08189095212cc2d98f50831300ac012801106fa039c79c8375061a3d4c7478f410a3203a40c48f4504c23cf40908f3701222a4c27e8f4907123d2c32095fe89fb0c347a9802b004a00441be80e704c23cf417184fc87130c347a9802b004a00441be80e704c23cf417183891e9213f679c80e912ae0dd472a941d1ca50e261c4873f061a3d4c28f802b004a00441be80e701d206247a282611e7a049409182e3006637c425884a90c821c8425986fb0c3a3d4435788831e724b34747936b167a3d021c4c30d1ea6147c273802b004a00441be80e701d2098479e81211e6e0494171810f0e923aa47a7430d802206247a282611e7a0484092812305c637c43a584fd0cf60c3437d868511f622c479f430d8e960df46f880110242048c09281891e8a13f44198f4b0056009407380e91e6e0b8c08783890aa6103c20892251e820c343f087af25c23aaa419c6830d0e154c37d44fd8e960df40c48f45024a048c0198df12bba19043288f49106613f47a5483380560094008837d01ce03a41308f3d05c6146c79c895706ea39543ad8e528e9301a404881d90e911d2e015802500220df407380e90312))) (q (ReplayFast.packedGroup 6 0x4d340738f3f0a920bcc04990091e8a4b34137829d1e6a076c1b38ef50d0909be43c8e53098a3d1ca0a8ef5216a3d3a016c5b70a3e3d4c0118011269200b47a482751e76152424f402d8a220bc401180c50022222c2538f4d0bb200e4901826f0059176643c8e5305e2008c008888b1e9a131c54485b9a53e39822dbc5b70a49127e43c8e53097e00fc28880c50022123c0408f4b0ee614c440e8f4f093e3bbc1bf8eba8b6f147c7a988791ca6004417585b3269a3cfc2a4900924fa1dcc2db8f490a46154a2dbc8791ca63b7443c8e53010201049cc8f468b670bac01188791ca6004407285110a92154c7a4888b0a6a14bc7a68f4f1e96131c5318ee903b2077c1068f370ca23d122a9c4bf0eb5147e01188791ca600440b182f51e9a039c54485110a6e14cc29c8f491e963d3c99a8095104a4a84935848f007e3cec13a8f3d216a402428f8f451e7e1b1c1d883bd0772469a28fc8791ca6004485a8ed91e8a0d8420784251e71140e01b841d8886112c7a38f4b098225921b1c1771e69086e28a84b526fd05d67a985391e9e01ac54485110426086c79d8f3f05b60d8c1f4817487d73d047ae85370a5e3d4c7a583eb0426086c79d90491e7d0fae2978f4b0a6a3d3c29b8f531eba031413983e91dda0e26263838887d307740ef8ed48713019404a82e10a22494c99790790072110c901437da82a32a47a395ff008225f47a541bba4fa20740dd801514bd0b8e30b863c853b0314008817683130044038966d1e7e1de43f28773105a019401180e726920bfc17e8f411ea63d147ae851f0b723c941f486ac82c7042c7b1412780463d42062c0c51e920bbc0938a70825314c42dd84fa824f0df479e81271eba3baa093c1631e6e0a741c4836100620df479e82fd04e637c409481271e3e0ef479f80931ea619040c48f3503ba03147a4806705c600943c9865d104e3d344468f4b251e3ce21c4c37d1e7a0a7417e81891e6a07740628f490b22058c79b82e3021e0e2496480930ca10e260628f490fb60e2214ec37d1e7a03147a480250056004420e829d01d22a247ae8f4d1e823d8c17883899ea619541f5429d9e8a0e240628f49021e062479a841d22ce1e8c413928d06fa3cf40ee859102c63cdc093806705c600c49648ea5001e3cfc25082f70c820a741398f5307221c8c3a08a34871310740628f49021e062479a91670f46209c1be8f3d03ba1644171827b07123d0424d8f5d001e4b2220ec37d1e7a062479a81dd018a3d242c882e306c23b5c7a08f431eba09fc13b83891ca63cec01f80810ef616cc99788270c8245521c4c27f1ea212fc729437d9e7210747a983891e82058c79b80c51e92062479a810f032a0df41798f4506ce4b7c3fe916686fb0e247a08107018a3d2420e8f530c96062479a801106fa0fac1b38f451e861084102441d87123d040c48f3503ba03147a4859102c63cdc171810f00220bd43ed829d25920d9c79c8f45084a041c0ca8204853b058c79b803305390e267ae837d83123cd40ee80c51e92164417182659d0e099214ec093012a3cfc7a585330d0e067428142658bb24afc2504163818a3d240c48f3500ce0b8c04881d502c63cf420e8f41053a3d7432082651e9e16442908793104e3772132c41d053a058c0c481872c2603147a482650a363d2c52d866484cb09947a9837d1e8a1d3c015841d1e82154c01280111eba0e2407381891e6a0754048806705c6043c98487af031e16a4aca437d883a3d040b18f3d03123cd41b3837c883b09947a980250056004417a87db1fa60e261328f5303123cd40ea8091018a3d2403382e30a2214cc29c852d0f263d2c7a78f4d104e0e2214ec2651ea6062479a81d5012203147a4806705c63d047ae865f0f26209c14e85330a7214b47a58f4f1e9a0e2621f85911d2a126a14ecf411eba062479a81d505c60244033865f0f26219498492ab02c63cf41c48f4306ce3d141b0855304ca3d4c0c38033003a00940158011083a3d3c3548f3f0b6e058c79e820d018a3d240c48f350b22075417180330e7e178c2d485ab053a3d2a354c0c51e92062479a8011030e09947a98f410aa60e241b081631e7a0d9c7a28f43083a3d3c2c8802b004a039c7ae81d505c60244033865f0f26219498487af021e00cc354873f0bc616a42d58f4b0d0e140a354d5c90d0e397a20ec02b004a039c019801d261a4ccc20e83431d460f2232fc1891e6a058c79e838906ce3d141b08f410aa609947a98187018a3d24019801d004a00ac00885110a42146c0738f4f1e961d3c98686870b6f0d0c85b43899e82154c0628f49004a00ac00883891e823d740c48f3503aa02440628f4905c6043c964859110423d3a1bec5531eba0df40628f49004a00ac00883888aa73d741328f5302c63cf40c48f35018a3d241808f4506ce0df4177c5210a2a197c7a7426582c63cf40c48f3503aa03147a482e30c96148c2db82651e823d742a983670fc23d12132c5b7018a3d240b18f3d03123cd417782f31e7e3d14106836704ca154c7a78a890cbf17dc7a645b7818a3d240b18f3d0c96062479a810f004a00ac00885b701d22a240738f4d0a56149c7a78ef71e9516de0628f490a46058c79e864b03123cd40ea809100ce0b8c975879324d6209c2a9865f1e8216dc0dd8e53002a001c250816b2505197e0c48f3502c6) (q (ReplayFast.packedGroup 6 0x1407488791ca6019414e8f351e8a076c00692a7259a219c3b980d302ea3d1c0058f3d06ce4fdc45084fd09ea190403c81bb27323d22005c00b053a3cd47a281db10f2394c032800501d20034433877302ea3d1c0078039007e3cec109800501a2033406588791ca603141398641006e57942218f4b1e9222647a8400f853a3cd47a281db10f2394c032800501d2003443387731e7208341ba400d9e8a0a7479a8005019a03140498095001a3cfc7a5800f1e760854b3a8f4702ea1dcc93e830d14c23cf20bac00510f2394c14c8fea801f0c1443c8227051a00140058f3906ea042443c8e5301263cfc0078003060a03a43eb8f51098e02043b9881d1f761b4a005cf45000a05d479e817d03123d1c7f580050016000c1b0829d1e6a034c43c853b1dae043410687730f32152c7a491671d35083643c8e53000a03a46548080831300140c481df9da23d020c4c0051fd621e472984c303121dec41f8e5a831321e414c8e5282fb0a7479a81db000a03a443c8e5300ca219c3b984f502fa0a647a3417d853a3cd40ed88791ca6001407480cd019603146f88f4306ee0e040be8f3b007e32a4997417d84263a5a0bac361053a3cd47a281db000a03a406988791ca63ce41ba81071e8205d47a3854b1e9212f40938003001a3f54b30417580820a64261932f0ee6003493e825c802300140748264800b05f47a48005002214d40ba8f4e802305f47a48005053a3cd40ed8f4504d600440ea8f37013201cc0ee8f4f221e0982016c443095100160c48f4d04d605f47a48073005a001479e82dd10f2394c7ae80c50022083479f82ef1e8e01042618299265e1dcc04a800d24fa3d2c12e852f06c240840ef8f4485df083479f809b04d605f47a48073005a001479e82dd10f2394c7ae80650022110c17792a7012a3d2c29780e705f63d4c17b864114ca12cc8f742f7800a3cf475e87d485df05f47a482ef09520bbc135817d1e9200b40028f3d1eba14dc2978f531e960254256864106162a4c7a2420d83123d34135817d1e9200b40028f3d05ba21e47298f5d00ca024c1068bf121c64a9c320931525960a647a3844305de28e49898f4b26c23d4a177c8791ca606247a692cb05323d1c0be84d31e910a6602084c31cc10626135817d1e9201cc01680051e7a0b7443c8e531eba0194008852903123d4401180e705f63cfc04982ef254e2fc49658641053247947a342ef831205f47a480730a5200447a8802301ce0c047a281d710da3cda0c4c2f702fa3d241b182ef1e963d4c0be8f490a520044039837f0312408479f867f000a3cf4135802d05ba1d821bfc2ef1e9602540be8f490a5209ac039802d000a3cf416e8f5d00220dfc5f8830b0e910dfe0be8f4905ee0d8e32096a2861709ac01680051e7a0b747ae80c5002222841b081df86ce39a20c4cf4503be062217bc17d09ae3d22177c17d1e923da4002942d02fa47bc7a4426b82fa3d2403980111dea3d4c5378f4f0a2e14747a68f4b09ae4a4435f8a3882fb05f4135416786c2031400881671cd109be062801102d20d8a135c0051e7a3a1c43c8e53005a0b747ae85531ea105f62908f4f1e7205f42fd8f4c83133d3c2fd8f3882fb00b40028f3d05ba21e47298f5d097a1454743875a824f019443392a7265e1e343b992cd000e4c740b5825c800b00b418288791ca6001417f8f5303123d3409380bd817a3d22093c17d000a00b40c48f4d05ee3cfc7ae88791ca63d44263826f04d63cec51c812682fb001417f8f53005a06247a6851905ee3cfc04982fd1e8a0b6406b80711eba21e472980c5002212cc1378f3b0426395c7a48f5105de3d3c1be864104e205f479a81db0f3d0bbe43c8e5300ca03140ef8f0d10ce00e441c850284df00fc04087790fca0c2a0c4c00505ee3cfc17f8f53005a3d7443c8e531ea2298479d91eb061619ec33f87e31e964b2cb4b82991e8d049e109802d10f2394c00282f71e7e0bfc7a982d901ca035c03880c51e9619fc0c482991e8e018401b844308923d2434884bf0c8609ac6a8400580e200440028f4d25223d2c093826f1e91049e0028f4d00e20044294812684df00147a68071002209bc7a7852b024f049c073426f800a3d340388f51005a21e472980110046039c2968f530c860b8444c817585de3d0a002c071005a0c1443c8e5300223d4401184c701ce09bc1f58f490fce3d4c0ba85390a6609cc7a78f4b06c20fa41bf859109e659ac00288270ef606ea137c8791ca63d440168f5d018a004424f8f490cb614d42978f531e9e3d2c136826702fa09bc1c4449f8c82144443c8e53098e00b43f38f530a663d2c99a92a1107a396a177cfbf04df077479a402d805a3d020ddc4bd1cc100b67a88525005a008c00886450c8e3d4c7a482f526b900b643c8e53005a01bc03880731e6a152479e8f49097e09bc17789b706ce3d147a182811e76082401f80810ee6207493e81bb26d63d4c0638ec71dde3d3a177c02d10f2394c0398f49097e01c479e854906c20bbc79d82811e8509be43c8e53005a01cc7a484bf00e23cf4037854913b209bc1b0872507260a0479d82efadb600fc769426f9e8600b4137807300e2198c06e80111d8e1084942840e84df21e472980711e7a01cc7a485491e8a0ba41778552805b147c7a9802310f2394c00885b7005a3cf433182eb0b66) (ReplayFast.packedGroup 6 0x19bc3a48b3f18b21b649428c870366312c4c989950c0a153c2ab83fd2cee31c4b518bb90172124c0518fa28e93180c10181fb1c7e5b8421586d48dd731648918699241a1bfc64041b38b4a32343c98c8f0aa21b644c9899526ce1b3c98386a10e9231c40d98c790bae1dc20d9c5c70c0a041c07385330b8216f4375842b03661cf23c9c6d918e22acc2cf8c650b4a32342a88993132a4c1caa892b5167e1e3609b92608ec30f443b08c650f071c0442c4761863a1d2e3a48c8f0ec24bbc44e884318b21d2c90d8c708e971d2c2a786d68ec3264c4ca93670dae1b4462585570a9e19bc07386bf190d1d6e20b8f6e8e931d246328c590b9a1c0434e8f2d17711d26071874918b21d2e22a845d08c6312c640855124d24c423a4cc8f0e0e316434c8c812bf62cfc397889d108615fc09b8ab28db317dc36786d9191a174c3508749132626542f694eb1c7d1d263b88c8e8db3174c4c9899518e217dc2d085a518ca312c36c962b0d9e323c35087491082510c90d8c8108aa49a23a4c711131d1b6663885a118ca156c2d28c4b0ba6321c926884d1086555462c46b18bce4b4a357c08f00ca03ac9f945238a46192c94446ad8d262f42354ccff027e2d7a119c6c504651a461e985cb032e5522342c5510b4d19fe29683d725ca49bc08480108cbf05ac1b9441d82d6107232ec05f0b0e48640ad42fd85fa09ca32dc69317c1195691f836e88630fdc218952a8ca314542a1463d8c0e1b648e7868a8bc7019c0328182818b031433045d9a44a002a2dbc6f706820cfcaae45b3826a04f45ab4431886210bcb0f87528aa73c642838f168a973d6482b449181de00ec24893348a93027c1578f868a4b0ac4254401f803e00c40ab451f81a24eba281cc4709fb30fc2318c4089eb5a3404544f3925a13cc09b813f156113ce57c813518c5129e07d80b8893f149c27d447785d23b9a229c3d105465ba48a4947a88934db4aee83c288833dcc28490d28847015ca5a441d826a0604ab9923a87d70ac425642418ae215bc12043e98d3a1a6460443999af21a7460643899a3a1a745ed438785465aea1bfd6af0e790df6229850086f71e7403093d286ef0914a3443758d6a1d4a1b1c3152d850c2eb14950b1f16490caa242f797de48f4a3342ef8d72421214ec61508ed0a5e6d7869b1801084e14b82130e161c346628705080a1d4a14bc7070e1636da137c731030209ae3d488a484cb0e6c90042138e161c1c1098db684c30f6c1218e4a84bf0f4416b42138d76084a12ed3f10785084e384870b1b610836019802102a9077e0dd8b7f026a317a0ddc137027a2ce20c4c09d0a62425a0bed04b1fe605fc780417587b23e7a0a3c3db0676051c7f24167914e475c40686a1297a104a086c2a32be503a6151868e818b1bdc377838e817b091c9fd401186024272006c1591d7d002e1ec84328013014470240078a2e03bc28385ab03161edc94088370f0613bc00480a6800b0f541cc40039e72000c00281071e820b7c7a282db1e7e0b847a982dd1e7a031c14e8f3510f2394c0038f4900161dcc75a85911d35002e00281071e82001c7a4800305ba3cf473d8ea6800f000c16f8f4505b63cfc1708f5305ba3cf464e91da80070014768800309ea14ec00288791d3a0432001c0031e7a002c14e8f35000a03a443c8e5300ca3d0c79c837b04ee108c0838f3b2b723d040038a6f1e9e003c1d6800d25a63d2473d85910ee63ad4447400f866e5a12006ca6f0016000c79e8007000a21e47298f39020e3d047a1837b084656e413b8f3b01d201941d692d323b6223a003c8791ca60a7479a8f4306f6001479c8423020e0dd40ea81dd1e6e3d3c1dd9333000e02f47a94007800a0dd414e8f3503ba3d3c0ea8f3710f2394c6f8837d08820e1a001c8791ca6000c79d8209000a03a400580070ee649f412e800f25a200347a082971e7e4dac14e8f35163e0ef412d81d51e6d003e0018f3b0412001c3b9927d04ba002c00280e910f2394c0328167163e219a003c0031e7621e4729803f000a03a40408f3919520dd2001c005019a21e472980c500063ce41ba800f0ee60a647a380070fa64b3493588270022024c04a8f3f2d9e3d2a008c8791ca6001414e8f351e720dd414c8f4701d2019495392d704de3d3ca0a8f49097a45940dd4007800a0a7479a88791ca6000c79c8375001e1dcc14c8f4700c2001c41c81071e82002c074936b04ba19040b3816b00223d447a48b25083a134c9898f52800f21e472982991e8e001406680cb018a081c00380370376110c7a4400f801621e4729829d1e6a000c00280e900ca49f458f886702ce075494d8aba80070014074800d1e8205f4208825f000a03a443c8e5300fa05d4001800e82fb00347a0800b053a3cd400288791ca62c7c00781d503ba3cdc7a78f3906ea05d43b9927d02fa3d245c18f5326660d8494d865082fb001414e8f351e720dd40ee8f4f03aa3cdc06980cd019621e472980c502fa06243588f46831301842218037040e4dac320939882fb001414e8f351e720dd40ee8f4f10f2394c26194151e8d05d6002829d1e6a3ce41ba81dd1e9e03a443c8e532c6a4c747a38e55282a3d22007c00d1e820a7479a800501d2034c43c8e5300ca219c953928325521dcc9668007263a4dac25984930c8212bc7a4400d9da20012005c00503be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c460e43e380de01b400c80250aea056c75f85ff239a22743f5957712fe05ac7018a5886cb19a414484b3128e01cc038806f00da009400c8c0d06ca25e40ad88c11d7e180c0be8a0b23a2227445387eb101a10541f0838d135248ec0b583e30272411c74890330a2a11da60ec96d12fe0e348e883e11bcd303614489c50b3e286a4ebc3e113861c349788a41066e5622334c3650cd24ef4012801902ae173c9dd8e2893a70604abc87a48cd3036c06695a70409163e1ee8e2886cb167c144c9c5128e01c403780a528e20a2485490250b1e268c1acc36720a50a261b28455138a51c4052894701b6033410286690b1e268c1ac828912e50d660a883dd2d5a1be41ac4669814a276c2c7866913452736052807300e21054404889f2bfa1cbc38489e88cd302948e68289113a25cc42195e72afe277a1b2c947138a0d94a38858f80de01c41c683e1014a38bc4ef4365938a169c33480db019a17e4301820511ae02941b289e51346037c038806f0052277c0b590452096161c97f858f13ae3d5c9f4850709f64842334c669139a276c2c390ba939b19a409689c528e202944d1870d24b519a6037806d13990d9605289a3138a51c44a380290c4e0d94a868668939b3afc46b46698512579c4b942898e1a1cbc44e87eb00e201b4196834905124c122c7c9c528e202944d1870d0e5e226c3f983e12bce25cc196914f11ad0d9605289df138a51c405289a30e1a037406d8071222601bc822836722d2103c397889b06ca01cc8b985910b1e45e43ca858326661d34303866913d1271e2e38604938b4ecc2d280dd01b64dd4207894726ea01cc03880a5134627c41f289cd0e6a1c74b5389e8928f2714038806d05220c744a3869d138d2736038806f22e127164e289cd0d32271a4e2c9c52aca271c30b869513a51b1603980710c3a1b14a304c0988aa15ea600c2a7079122667d386ed0e7910c61e683f72a7610c22eac8991e6217548de4bf19a961a5c5ee4899a37622647914bdba60a03c40c24bd1880a0dd25d3c0992879140e2818c6108ba3152156c2ad1ee9086e2868047096a10ec10d96d708d12e3e5d38b930bae2e3a5dfc3d107852ee62b58588975f2ebc82e851d20c12ebe290851b20cd2e0e2b08cf896df1bec2b8c5710ade00da2a5cf590a963d6c286906496af1d4c2f84b4181d214cc3d04b3f8aae1b5259ec58702b12c96ae28f32963f2c7c0ea81db20dd2c7e80c81d7204d236646c8ef895fb020443c803d00052be61e8892884bb09741e54af58136505a579c09124e5000616e80f10002159255dcd211ac611846be4ab787ee0f341e14ab5a39a4754a334ab397b22a3c5df8bab083a2c82558d18f27064472556c093011e3e2254ec0eb1ed926de4db950924852a4e1519666944f0e6c5134a898de61bdc33049c193822a166c0869d1829270634d89c095033074ac04a718d361a641144a6f8d3235e232ac6550829219e18e886694cb450c894486787be091c4334a638dba3ee23e1c699187d1d663ac87c30469298629984fa94b7091c18e88678c7e1b5c433825e9377105497a92ee936f26dc31c4907920e26ec5c4813518d1295e67286711a15275634981b2936f3e2c128863e847308e4122803692e348644b841df83be2bd409f8aac932b2dbc3388b9c9327105440388090fd6227c7bb498f931e2d0409b813518cd263e57e8a85027e2ad24becfd12c9240ba4b2caf70d262bea4aecb7b291235a24abc6a1120124b668a86931a2d0b9617482e522110d368a1834c91f73694a448b9c91df15842eb8594916351ac6e548a1aa7648aa285c1090a150c36174830c913312ec47748938a3259c2447c3d92891222e3138d7e906720cc3b748898a364f7a442c4c71cd50fae37483ea91071454779421984325a3a43fc0eb2d3121e601d96a4904b1ca4412486d8b923dba271c4e310fd219e07f853c90b30f74ae7485387a6376a1a0c3412ba520de28c92b08c9b1c2c32645838e12160a419d3952af920b600e932c904b1c1c6e14817879a54ba2f7c5ef29e120464ea829081f703ec29e459381f6164a10bc05d042d05be0ea816e8ffb0bec34387768fcf1a1ca4e452385d6148a3f2c6f126611f8e2a686bd094a52ba3f0d3d722fd0fae37786f707d51f6e589869b15391f263358d508eb717243ad426f82d609ba3cfc32915e519feb20867f2c9d1e4e2e594828ec31aec1fd474987ee59da375c71d27f609dc9bb46d98e46547c19e840528b9142e296801083671b642859285190e31640d98c4b0e9231942d08c71191a1bac22a845f190218e438586070dde554c32646eb8e9231942d08c8d0a1631c43758c3d23a2228c40186d9250a321c0d98c4b0cde1c2c264853b294e1b5a3a4cab30db2142c9428c8718b206cc6258749191a31c42ad95550e2a124c420884b0b3205aca638c2e8e9306cc2ba85ad8e52169a285cab30a1631943a485a11919142e28587491919142e0d98c4b18b2117464786fd2b6e2cfc09b857f108221248918c7124661f0479681ad0b8e142c2d68c788e9716640c187ab10a51d263b091228dd71d2437585cd18ca448c190874a8e931b644c989950f261d241ec93fd0e7a153c2ab86e72d3d1e4e36c81b318b2312c9428c870cde1c242e685c718ca31e422e93ff06a51d264ca89930db206cc6259285190e) (ReplayFast.packedGroup 6 0x36c00c445b819a0f8c000894700320374052859f144a28548e8870b1136212c8ec924126090f8e06680190002060c3d588a701b7474451240cd80321c2439788a50f520294039806f0302060c01e80cd2052180c2fc905f20c203cc28b85b8819b0064384872f114a1ea40c08183007a029403786471c82180c835802581e614542dc401981ba167c06e81410002009406688f90032286c09d8131027a265c1cd89bf0e2e230c052807300e201bc0368063145a156c0b580db206e408c74584970c0640ec079901d0c220cccb2840db8282000406e8025019a23e450d8019027a265c1cd89bf145a05ac2ad813b02621c5c46180a500e601bc031825901b640a43a585990c0617e4426905f20c2210c0798517264a407422d921a81b7050400080dd004a033447c8a1b003204f44cb839b137e09640b5813b0262230c052806f00c6125c323875d0eea591c730902f0c0641aa066c5a501b900962d28a5c803303742d288f9143628b400c89bf02d6274a00cc0cd0bf2050406e85a5145a286c47c80c10b9e01cc038802500320e6c0ad899701b61e940c083e31fb616447ef43e380e60f8c6ff8a5887c7191c80b40db90864d92066c0dd0b4a28b447c814100e601c4012801901b626fc1cd815b0199036e039807100de4e7a066cfc108ee3f2a060c0dd018203342d28934819b0304462891d000224ac1b280db019a08140a0807300e201bc1f192ad07364e7c48443e3818224748e8889d10860d9492889168183009400c836502ae03742d280c111f2239446f91d1113a210c92892ad001e092c12188eb0d36232a060c36501ba036c06682050b4a0004039807100de0f8c50a8a1b14164e5c4a391d1114a1ea40008a150e122304012801902ae036c066820502820294039807100da05ac0b289a9073625e4956944f17b639bc7e08fcb092e03021f1c36501ba036c0668205004a00640ab85a5000201cc038806f026e3ebc7e08fcb07c6297423bc6471fa10f8e09b89470282516c1ac878d135a0e6c4bf43658b3e0372117c12d001d03760a080a5128e036c01280dd0e060e6c1d489a313da08bc82983e1079e4c8c0cf96430b4d08be0a080dd07520f74093c7830b4d037605288d712e60d9406e8135122257ec84889e50d36252a06ec141014a00044f480dd075a27b44a387090e5e22743f58973271627c41a5833106561b8c45287a911ae2f6cb59944f06ca1c04453880d1136212c1b088bf00e201b403185cd13be0f8c377822f024e278c2eb88ef0ee2165c24c84970a461a9c0b49279007e3b92117c2270e12029445f80630ba61dc42cb85950d4a1a9c0b484970c763cb4953875f13ca08bc4a54127928e05044b980a5000227a406e89ed075a1c2439788a7101a0d9444e87eb06960cac1f186ef271627c445287a911ae2f6c45f80db019a01cc038802500324fa410281551d9217742ed89cd03023f2c7e0818507ce049a1f1c94700e201bcb254365800202944f480dd13da25cc46b94fb13b503764b988d7014a009400c93cd0b42268c4ed815b065a55dc09e87e90fe64f0438b807300de3ed41b94001814a01cc038800101ba51c4adf871d13ca199430e88ba81bb01c403980010cc61a844a380dd01b601bc03683650b4a23e44618a2d14ce1b1430e8a6d2bfa33344df840f02d60f94a3390551d2640d482788b511721fdc427880d229e1b8c2cb85dd112e10621b2c5a500020504349807100e6276452683e30f2246841d6400180024e5403880730cc61a8451991d707c258fc4e54001814a000460e939513e100069ca807100e6198c350894723a2226c8e9889d10861c2c000836507c258fc1f18477156a1d0c46a85d30bae167c4d889a91d6247c4484447788ee167c50f447782821ca41d689c3079e23f40b591d11136212c44e88430e16156c8f885971276174c75889d7148204b41a9800f049618b4529436580e201cc33186a1128e4744453880d1136212c3f9889d10861c2c3948641014a037406d806f00da475c47e8365081e270c0b5914f1d260db482786e30b2e1484920841286cb23f4039814100da0e6c2cf899d0d0a287c09e84e50ab63022000c07100e6198c35089d90e16251c394864102820294036802500320d949fa87f907c611dc1cd87910b3e26740ad8a53143e1a6c09e876b1d0600047f0447781ba036c037840f138605ac82a436581ba11dc0a08729004e0f84b1f83ad276a0aa41218364983b01c403986630d4202944a38ab523ae597c4d14c0d865a534a4f5c1cb21ba071a4e2c22728f122ee34989ea88ef01cc0388de887c71bd4378807300e219921b2c31d27f10a2605f807e82830a241b281410b3e237a0a0c365138a23e40a08365128e036c01288d10e060f8c1f083cf06fe4c8a1f1ce2f11c905061b28289138a251c1f18141096601c403788f911ca1c2c8e8855b114e203460685d3183a30bc23b964d206511de45d807300de3094290904708ee1052617c0f12609309603f92cb216a105260ec07300de01b474885911df930368e888a7101a226c425870b0b2e105403884772c9a19a62fc90a888ef01c403783e106ce0e3446a43e386ca2714a2d88f886cb27144a380db019a01cc037806d004a006433483650aea056c75f82050bf20f8c4cb8a2d027a3ec47f785911fe90f8e1f194fb00de)) (q (ReplayFast.packedGroup 6 0x353469c870b23a24c1444e87eb11e2311c09a834f1e5a0ae45ee48f180ee23ae38085cd079e1cf2472c69b17b1237e46f8b690d322d8246fd5b100ed123e079848e91b7034c071820485b70b6c46d85070a0a3e4a46dd1750a1a3e5a012c025282214142868e6685b73e648c2850922ed099e16d9108844b099c11248d7851e0a2c081808a86bb0d9453b401f803e0d7246ac20301cd00a62f3802891a303f405c407780ee5b64696400180022ee2465c00115e923160008ba6918700045b74571800215c2218c0010861085e00082168473000411c48c1800226da285c0010a1519fe000867e917f00049ac45b7800216da120c001048106260008188917b000495a48bb800244c22ecc0010bb10bbe00082ee9173000494848b580023a5a44cc0012ce9058e00081628023000400842c180020b0244bc0011f15217e000969e90b30004b48485380025aa2427c0012a850ff600083fc906b000471f47ff8002587a185c00106151f4e000967a8f9f0004429474b800221621f9c00107e51b160008e488d07000483f465b8002571a312c0012a9d08ee000823a868700041a14611800254f2305c0012485177e000934c8b2b0004810458b8002427a191c001064515de0008cd08ad7000430545538002443a291c001227d1396000937289b30004912449b800247ca073c00101cd00de0008036893300042b54497970e3532031c6b50546018a244cd2515aa53ec61f4077891201da1f1cffb200216447d9407787c64144ab7919b2ade311c8288b6915ba34e468f925129a62124195832d0f82328c03b81a7080a514c5ee406380c61d42244c13b1102116e35a808105461e8403186ef0ea10f8e1f1845b08ee0f8c5c394fb0f85116e1f195a708b611de34c8ad488b70f8c34c8d2516c21e3468d43e39a9a0f8c5b48add0f1a34e21f1cd4d15ba569ca7d8c4686ff4f849b24365827e04dc552435988c62b52186d33f0721098e03887a08423531c64f420f826204ee34c813a826304c468f40818d6a179c0378081270a1bc4b3183bd09b106e6a448c4683172fc434d865a829b000424a860b28c5050607e81cc80c74f44031966282771a4c69140dfacca037c367413980021ad43679665220e3f8c344913f0dde0dd2098c6951a95037e000872325da44fc3a840dd806255c206dd1b7236216ac84a40cd87a22262063c2a32a1e03a2060c0bb245e016417140a59a66564c6a640818b8e179c37a86ef0b7a1a0c037407387a63f72038c0010c4901be2f3875080db0004ad240638c465a02014d52b0dce0f34a4f819d03360dfa013c001029a5732012c5531cc500060008025075601ba012c001064a00a42a88025000201c403683a505210096013802900020094037839f12da1c34397889d1136210c42588d100021c342cf897912fe156c8f8816b1206566c2cb4025804e00a40318001004a0e7c46a859f29f626a2031c02700e201b4b2e402780c6009c526406380e201b4146824714061a744b340278052018c313800100e601b401384e527f2593c726406fa1920002031c001074a4322014c02528e201c4036828d000202941cf89a3074a27144b9402580e201b414840198b922582000c0010182006401288f10e121cbc44e884311ca0d9446f80292bf623aa014d49311b500960a080010032037404088a50f5222743f5859f004a01bc0b580c713520e6c4bc80290272061401f834e805300a44a381410002006406e8081114e20342cf80c7004a01bc0b589a9073625e420a889d0fd6083c186927d0ee61f4c41f87cb0836230450a81650e16226c42580a500e601b403196610eba158c24b8ec30b2a180c79080f50a2e151a063c0c10b9e163c4a3801900020204453880d082a006401480010102226c44e884300de00940b59251027a22f44c6813b0ab605940b4870b1096018c1f082e9018e260c108830d0f961f3c3ae87ff092e23bc1f740c78282006439483ad0182030e1e9940e80df000400c894701ba020444e87eb0b3e03045128a0b00de1c244bf813d28da0d2c4c98a2106560f84b2d40818e5e47443848a2480df00a401280190282251c1cd8359135900a606e8551004a01bc06085cf01ba167c05280710186031c066817f00523f0470793bb0e7900a60d080df00e200a42fc913b1fbe06bc0dc90811f02075408a803b10f24c943b985070f5a020489a40cd80e201b441a40c7804a01bc06085cf01ba167c00c8001014a01c403681dd0b22289450587090e5e227442180c702fe04f46f0924f12fd031e89485df10be4a8485c849b0abe15ea061c1a101be01cc038806d005244b476f90ab02fe17e47ed912f035e06e40ee907d1efa045443c80070ee644ac3d6808189f616a40c5406f80e601c403780810a2a145c89785f9215502060398071225a148485785f9227501be03980710c0617dc85585212161009600c80c30e121cbc45287a900e201bc03680811d1601cc81b80a520460604301803d004a40ea061c07100de01b40408e8b00e640dc06e8001014a018c3ea80db2046227445286030bf2210c3d4859f207640f40c08a25142a03cc28a858b007a04c4244901d087615da040c45b0186031c1f18001019a00643948141014a036c45287a9030204b401e80810ee649f41318361075a003c121824b12be1a6c52240db8002) (q (ReplayFast.packedGroup 6 0x1d52002c1b900ee19c4002866f01be25946e7458f917e059a251c5cd14b106e625181b90b9a1c04002859f1e5a22ec3378978894719c433581b9000a167c4b341b9837223bc2c784a29143305c34e8d828b1f53f44b685cf0b1e28c445094fb0d3a2ed2450d4fb18a9128e47781b929fa1d6c47e88a1094525ce5b9869d1651128e2518dbe92db2fe434e8d6091fb2f3c34e8cf091df06e4a7e8a70837323f44b9866f1a9e34e40dc866f000a1d6c4b691d11136229c477880d0186350a4b9c00511fa35246cf8db923a2227442195551af906e647e89730cde06e4130897997ba1a7468f41b98cde34b40dc8b6892e7001447e8b971b3e522463f8261117722ec608496d9a1e19bc67348fd8ce200143358d550e0e34bc47e85cf12da163c624496d800a19c4335897915bd23f633880050cd634bc5b594891892098447e49678d3234824b2c6951af9257e35092ec81bf008c35a80de92bb1a643498d8492971a645ba4947917e0a32492c31d1dc51f6634a8b1281871f6406148bd8d3a35aa45dc69d1af922be2b885c491431c1c982830526cd21ce15183e1177d20b62e3873c8edf0c8c36b475b879a0fc4ac342b1864a008c36b8fb70a5a0ac221ac023073e0c9436886d7086a14b4084855103f6039c17f95b28d5319bc6e9467f89ba162233ac22d1335187e37a85bc8af71acc36745558e0215a437d45238a9a1554073438f88aa486a1abc95d18b90cfe200840301cd0ad619e82b482a7148c367414b82a6052a186c33d27960ad61868e8c8563155c073426b8cc6198429a9630844317f43674217864e23120c9c0e702cf155c36b406d842e1622002c61f000a059c036899d23a2226c425899704da0d5c383899d0e4a24cc35086bf23ae0f844a5833d12be54b499f88a107961ce41104005800a059c135898d0c3e0e3c1368725248a226c1588193067e1a8454482b5277e153c46d89c714ad0cfe922889b1096474c4c687070e4a475ca9383e114ae252c2e385bd0b7e47bc99f963c856309b42e987710d42198c29a82b48327491444d898d0e4a064c54486610cc64efc37a91ef2872295a0c9d2451136212c8e9870700461a8435e86bf23ae549c45e83e114ae155c4a5819301cd09ae0b3861f04da0cfc13582b10d420d5e1ab82b48563491445287a90e0e475c1f0857b0cea0ac45b28671171519d656c8671160515ee3b885d323ae0f8492288a50f52226c8e98707068e1c9449995270b5a15ec15886750ce21d6c5b346758eb62e422bdc57b0ce21d6c56d457b8eb62c22135c82d132a22ec09a899307c21c2c8e8826b05610d5e2a786ce867f059c392826d12661ca42d390911afd0ad613687252c65059e0b394fd00da1c941368933299d059e0b3861f000a53f415a859f067e1c1c1ab8cfb17962b2411685b3289d0d5e53a945a867f33fc5698d091a2a2f4c5af86a9045a4f848f842b582ce187c002859f0ede260c67f41678c3e53f413682b50aa2585403687251266008c1ab83e10af60cfc0b392448af70f842a888bd0ba6167c457888b162e251c6d243578cfe1c1c13687251266491445287a90ede167c1ab857b12ca0ac45be457b8af625e41588b8a8af72c0c53d813f12e50d5e392826d0cfe1dbc2cf9245114a1ea438384b312660d5c4b282b117021a4c5c24357a48a226c425889d10861c1c13686410ab650fc4b6896706ae04f44938675124a0cac198832f289e15ec439952d009a1d740b0843b0b3125b6a1f896d14fd1dbe13682b50aa2585401188bd0ba61dc4356c6a12d0d19fe30f86ad067f12cc2cf833f23a222943d4870b094619fc57f8b89026a4c144c9818512fe513a33fca8712e5128e58b8da50f1a2e7219fcb0729f6365a15ac6bd094a198a002c26d0e4a008c1cf83250cfe5a8415a8053000a0cfc55095ad04a90016029839f04da1c942518005067e095230fc26d0e4a008c35d92850ede103420586610cc6187c29a84a92af6039a4cecc430ce231b24cbcc4d0ce23212036c39b00d92636681867119c522ee6df86711a8120b658b867115c50ac609a962103020cac15846ad8e4a09b445d438f99d619c468a423b8d5a08ea19fc031067e0e3c41683929307345456989671a1125fe118822d05be15924bcc13d12e71cbca279187113a18c4371940492cf156c09e870b23a222744218967289d25b68e8889d108618b490d49678c6215ea477c5d70e16474c42593e70c8623ba0a5c14b006d258619e840529360e5c2f6933f02ee0f2c018935492bf0cf41cb933f268d252e39285590dea1be4afe8397090e05842cc40c58e4a0bcc17a80c491770cf445d9658928f53ec64248bba67e0e5a416c3f902ed0ac60b0952c8477560c5e7406da402092413083cf0e060cf4011872504da0e4c416806d11760ac4afe4005866a001411d811907250d061a08784869b156c09f834d0af108ee11d967892770f44b1d49358236055a495c32d25892476350822705ed245e3598fb6921324246514911864a237a484c693194d240e2e6920c91bf080400543fb9d1a0e5a03bc8df0b4201da0e1c3f7079a1c8c93b83fb038626e246fc8df079a240a47ec69b17bd237e46f890307a223f446f8adc92071e0c03b48fd8d362a3a46fc0770b9a1c0446f8f2d110123e635a86ce91e321542d748df80ee173446f870119ce) (ReplayFast.packedGroup 6 0x1c044e148afa2f6460425a918c8c270f4430947e7866a32fc1378afa8f971174aaa83531b5d05464e394fd0b5a271c18e81508c2724bca814151938e090c007815107b60b5c21186d68c23467478984b9232d120e02f84828c1715dc0e5456388c2117c572437382d64e948a74209970633da097c12f0fe605ac8a7837304120ba49b587cb0eba184c2b1879485930b2450b45658e5e4c1444e83050f76535416b4225844a126214ec24d053911ae00b881b08d50a8658b8ac307ca2b32112c2a1044912c6258956c884311d431f42dd85ba159219ac42129fa0cd21bbc3df01620dda1eec31d07b627d43eb8243128d066e0cd88ae83330f44019801d109e184414f819901cd0e361d68810866b0cd42108d7f2aa2008c185950b06c60aa41c68345081206641e5435b8e12242219acd7f0dfe56dc19a433b84a6092c3a543398dee0ce419d860b0c710cd660f842107ba15446bf86d72d0e4c4429c80e32b92167c1ad91e7064a115410286050b8e0cd21adc42107ba15446bf86d72d0e4c4429b859f0dfe1f9c22a835a93a70c9414982911e060bfc36843dd8842167c1ee49ad8bd222fa4d1c27b0da50f7601188331346173c6bf86ff24d24fec22a82270e7a0f744d68c1e9347268c4e3d1a11afd0fe6421921b17f90cd619a8bfd0aba156c1fc8db2937f26fc5e18693178926fe34b869b19ad007e19c801e9347448c2108d7f00464fec113926908aa20cca908001134651e45a48b532ce62d2a4d1c4211afe5484a448bfc8f931b449bc86d70a1610da210c4210f9226fc4e284210f92268c4dfc00112cb0f6c4fa8243063a1f5c4df82d692131c2c3868cc890cf1a7434a8c188f9325942d684210f9231243358c47138e219c3c147c992ca1f24afd820e8f93271c52d89650842000448489d308421f246a549d3800201dcaa089d30cd62da4196962115b9271e4e28965884219c4337896518fe57ec338866f18fe296c33789c692cb19bc338842113ae57ec6e7866f0ce257ec4b249d79346108452d866f0ce2000466a8b970e1a0cb4b108b109347108433789a293970f7c4e549d38d263522477c8ef059d273609f914693970b5c058960c938f06cc34b8bb6938b27145ea869517c1271634b869d1a4510862d687010842270e2e68f2c937f4c64146490d921a4f1478a84c11e4126deae88f01097e45fa4cec0ff19f910862d68d7f24d24fec21089a90d7e1ddc12580232c1e49a423c80010e524fec4d486bd26fa1afc2e687012a16001424c8f1f075a163c06781992b660f2c3669333002218122c7c0230b1d18962e6928a884310844ce8d7e884335fc2d6926908f2583c9fd8023106600044db83cd26fa26a435e86bf0eee0f0c21083f507e6189426c81090dad26769fd8227049626724dbccb70d3a2f1a4d8c13f000526b64d686e3066926b692292e7224526a636882750d9e4cac331499da8f2448a4cbc3d1125e0b3c16986ed200e33f24c1c109118923f6386832d233122ee37f863711f9000645d8000928f52ac14648bb881a1c8c01187e5856212542c7c58f01cd16deb3387890d8e13ea08ec11d02ad102e02c805d03a10e4e30a9377088654921c6d6c101cd0ac620586c325d909a634e8d5c804f4fec002d50b049a00da000c00129fa00140008551260e5a1c9b380230b6e542c18582b1006609a41c6824b004e1e7472593110e7614e446d8604871b00140009367064e1544b438023061600cc2db930704d23b843f384550b3e1bfc1ad879d0d6e0bbc140827502e61f941c681eb002207cc1c9812a86b756dc1ad47e7aad618fa1c9d27b02b109a6193830b0e4a4fec3f1826d05020e4c073414b8b8e052a000c001291600142d685cd00da0004afd8557016a0c744339432800316b400295fb00021b5c36782b1064e09a421ac5cd01c614e4a3b42698b9a01b4b0780232a1600dc36b8327260e039c4cb8268885710ac302414b8bd21812036c01d08f201b445d4001800a16b4b0780230aae153ca85960b0296126432d8037133a20940008269044e18dc4a384d101ce05cc19f81990256540409696170da21a843f3847f086a513c6454435886a19bca27877118de175c63b4435a89e10d24a3c0052bf616b42ab854f04d2089cb07899d104a00140a589a30cde10d4a27898307f204d45704269aa16583c011960b006e196c24c863b0f3a1bbc19f83fb011609a47f38173128d09a619f812b072e066413480e693470fe46c2869d18310fee08c811b07f50006a85960f0046582c01b865b0a9e155c2e686390c7e00043778119067e58624cec6152c2110d65d5869d187d01b6b0786ff004618e437a86ef00d90de61bc848c872705cc1c943f98d2a1a5c114435b86b6307a158cfb7086a0c041fc82b0932f0a040b9833f2c110d6e19a835b22462ff42ad813f164e1a5c5c64027804e289a1adc35b113a491460f499589ba4f4a4c6c60b112e18e21adc8430afe2ff2138c7250d7e09c43304335a48a22744fe8bfc8297542c011839b066a092c8f3863b06b618640a5962693072c8434e8b6092ff2cac34e8b7491fb160437d4417aaae105a477ccfd05a510861f084212a0e475a45dc0230c7e18ec23c8896916b266c34b92f283731bfc0118897116a18e206fd6412c9e142c3b340058372037c00294fd1afd1036391840d0bda)))) (q (q (ReplayFast.packedGroup 6 0x17ead3805e8b871a6458a456f832e172c2b784f90b851f2607294748af719143219120891f00fc24744d59aaa356c3358584852f44a49288296896325b4147c6990d362f92124c88112f1049e09382491b4509be149826f051d120612589c086bf27ec8cf424988ba11846c0412788be11846b3405f874a017c1af92010492049c07183371156480412495e7126a485c2d98157049615442bd923909610fe62e394a086cb1f8460d435f8b3e017a081c6f509aa126202fc05f06be040c08286d6824f0cdcaf389352009017e0938365066e579c9008249049622ac1d287030b42055c2d9805f023612b490b9005078a0f24af7926303ca1cf411085c70bfa1a1c86182db07f212021eac19f20090e961ea83a50e063e4419287c90e791f8634e8d8686bf420c045805106bd1f6e46c90428f1b16ac795450b8f1a3a7a21bc98713223ff2217c6d1086e142c217478da0d6130c82d40df81be23ca1d3c3a71db50a1614283d50f051db66b88d8f0bae35e23a5cc0718411b7e34e8d248c9b193432286472305193688a8643223d12066938d1d0bae346a1d3d115097a4462142c3d5050a0e9cad683a525760d7a02fc05f09010a161ea83a7050a2a8493743a78b4e0e9c8fb83a113a518a610188348bab193456240df9402037a2d9c0330042055a2d6c2bf2a99166e01e803b0005166648685d4871f0e3c2cc84c709823bea2cccf05098645ea2cbcdbd1b8e175c6eb4565936e15921fcc7e107f24fbc78045659e0a463425e9180892338c484692d287f34f0c25a8efa871f463478084c522ed0d9638e9560845f15a411784450b850d7617f87528677026c04b894905a50ce64b183232d7a039a165c56129d908266808208849f1a64676422f8ad2563c8ae41ef8d2e1a54548414794ea16cc564412f849e259205dc4b91e0901261658049025e02ec65f8ac5199647443c6889d16a2210c0a381ef194e555465941ef849626f40f7414781760124a8a8cd68177012405d8147180a1a746b740bb825e02ec1258049059608bc3b684550c7d08be1258335045e2bea0a3c12f0176092c0a8835b00920ce4683800f025a25941ed824b028e15945c64339859601240978151066a0d6c39580bb04960ce444e8843071e50da19ccd93001e04b43f340bb80920b2c19c95110b5a012419c87db066a04bc0a8835b0e56226c42582cb113a0ce4a73816b23b2156c2cb85210ba6210c8f884b3114a1ea405d94d6825f012416581b3025e32fca7d8ac4825f1ca416585a7009206cc19a870d0e5622743f58bef044e04bc39483ad0c7e4fec2a895f72abe4c1c139412f80920b2c19c812f03660cd4386872b113a1fac4458da12aee2c4a19cc729059653f42d342f186ca0d74599426f85e209ca024c2cb00921ca434283350e62229c40686290dad094e34a8ae683df0ce40f7423b9a8e0f2a05dc7290d0a05ac93d81f904de060c0bd803d20d659142dc404985961ca42d39537066a1cac44e8843059601246488ab9192602ec0a89365184502ee19a804919260b2c648855b1932500c1958ab92a6e1cac44e884323e22d144d080bb0d260cec64b41ef84a61d2a05dc04919262ae4a9b83350e56227442182cb192247c45a28729075a38ecadb40498596012405d8729066a05441d68e3b034219048038685231a166cb609269053a1f8c05b84d309c252a47cd91811e0a12448c44049aa6e0cd4395889d059653f402481ef23ce11541fc869519dd07bea7e823a809354dc19a872b113a1fac44d82cb0e520eb40248e3b0c1a16640f78ac928022a8a2cdc729075a0cd436f81ef0b351b7e566869b151907be0b5904d02f2291c0f78123138e0f2a127ca5b028f093c0a388c08b3356dc2cc464d8d2e2a2a2cdcbcd0d36340a165c59f059516665658c3522da2d62165d5b1059501263ea8c3b159e0124682437398da1a6462842cb921252b448488eb05960d6c19a872b113a1fac1b985990d2a166c3268697175119364278ac68b370b2c1ad83350e5622743f5890911d616642cd86971565166e47582cb06b60cd43958729075a229c406841b218a0c1428f88db0c06204425791c9115d16660d989470d3a26a21b9c90906e65392024d47900924f3a1b9c59905960d6c19a872b11361ca447583ad06e62424b0784ad230225fc2498697164d1666165835b066a1cac44d8373121253621b9cb6d10961fcc5ae8a83173e2e340b584930b3616641b985d30dbe0f841f2864d174a1a843ab49c782f205ec01880e1055126fe34a8aea93532bb44278b76845f08bc137419980560662062c2f1018901ce2e58072818f0f440634309861220ca2c2c0771a9d06f60de858502b1253608b894c8fa73bfc3e942c1812e0b024a9c7192d39213e38696548a930c142a444918a0e1242003c1d9000d19f6a9d884e859756c405d412f99ae1a6c5e2404980921fcc1968953025d02ee0a88729075a0cd405d815905963fdc97994fd0d2e266a165c5ad017705441658729075a0cd405d89bf27f649a423989a9082e1afc8c487770cfa45124dfc0bb0596271c4df93cf0d26535c34b922c938f054416594c5017705441658729075a0cd40d98731138e22749fd960b0fd6089c05d894717de3e6c5a880a31965271e19a94df0e61251ea898b2c8597054439483ad066a0c7416586d69213) (ReplayFast.packedGroup 6 0x3bfc2d9843281130c941ce83a9011228044a7944104060ffc112874887ff2804a1d8b3f0a9e0ff43ab85fb2ced080eb2086a12a820f5c39583ff07c2080a1ffc89d0fd6003c3fc83ff09ca1a4c3c182a319be2e94b2b8dac84070c94b3b81fb040602d42db801d0dda5152044c0890d920fdc1928eff044a4aba369d6950b4d1b2604486c90bee5342364c3f70ead1aa6630923b19750e761d48325073a135601183352cca1b5c9b386d10aae153c35086b30d72039c0fd86c90e52135433886a88d93475c1f092ae873b0e74363ca012c9e155c2a7860307e659da1cec3a90d8e0e747db46c780520222329c13d06fd088631382208c17019c4a645558b9e182a21ac0cf132d0fee069843487370d141fd41c38386304a0efc1a103bd0b0607e82c081133edc1d4839b0d42003caa0872b113a1fac2aa83ff218e02242eb81268aab286434c849f0d362eb44278b2287370c949b383a9001e55042e3872b113a210c3f593db049212c44f7857f07aa12c4230839a89cb003c52443ff962e2e74642916d19b50e6e3298554865317249ed43178272599435a831706521b3c45c83ff0ea64e1437984e524290c1e15196e509ea0c1c00e802100321a5c37b839b1f4d1a5e0748b4109f51a36380890287730ee4341465b8d362fca329d2ef113a1fac258869d16e63154b2b8cae8aab2fe45da8b292cae2f0a26fcbb50d3a315223ccb4301463172210c8d126361b5a1d4d3fb00bd0d4e3918bd080bf57ec02f42b582fe40a202fc42106a6017c20682b10e46233c202896129360ad42b5827b0dad0d4e02f84210e460d4c37f96e705c6185c23c84730cb61bec2aa8499054e0ea2210c4210f3a0d4c2e686ff1e5a307a210ca5b0f3a101c412835308420d7c31d863f0e56226c42588a3105611e444b84df045f172411744df938a1a3432984de8d1b219c34a869d180a570c605422f833a08ba329c69717ce511c5f644df9b0a35dcae18d6e86a7296c26f41bb8afe0d4c0dd81df14f918a600d88be89bf1e74007840717fa448c2a584df0d2e51322dbc3d7086607ec2ff82031c8d16ce0fd88d48a9704fc8a594590e55137ea058b2c844b07ec314405f844a017c31f863b2bee59f419283630dae18644d3805509be11f202fc2250c7e4fecb3e832506c61084a85827300bd14ae5488135175913d6b72805b070d047e2c0811e893f1a6434d8bc089032f0c34e8cae880f1e7419a43dd8b8e16fa10ec6b32d0d049e0938c0281bb037410e43db961a13ac57743038a5a14ac3ab42a5880e0a9418143cf8e9a1d3c0a6426585460994031439b925e067a17cc6c90d8e039a164c0590591092e068831305f223ba093c69b1179007e9e98334801f003c1e78337003e0e6c392826d29ba492c08c8784803f007c7c88833001d017e27a828c801f092c007805f2ade003e007824b024d032e065808a80bf531c02f4127866e22ac2409200814b049c05243a98b6e11143c4435d9ed63f22125d5a704960e6c1ee42fd84e60bf41ae43a5893e1b3a1aac69516390996377966284c3000c72c817f1ea9092e1d4800f13820ea4007824b0f3a362a121c68b0d1a188c27d4151a2025a4c3aa400f874a054413080490486099419b800f1f4e06d41c3426582a20e941308049003e0f6c12182650d6a0c743694307adca015c1c3426582a2090c007415182a2092c132815104960e94112c79d00910546112835502a21acc183883300be120e392826d12651126193829686ab23ac39485a7044a0d54af387290e06112424195b70b65112634295a72d0e55b42d98ee0881f0bbc34543e984ea1b421eaca2911410d6e34d8b2286ab0894900430f8f5a063a112c8eb074a0e6c024801f1f220204419819b001e04b41ad82250e5d066e1409664825f0884043411d8d361a645f6401f823a007c097819a852f572459f419b803e0e94187804900be0ea40cd8221a972525a0cdc049010f52e46ea401fab4e04741d28221003e1f8c043401f866e0f3c22480e501c622042998539081e00c41ea801e810f0f3c3c18087001e194c02f828126cd02261f48d74810f017c1d489c1074a017c1aa86530442047419b83cf1f22550409686b907861a1c15387d70d420a5c182828d010e022449a82ef078a57bc0cd83e123ae28a42a5465985020632329c05f0752169a14bd5410e5e22743dd82970e5e229c4068a290d321a6c12f95a317810a5e9828cf116b653e45e7425f8d321a6c5e44221879e1c0c110873c844b2274421829709610476381811d200e23ca08ec11d29fa23ca08ec3371f221c0c486886d04860c7412f800f2632015c14686591e3e194c112811c90db0e941e78337121a1afc1e1886d0092017c1d4877727f62a02486c3cf11e6090c18e800f0da70b5c21186d291e7017c1d483a510da1f8246cc0e105522362436c6b32d0e017c35996ab290a57b2309cd571a4a13ac6a2454b9b924bc46d2430f866e0e9412182a31dc60c3c309440f8eee0f0a1eac86d07a90f0e1e188d9081d009621b802502fe152a46cc3c303d60f22457ca3926a61a22445c5390be1220607287c929ed1f163e292868fcf4234b5186ce8c231f9c308405f879e017a3f9d0830506059a3f3c7e71e1212fc8c847e7898a12dc785435995ae0d6456e44f580aa478c27a47e384961e723f0c0491b15)) (q (ReplayFast.packedGroup 6 0x50d45ec86ff2b6e2d949fd92691a3652fc05180271a52003c62189711361009e9fd926900c22784b07834304ae1acc35e8d8d1a3634f430a86ff2a16009c24c822f0df634dc38e84eb1a7e0cd47d4425784ae5aac0e882570c3a34e43d088e484af003c62182571a7e0cd4268942f1a7254a495e8c9e89a334f411393fb09a1095e69e825709a31a4c69c425789a235049dc8ce30e3a003c6218615017a54a43308bd9193e095c196921d0fea1fac5f78227045a4fec69c44d1a7aa01da065c01b019511e639692ef0e1235520b6c11102d90f762cd807e847b11e45de421786860f2a0e8c1d1013a1b5c36793070a664ae431c863b25f6018411e85c70b76085c302423d935a0f7411e857083a307444ca838683a30e1c3ce823d070e185c9e9879d0a4e4bec3ef81d122ba067444c4387a93a5a5ca3941d1813a185c0e884d10ad5074629393d30bd24bea0e6c1d1039a046cb45409b8a9a0e1a039c00f0759016610a85cf07a63d943c4802100ba0164205807303fe07e404d8777074b54c4974409b81361cf41d282ef0fa10e9634383a48ed71dac25b84c51d851e2610a800f04a91e167d386f701d11dfe28985051129194625a86508a4303d494b82ab01f1004e3cc881d0b22148400980b283cf07940f3942a8ed7432c25f8ec08ecf23640cf94208e9f12bc25680d31e211d36323910a86831bc41a047498b9a181238ac0310df3007412a46c9a22a148488d467d85661d2a33ac0010ff1188e7f98fed096a3fba1a6ca7915ce2b941a68aa68a031c8c20687e4881f153cb5f80e68727148c1c3426d8e4a49a41368392870f0bbc36742399b4e04fc5d04071867a0c7457c878b1f4e0a8c0578403081e188c0ca8071047202c41c3445188a214021a0c6f50df20d02338c461189d19ae23d85988cb70cf43c5461f8ab61c5437243fb8a9e0fec36a430d8e46101418645fb81c2038c3654583823255a218fc31f07e5135626a87ce8a9708748c987290fba169a295cf830c963e8a27bd19d0c9644921e1c2a307851356153867c843b003c10e4337866e0a8c7d38697125e00cc0cf42298e1a24ac044421d8d32022426a821d0ce219ac19a822909ee17ea10ec4d5043a1a64044866b066a089ca3c89171961135634c84d5043a022411392bd0092127c295810d196114ae0448227291e22743f583d1069e1e0c32d44d589aa087434c8089044e1a4c95e8cb289ab245c10e86990112089c95e8089044e32c424f948f0d1a227432d8666843b135402486990a5619ac3388c57043a30fa295c69909aa012404484f7184e1c34396889d10d202241138c570c12089431a94fd187e1184627959f1385135634c8089044e1a4c0d984d50cd6523c30482250d1a313c44e88690c6a11843ee8c3e89ef468c10e96ab0d6609d4af644e58b1201749cd815485834e04726425f854623ba044c00f0752097c11a8c55058208d41d4825f00022dcc044854b0e02173427b4089846a0ea412f80891b0600045b9854b0f060f442c142c1846a0ea412f8b7318aa32bc4278ae8811302241d4825f046a33c45b9852b195e0004977889d0f7635aca1f8d610e02173427b82c117d613941d4813515d1152e2a58d608a5752ec5744235801e14ac34a83a90c3e0b0411a86c88c3f097c1d492471b7635fc5cc943f07a21e0c6d042358a56000434a869d0c3e097c1d482c112e62ed497788a50f5222743f587bb0e0e286409a92c1260a0614b59834f035a0f9c01f87c50469187e12f8089075234441608bce8a57003c30f80890752097c024869d0a560c1c5da8bc3109e2862295c0890752097c29580488c3f1a74044861f124a012230fc25f075225cc2588bb5287e300a2c1c73f0d9114ae183897286af00042a5425f801e0d5c2e68701075213dc12f83570b060ea418386c884bf0d5c2e687010752097c27bcf2d1afd097e1ab86990b060004044869b09ee0c1c112825f25de229c406889d0fd61eec295834f035a26ec20d823101da02a41f3877e89ef0c1c1ad4357801e1a641ab84f713aa1a4ca448d6486af1a642c183a90cea0d5c19e84050f161b2227bc69316ed0b0619e83872dca3e9c3c58ee3058200740f5819f2d5e2d042f284f70c3d1b261a983d4829b1c8c20686b5220e053233ac6990b0600041d4870725de1a6c44e87eb10860cf433a86c9124a12c42bec13f069e18cc2be46c9924a089233ac08916aa2c8c3c58ee307c20c143b5414d856205343a8465b968e04fc6554583811201242c180230cd619c434c82290bf608744198d268bf736242db8d20845319c43358049001e17ec10e95f32346338464d8c3f05460c14a7f82288bf7003c6798c5719623484a7e968704521a8411682f68b6f1ad4b4345838112012449286990b6e160c87988330cb5160e044800f00921a6c24f822514522fb419680810b062fa42b08be68b6f097c24f83e52d9516ce05184eb1f51158e18b833489cb43ac0d644d5801e245c62b43ff8d3a2f0a1cecae915ee117456e43598ac60d62044d69501120e7c0009679075205641ce92b31fed0e760449679073a0e7c00083ff02b243ec33a8ff687ff02241ce967904490e761cf83f10ecd089634d8699175902261d4832509aa0c94044822514020f5cb2796410aae153c35f80e707ea080a112c0891f6e1acc1d48d7e8407) (q (ReplayFast.packedGroup 6 0xbee02d85bb016a43bc7139006846f00247ec811102261652029c2fb223203bc0048fd90086014c88a84db23de445c2838513014e1e1c41f854480a744640048fd90086145411b91130a1a12d40294237846e0bee88c80091fb2010c0038edb05f6143c232444589a647ba17dd11908ce3b6a0fdc64d2239055e079929e818b031414840b7ada24ca43bf405782b2055c02e92008013111417d80092226161c22196268013021417d84450b76002402b8edb016e144c0fd4467898e4472222c5bb0012015c76d911505f6014488c83a70a2a02dc8898587016e444c0798009000e16ec29e96271ef6111443f91170ef6141c25542fb8b3e00243c440b78012001c17d96d12652225202bd62d0b3e1e22004ce2700123dec2dd8057200e02da004d0a9001206840d7907b08ce58dc81944678c064c2c88c8edb01d6001c3be8773208221fc88b84b323de0e9a004c009046e444a004c00901de03ac2339118801306842dd846b09c60024b169119222a12cc28a866088d706840038edb26760212233c4e31db5119643f80eb26050e5676d800701050bee2dd850d267a3dea157c6cf084e4dd429c91f726210a6621d881f2542204c41e820ba01e43a4141910d01ea19420fdd1ef222d0706a998b00837f131488e4175897e4472064c75b02f5001e0038085a232014630190a8800f001c2ff90a8800f16ec02890a9000e0324102400780a2001c8af90a903c640cc0038edb02fe0212064c051000e42a42538e270b7642a402881fb1c8d014600390a9037e0704028408581923f6200ac58b0521001e854808503c205d40039033002a444c76d817f1fb2161c0f28e2722c24c8c0ac4175a15200548e49112810b00548898007206642a42dd8e2709c23b6c0bf8fd9072a389c2dd90a9002a444c10580072066138476d817f1fb202142c381750f11021621283ec80a3389c39e4007802a444c10582371db60214003853b074e42a47bd81e302ee00ac145817b0b7644740008051222e086c326866302be354a11bd1c921510216259800721523dec10581e302ee00ac145817b0b7644740008051222e086c32686630b4a027a028c50700a1001e85496371fb23dec99f907b0346078c0bb810f002a444c269808523de446c003911684370bd429993708417005488990a923920a42029c0ef25fa029a028c03b2649005600a80478982447200acf7b0a1a011c00a805100a6082c04e9117087a119c00785750056006c4bb815b027a3f62105cedb0a1a03bc854828b20560a62029c0151db63dec40d86c280a3005476d910d1ef615c42868781106220f4443940d11260aac15790e9223e442410a87fd05f60aa488b867b1cb900567bd850d008e082c00d801d00a601448748fd9223a18c411b821b221a50340228781002a40b210dc21b0bb108de88e86310a1a011c85485bb2b660a2c23287c71032403c11b846e88cb1434077883d0a81086e28680472152121c21d821b08d2193440a87ff103a446c441859108c7508c819420ba23a16ec045820b1ef60a0c874850d08c62064807843b0bb1118e286804701de1e0415e80a88517146428b911f0ffe446a133c511117d08de00a813d046d082e29d86d6809b44742dd80b70556099c14190a7009a43a4884846308ca082c3ac4267a21a0a2c29082c504cd013614190a721d244240268631041611aa14dc543273a20ea0f8d11500d614542dd81f12d26000433b85531196444414d91088cef445488f864d0cee297a3dfd10d214e4422270c4e100aa235c14195b28f13003c0ac46c38ef621e2330c50d25fa470a2ecc4db222916ee8548101020e0a422cad07b267e40ca2b8d2cb10f103360cb80cc8ad7003c63043658e3a169a178c2f115ae2d8c09a8c40860f236c28f88c526e204aa16bc59511962d5a11cc55d027e46e204fc3070ad6003c644823917420d942ec8da707a250dc18e824708aa0b5c04f92370dc6451a183cd870ae20d94123856b1b0e0d9418385ba8573546c0d687bd0f7e489c40582b9069d15ae6c385bb2d8a37446c391490ad51766b628dd08b771a546ec459b87ee0c841eb964f2c8214b41f995dd01fe24a2169c29f05a515f637f96068ae31a646e8456b8d3a306a27dc533257213ec31c8035004221da27ac5872bf1134626886d689bb2abc34c8aa689a3137431f4499812644da0fec5d903fa039a15cc2b9083510be2eb802685c7452427a82e284231fac4218210845f210c3f5857c804f08bc217802719c60fdc4f084992cee5904b2783bf021220d224cc91b1a7210bc013836319c50c0e1e683f72cca1b5c3688433102e0c0c361898286c70fdc1928fb70dae542c1b1966505521f4a217c02719c6246c69c89e1064a59f436b82270932327c5f787f1114e0f3421783ab239a34fa24cc0270eb6338a167c2470751009e013856a84230d2c37194b0804f009c6a086b512360b3c69c4027923634e40138d3b04221a843518d3d059f2a4c5ec869d1a35084616782f7193e009c46e891b1a72084469f95fb00022d94396889d0fd60d3c09a8ad884230b3c17b8210859f009c46e822709324eb418284d107a20b3c151856b9a7a1a5468d44d185722f6224cc3e5193e089c48d8d39298e0ea469f40df8756037a12bc925123a2402117c00f1885009e0138d3904ae1acca1740278c2a) (ReplayFast.packedGroup 6 0x180c2fc85ff0dae10ac08395fb11b608140f3931081af016441a83a91191033606693fb00b20c7402f8d8a819b033406b863f0dae478c14940d7885217fc7b240d181ae036436540cd8da21bfcadb816727f6033410285ed03ca50a43aa40cd80b257ec14b85fb040901661bd80590dae17f402c86d12dce1b5c2ab86170c724d9c8d186ff0e7a0744347822307620ecc1db80cd0df6034407694c70fae1cccad940ed8aae0bbcb3287270c0607d48f6838b07060a42068c05910410336081844680b30744b738fa10d6e22fcb558fa10d6e185c31c93990f3a018422a868f057e0164b738283059209d411382230d9a1ad43508305001e115c06685a50b3e26340ac800701d2263c4cd89070ee249142e9889d07f2210c0dd80d104d103a60018ff71d123fc43a68fee81a31dc4b3985d72409033635b86170c724e642b286b50f3a016411386170c72189c06687290b4225c417880031fee113c74440cd8f3a185c31c806104465b9c37f85a72c1e1e0c2c0858710b20d0c1db812b02e6047a064c3f5255d03163268ab0817f0cfca8040b7842a029a059c7390dda0f22055c7390df5029e1d282a8810b04dc09a8c2881071abc3b582cd1ed901fe98c81cc80d7185c074823f04a25ba427c803680a7090c3e4893a80a3101419e825c809f1bd431b8588809b53ec6d24035806a008412a404b8e3a49a49fd87350dd601849d040478a461dba021c5cb019900f63ad854a802b3c0c17f83e88027173c044400981a20bd4b6e40078012011c76d80430026445c00384d709a6446405b91128013013c88c8015001217dc88d40158096444c02381bf1db500260048fd9008e3b6c01e80070106009c00991170a3a00540259113087a00247ec80471db600f400387730eea203c409846909de189c2eb807715c5005602791190086013425480210096444c00991170b76389c28480151ef5013e00991170096444c0238edb000e02da026c04b2226011c76d80430026445c0038529016e4462025c043088612a429a911b26564464a9195b5008e3b6c8548013222e001c713804f00964cfc933834120f617142d5911d098e2b6a025c0430a6a446c99591190a221904819804b008e3b6c079911f0026445c04a910923f20b9c96b88630d55012e0218535223640cc0ee80471db603cc88f80650026445c04a804b0ee64b2c3d68f9522220ef4970907a8097011c76d80f300123f6401e800700f9011e0289119008642a4009800709b6472498c911305b6011c56a4043809642a402181e3001216eca11802b024a048c0648306809742a40218013222e00247ec80070342012c76d803d009e048483d85f90c06446c88c83a703b216ac0799604809742a402181e3002616ec713817b267e05dc1a0907b003a022c2d2847f2152004c88b80070bf2446c88e85ab00022c32021d115215240cc021859108c9010e026804b00123f6481981110026445c88a843f0a3601ac854809500a659ac03f879b105e4adc44484f10b5219ec334911b0b5641ec04281a103623dec02180a701da02ac3ae910d0556081c14a95312211021685481e1096639940cf407f8026445c88a90330096014c21f851b094200247ec8111000e16ec059816f2da6446c83d91110132154c0fd405380123f640888013222e10fc28d80070b76207c411882f240e13c4059816f2da6446c83d91110132154c1de91f8809b40cc88a8013222e00247ec80071db600f4029807f009a59aa03fcedb02ea4452029d033222a1644334911a809b208c41392070ef60a24af0404ba066021400991172152141c2828f7b2226016c07d8593034241ec02580f323923b6a025c53b00123f64854800723923b6c1d3803d280e01fa00ac0b521ba5702009d0a90c06004c889809d000e16ec88c804d1db6019407996d10ee61eb4027804b222a14bc225801501ce062446281d303ca446c83d91110a2e2bcc17682e51f56447a00ac5bb000e027488c804d0096445429795ff00a640cc00991131db65b4496580e122323b6c07980650b76005488881db05220a2c2ef8ea52211014e0f1817b018a4dc2025c0070026444c0268edb2da24b2c079806500963dec0299033284604840f1801d20f6024405f81d908c902fe28a809d0b764a9c16c80e70a66447c24c82e10f7d014e02780070026444c0268edb2da21dcc3cc80b308c9013e0048fd9021e0444231404d80963dec0099113013a16ec027808b0966136c88a911d087614540268299046e127432685330022014c8888799017e443407a82df2cde0aac96a92db20f606840eb829a817f027400385bb04361ffc81980b32235014e21d88151072082a026c5bb00963dec027808b09b6445428a8013222610ec035911d096602740048fd9016a164c0d0907b0122044c02680bf03b2075488d81f12065012e0048fd9009641ec0d1860300a5012e009911300123f640038121206604442fc911b00963bc488a86c9016616443d18827217212dc88e404b824240cc2fc911b03ba00247ec811100ce023c00991130096001c2dd911901de0bec28b91150a5e47bc46284b309b60b64932839485f712d428a80b30b221e8c41390b8802700247ec800705f63dec222911500a2446402980ef034642a483d91c91db60e9c1ee8773024240cc00984658bf2446a090c1212845))))) (q (q (q (ReplayFast.packedGroup 6 0x96c13990aa817f3dc405f8f6c81932a740758f71017f16447aa406d92fa0704873902f0b22436a02fc04f00761bbc01585a10dfe1bdc246805b0c32589c30a83eb00b2545c3948055019a189c87081c91d8a017686a84bf15fa107c33c402b809e006c02c86ff0c720df42d0800f00ba153c2ab802b00be58bca1595b702b210242c780e711a6404202fc04f298e50dc37f804f0c7e49a431c86ef0e6a00ec007805d05021b4402c85fb02f600ac2d0837d0fce1ca402a80cd0c4e4c0402f95b702b225f43b5815905e2000c2278e7c80bf0154027803b24d21f9c02c863906fa00ac31f86ef0e6a003c02e82810da2153caee82270c0e1684350926d00be033403690cd08ba2712036caa915922bfc17b8abe8057013c31c86ef24da50dc027863f24d218e437787350076003c02e82810da2153c2d086070fce089c02a8059298e00ac35095dd00be01b405f81c101922fbc19687190fd21e54104856105ee2c3a064cac509d62b0205fc0bf0d2a332c3298cbe817f2fbc19687e90fde211c05f82090f2a53b4a5887131b5102fe17b8c1e80db06cc2758c7d186e311405f8c2a80bf017c0368c2718ba30cc61f80bf87ca1842036c06d1956194c656406d97de0cb43f487ef108e01b417b871304121e52036cd7326ca35a202fcac715e22a9c17b8abc8057013c31f86390dde1cd402f802b00ba155c14086d1003650ac204883480bf013c31f92690c721bbc39a800f00ba0a0436885fd0b42186c30c86f700aa033402c903f049a0014a6381b9013203440a889eb12fa245447484eb11ed0176027803b0c72003c2d0805906fa49a43f3863f044e015400d80cd0dae49ec2cc82c902b20bc4013843715aa30fc1bf8d18809f015401d8059009e017402f861300da49a431c85990c3212b2036c059009e033400d805d24f6017c06a800f0c0a173439d803b08aa4864aa380bf0d2a316c0368d66817f06cc6d5806d939a0cac52d876680bf0164007805d0d9e1b5c03680cd003649ec02786050b9a263c0ac803b00aa017caec406dabc6545c27d405fa02240342638e7c80bb1bfcadb804f001e016402e80bf01aa017c09a953e80bf00ec02e855701b203a42e6806d016a583c9d580590076013c30980cd001e015402f865d0ed5017e066801b009e008c00780032d2a3f1c7e780c914b6017a074c03b0b4d017602a8059070e01740668ec480bb036402c8387009e003c01d801b019a017486f80e92c1e4eac86a84bf1a8a10bc6ad40e982b2263c7e6405d80b20e1c06690bf01b2008c02e40d980b20e1c06690e100aa03640668eca81b3016402780bf001e015400d80cd01b204b44be90e72bf607a406a9077026a5b7a06cd5fb019a3f44027800f0076108c59e92690882434c3f38d250972436a06acba3172613ac5bc405d801e0174064c501075902fe1ed8b1c809f0ea4123804f0036016402e949b0091017601d86d2809f015402c83350752089c007803b00360334afd80d501925504027812d041a01740aa84ad02321974076872b21b622743f590d3138a0d3c25c8b2518e5013e06a80c92a82013c02c800f01d203bcafd83a9297e089c19a872b113a1fac05f80d881df1bfc31240e981aa0324aa083a9044e003c02c83350e56175444e87eb17de448a064c04f2d2a032206cc33501da000c1a7823c819318540519269009e00ec066847d005e0c947db925f0d7e1af42ab80c901cd035601d826d009e016402a8fb724be0e7c22480d10bf6103a05fcbfd027a448a027d5fb0752016405b800f00360334024804f00ba05641a881550b9a00ac2b6811b0c0a1e44224854f017d013e02c8049007609b4afd805900920ea405b8055066a006c06680d50c0a153c2ab804f12fa07a406c404f807657ec02c83350752033400d80d50c0a14ec342804f0e6218e44518455100607bc4e28b0509922c6206cc35f017d035637f873b0b9a063414080d51fed035e196861e814757a431d40558076006c06687f30c7618fc30c805523c61d2423e405f971e1d2c051876c8077006c06685510b4a49ec9b3859f2d0e12cc02c8627001e542c3ee94fd02b2029c46880d500063f1c047956505020a1c13d83ad0c32185495c805f1dc203bc1858501021e035c075803b15fa113c3b9900b20223f5c70a8fe081af3a04738867d1ce9035600780591169006e02c950b02225a1c9b394fd0a720bd4053801b0d9649a414e847101b203540f681f3042d006e0889367060a5a1c17a85392d8203342cf800f00b2558c18485ed106a163c2d28099003600ac017809702b6035c30781c704ea089c14088d301d2447206cc0fb01b217c2088c1110bee1b3c29c86d700b21684157804b05024c44b0685ed0c5104462fb86d7064e1b3c02c81110bda035c16486d70d9e14e42f688bf063a497c02c95630dfe56dc467804901dd0446a8586d7063a029c367853911164c440f681f327f649a413a941513b20f2a081c557106903eeaca9343093503b697796011139033630186d7019a01642d68601020e4c1c07695fb01ea231405f40f58c061b5c19288da81db180c36b80cd00b216b4a40832501da1f82077c02312d624e45358a070b6628fa076c60301da17fc2fc86d7020e1b3c02c86ff0856115c9ba91f70bf60fb2076c0cd0dde1cd430194ee819b016437f93fb019a) (ReplayFast.packedGroup 6 0x1a6c4b4416f82aa24dc048808f10aa024404a95bd145d0556828816f14d205544b49149149e1a64502416fa0a205ba0aad05102a906764a1869d1349066609e945683131a644fb41779f4e0a8c1a283c7081200aa0bac699139105ce00188ec816702cc2d282850b420244047817312f62384ac88919074248a44d541738b4a0a1437e816d02e6581c48241738b4a0a140b681732b22231a0b9c5a5050a05b40b988490fe255dcac883a1121505ce09e8f9d0dfa4944511958d123d05b60b687bd244e21140b9813f284d05ce00d91f1130105b6048808f115a06ac0aec137003502ce0ae80b30d2629a2059c0b302aa25a20aec003149d02ce0b68937011e024c1eb868d143a0a8c0b9882d0e0602cc6fb8999033a057409f8dfa82e7281449b8091012a023c51e85f510ba1f044568999066e185c34c8a4e82db05b40b78a692b761ba4488808d0642528c151831e82df000c3498a4e82db25a42be869b149d059e09e8f9c80531f54048808f012600a40b38f5f1ef23df427f86431f0900a63ea81190122023c0498f671f1a13fc0144167811e19143238fa50d0e2ab208cc095011e20047bf40fd832e172c1ec808d01220254047809325161e4c3768e091c1637cc2988119216603f407f86d482ab1a745024151940a1a5434c8a6900b2293a0a5c69919dd048609081fc82630f34937860324bd04ae3b28904824b1a2c530868e82470c74477412183ee002a08fc03b1bfa1cf208cc3f3078902165398085169204f459741138d3235a202bc11b035e015a020c04105b9044618996c2821f1b74084c0010e59040e000873081f7284c18e86d70bfa1bf479640ef88ee0342076c69300f9017e359805e80b35b9c02c40eb8bda0f3a074c72312c103661ef833881ab0cf4035845281a3000c03e40cd825a1a4205fc00125dd01f612489e700fa339c09883211dc62be405f86ed2c9e0326803899c817f04342cd878a81070a8c37695f500d901f603e8ca30b0a003c6238257041d01f6a63833d1a9a083c439807c8103255ca33407d800216141e887f90d4201f467380812b821ba43d0820e81030f442c287f90d421c1c39688a7101a104c1828b3f04be083a03ec32107e2304c4dc943b255e0a7c084854f1189012e52d82472122012a037c52d033101b61e883c280bf1c74a43894080b70f4418982d280b301ac17140558a1605fc80a84c32005013ea06818f0349012e52d831d09a2272a008c5e7250a171c2f7804b002258747e18102805314ac7d640118bce526c7e185e7000600a42d083c10b4a1ac4a1584910c06004403b81010cd500a6025804f03ca003c0148fc30d820c0441a858b02020e32025c00f0102179c2e3804b00dd013e00780810bce171c3aa804b8de25b3201dc98f043a4aca01cc147166100ae17c826280371374001c003019a006c9b385512c3a00ac9fd861524d2134c01c86f104ea199201cc0cd0006171c00d855126ce18142f2814b2c3622fa00dc0030b8e006c0e885bd0bca17a4b0d88bf1041001631f86390c320012015c0030b8e033402c86050bca4c4200dc569088d00561f9833f0091000e01d804f0096168402794c7009e000c31d802b0076005403e86ff00b2545c051806d08fa10e402d80390e52015400d80cd0c4e003c32e8083017e19cc438881d00be12fc73e8e81111a39b202fc48700be34ac652816b175d02fe3238fc08107009c25f8e7d1ce6191c068407d8076013c001863b009601f400ad4c7002901f601d80cd00aa01f402d8039004e12fc04186471d7101f601c807d0926020e01d804f00961bfc00780c880fb00ec37f800f2b6e0bc202fcae10d2a2b5202dc0390006028c02c802b2a2e013c02a803b0036033437f804b00b61684036897d00be020c05f807d2389020e24989bf163101f62c8906880db48640bc815f0e3e0de202fc97d04a62c1202ec2f109e6124c55540398072013c01d804b0fce033486d4039809e00ec01c804b8b42012a01cc03b0fce017c001863b0dfe196402794c70006028c00d80cd0e76181486e85570a9e1bfc01d804f00aa1f9c02d85a1088e00e4015921900be1ccc37d832b001e008c31d80592a2e1ca431381792b6e0ebc1da82f1163e07d483980e705b23b0c1138a9d056a020c02e834d09d229f202fc0cd2179016e015803b001e197201cc03b0fce03347e540038056013c01d85a12432000ca6381788007017c015804f0b421bfc37b803b0dde123402d86192c4e18541f5861b0e52015400d80cd00b201b401c80031f9601f47408e6d0b22034432386431ce6035474240d19b8236c42758d6c80fb189c491403980b2033400d8055009e186c30a802b0c6e00ec1f586ef0c321684b1386ff0dee123401c805b00be01b4394862700fa034415a8ec281a3189c02c80cd003600ec02a804f0e52186c30a802b0c6e16841f586192c4e1bfc37b86ef091a00e402d805f00da01f406884bf089e0982068c05f00b2033400d803b00aa013c30d8615005616841f586192c4e01b406886470c863ae476680d585fe531c13940d1809e003c2d086ff0c2a0326adb84f280fb070405f807d1d86124c58c8b0b09d62baa05fcadb15c213ac56a407d819202fc068807d124640a2068c92321b101f604a851d0b220774852929500fa0b643b987790f3221840b6867306c2)) (q (ReplayFast.packedGroup 6 0x24a014c029001e018401b869d0079018611380fd016d00de00a87eb00a624fc5f78349021e250a014c7bb2b620054007805300c21a6c06183a9044e1fac01b80290faa1c245f78109033900a63dd800f2b6200dc030869b01864fec014926881871d9449340b38e1628d2030c76511fd005600780c3002a1eec01bc93f0d3604acafd89888033007c048809500862604ade8984802b005442b87eb0122025406180d5006e089c1a78349025a1b8c00c80610d3a16bc4fb406181220254066403781aa030c029801510ae1fac1d480890ba2492401b8061016500de1e9801f011a00640cb856f029e05241a18c01006d03560618053002a00a41d480b781aa018634d869912a100a622a83470fd6007c0468227043201841a7834917de04b4195811901aa11cc0ce8029297e17441e98691039e13541de81248053014c000847508e61c0400f8095011e02dc7d48f9b23de46ac01483811175046602987eb06921b845f788690d3618d4000894281ab256c34e89f8819b16bc4ac40c392120052059c091012a16bc51b40a785c6089c1a4832b00b2114a00ac01513e6005401e80950122215c2fa87bb003e023c4fb800f12ea22b402189128127010c4fb403d807a03f44f980950122215c2fa808f044e003c3f587bb049a25d44fb88ad069e0334489403d93f21a6c4a84015914e20340298699007a024c00a83a90d3a256a00ac0950122215c2fa87eb0f76005404782270d3a2564007893f17de22b44a180c311fd024e04a809110ae00f42fa80a3044e024a051c01f00a60ea40448043146d024e3f587bb003e024c00780a317de05d48a489b48147215c00f808d131201ac0b640938126003c00f808d01aa2622049c03d012a024442b85f50f76007c04788ad012628dc02189268127007c04680d4807b1fac00f8053011a28441d482270d3a2554007897b17de03544d5401f803e02cc349801f803e000c525401f80a60cd400f887d113e1cc200fc01f007a1f540b98053002a10440248725066a025404780930dfe18549fd8271067a028c22891511f520b143bb40a38c2a028c93493fb0dfe014c00a841100921c9419a808d012a024c19e879124ea230c1208417042a454201ec0950126511434a8a08803f000c00f87d502a2227443d8053002a104402480950126292c306840512be1a0200fc053002a1044ad48048802b0554029803d003e005402980a7248a2952053c053003e029c4da870d002a05542b1872c814f014c00a80bf0002007c0aa816714a9007e053815500a6497c7db82cf01fa05bc19a8001003e245c8f091e52b961f549f6811882df055492f8053059e03f47db8095011e024c9808f8d0ffa3ea207ec3a900a5030604880950b5e26ca053c0a70eb60552053c15501fa1bfcac680c100a6023c04982cf24be542c0b78189014e4c6c7c64189802a014c0aa8325122e5994ad7416f9f6e497c02982cf0dfe0cd4203801f0c2e245c9f688af2b961f54014811881fb014c0aa854b0182005403e89b50e1a03f419a866f122e1f520b3c76124fe1f52060c1550eb600540aa80530a9603048e689b481fb1cb402940c180a6023437f879f0752563467e82cf1f6e0c2c01980b701820cd205bc095011e024c7d490b31f1900560aa889d016e05bc00783290f76059c029808d0122025404780931312284445689270b96065c9458df30f2603f43768e0b1c1214c42b7965b28320054162888e82e71a544fc416f913a003c0b782270fd61d6c029854b136a2fbc4c4416f90ae014c01e80530122025451b85f51422464c04440b7801e014c3ad82cf016e030630b95fb0dfe4a2c048808f012603040b7945f02e604942da8f6082e705bc3438fb682df014cafd80c10752185cb5586890faa4fb49e9811924be0adc9a940b780a605bc0b980b7075105d6048808f121622b44d5417380a60cd404a809322a105bea2f841682db024404a897b0bea26120b3c03d00a505560018175139d054602983350e61014e029816702a2003c49f415182ce014c466816700a605540a88091011e04d40d287bd244e45b4a63894282cf059c34d817282cf059c0aa81510122023c09a869b034a1ef4913916d298e000c4da4167801e05540a8816d0b4225ea0aac15500a623fc34e891280a705442d08091012a059c3de87b9244e48cc02985f50b5e1584506405382a2014c007816f02aa24844c28a0f027e48ec1e889b307461b620b3c00f02de0554048808f02ce24844c288ad141d059e0aa8091011e06a400789051232059c463405380a6055449e816f1486024404a808f035d014e0d5848502de014c51b816f0311014e0a880530dfa024404a808f03621a641e8873d0b9a28442ae88f0836302440478855012202542fa83d102a21bf439e85cd13e506ae029815102de06ac0dc8003036106e60488095147616c451541b1812202543498a370bea168450841ab82a20554048808f10ba1f0400181b10d2606ac2d0800f256506c652580b38d3227fa029c15500a624c43498003124d014e059885b0362014a059c16f02aa248404880950b62247a029c155121602cc487816f116e519c15186a100a506c60aa815102de248437e8091012a0cf479685cd1226114c48c9235124d06be47885611469068e34c89b482df0f44a48815182de28f40018a4f02a2) (q (ReplayFast.packedGroup 6 0x7e15183d300560b5457c831b048a007c3c2809d02ed007e15183d300560b541228af90636026400f402b87a6025c05780b102ee007e0ca81910055004e00f801300b20144158840d0026125400185cf001e0f7c06c833b029a1b142bb80e701d6102c528839b02b5016624a85cf0022044435a83750ea2090c2f683bd05ae07fc59f83d3028101460018058803f007c03180510006087400784de80a3022400f8003081a0044009840500a21d4a031c089003e00440098063081a10143a9800300a30cf4009800f0e2a00d4028819f0ae6487c055951e80c7018c0018089044e51e410e8cc7287e2d3a031c01f000612c2023c1390669007e00f88cf003e0ac40098495081a0c8c0c9401f8022004c03181108027007c03780030026011c00787230dce56dc10e84de808f003c38d8013008e000c641404781ba004e00f806f000602943918013008e51e424040478e4602940099479093d004e00f86ef0d6a1a24b318003014a043c39187210e0a1b9c11380130e7a139c008872f113a210c42b80d7008e0dac2e983b12709035e397889b045a1a6424f862b023a2f9c1658be8814b000c00f86b52d0e1c6c0088721003e1bbc35a86892bfe1c8cb3187d7023236d404f810f00ee029423d8493224e486c8d68649108253b465a80d682331c6c6de86991ae1035e66c80d71b79007e391801f0223002c024401f8e36007a087c0030e36043c6d1811100de5b1a088c71b0e42043c04f80111b361c8c6608d95001e319c6d1860905961fa45ff410f801e1c8c38286e70e5e22743f58111197631840878bee82231c8c10e85cf0dce4774258410f844e12c400991dd0111011e6ba87cb008d0376007871b17761c6c00786ef286a320c4ea806f8dde1eca01ec0dd05f900a67c3803d055a3e3a005c00b059e0d8c005c06f0b9e41b41ec800b019e038c2f6944b10bd002e03783f70402173c83688df001617ac014406f821e0c94037410f821e003c0088111102e067c38a80888223043c008800f022210c4a9a86f3077e2adc90a82a7033e1be40444111821e0fdc1e68011001e022438a828104ee01bc152819f040617aca4f410fac9e0c84b20811107ee1f4c9c6806f10a5002e0058eff09b104260f295aa81fb1b443a981530ea103562bd84f6819b000c1278cfa8187125407388350da20bcc3a94015802a1d8a060c0150c1502fe00a92788177005441b40b7802a404a00bc015002d02ce00a875c814f00543c740a3802a1d7a038c0151151010600a9296804f009c020813b00e208b4492869e80e3003c3e1402781461a6c03887010082004c39e80b3113a474401340a380e21a6c05b4071801e1f0c000800f0d36029c05f889d0146199c09e82f113ba01c45eb40a78c4e01dc69a813d24ad0106053822700821e0c34d85cd0e02000405b862700ee11e4059889c816f1734380800f1e5a2eaa059c667026a0f4c7968b208083029c113862700ee000400780b3008211e444e869b175655645eb40418556401c18e847b1c8638cc71d87f304ee37b40208e2c8167029c1138001001e0bc431380770e5211e444e866718821a6424440a7844e120c00780a3113a040a051c9d50d261a6c3338be1027a0f443c18d30812b45ec05d9180812713f422f86708123522c2fb86fd25a61b341e8818c811f1c6c39a92850d7617dc4d1826a811b010c0238003011a0e145378dc6811b010c023800300ee1694458406f877e4e32023c047011a01bc167808d0752003c622808d0dfe089cafd808f03863282047c563257901be023925f008e3edc023808d00de1b34181406faaa21e7c50096412c9e0ff403788c0811b0c5c3ad854b1aea1a546e2406b801e314a023c0470712000c02c85b7009101661a98d7e808f013c02c83d12a3a0a7c467833d080a4bb4a4c86c12bde011a02cc2650091013e0018076808701646e6804f044e010a027c0591b9a013c686800f18fa51e43ad8cd280870ea40218dc8809f003c63e80591b9a2c3c109872f113a229445387bb0fd61ea4406806b172a45b409a8133260a060420a944f03b60b7c11383ef046a1fec3d792b7009d01ae03595fb1b9101ae035869b2122303a035c0591b9a003c5878c7d29f6367202ccb0f1b6e01646ce800f18fa531c6068cd280c30eac09840599b6e2c3c0078c7d298e334c20e95b11729014e09e821080871a646bd403d9f0e152415990f08077263c000803a806f1b8c42840298eae058c302401f800604ba00ccaef06aa2bbc2e1861715de1a74a1a8a9e802b014c00a889d0206006400a889d00a647444d74019802a22748e68052802b003c0148015003e014c00c814d017e02cc0844019803e00641138029002a014c044804300c21cba00cc01f00521fac01e801912de269405381a280331fac01b803d00d6007c014805317de006410e89890c2e0164b078696803300a442b801880d725ec5f789aa80c3215c02986db0e1a030201ec029002a1fac00f8053029a02fc08491cb133d00de01e8037012a024442b85f50aea00a43f5801f02da05345f789b2807b004401bc03700521eec00f808d0122023c01e804300d6018434c8989115a249a030c091011e25d44568912807b025404888570bea15d400a87eb00a605b45218bef017e26ca01bc0950122215c2fa8029003e014c04480a30d32) (ReplayFast.packedGroup 6 0x16602c83d528de120402cc909007f004c005807700de002c03b803f001601dca37805880ef01dc0468ac328de2b32046c013011a229c4068097019a48c465d409780260234029889c80ef004c04b400b850a01dcb4a800a812f336c58b88fd1b49020e004873c8017152c005808d113a1fac04192b328b61aa2046d24513a1020e004960680f315a42e480890582139203bc2850a96137c142854b004e01e448b8c7f24ba2274421807680fb1174959857e80f30a142a5924680ef00241eb882d0032152c3468c552532318203ac009200d01ce19683e50fd901ae8a780558fee010e404841480330024adb80430032000c58440198d36010c02a80fb00310196230802680ab0194001806b00aa52246cc86991abd015600480550d3617340218f2d152d01560018b090087010c013859f00ee015403a8077001e01ca03bc05500860234013800f043a040c44e87bb00ee2ce42cf81df034e06b40c3808280ef0154021869b004e53ec2cf94fd17ed015602a80430b4a009a02aca6f00ed010e0048043138601f2021c0550732019403581350426025c021944f13264c14397884f2c42089c16f889d113622941978331046a1eec42587a90bc606140c0804500f201ec0ed81a5031e1ec43da9281251a028c9bd80a702e2122c1f785db27d5010e02180031a15025e032806b026a0874081889d114a1eec3f5869b0cce1ea40998227046208d40c2818100f606b40d380a903aa0c3c3be406b801e000c0358c748107010c0078c3704261cbc453880d082a0f84982946f057630ac9a58bb280fb015425985a680ef000c6e34075800653ec6cc406580062e4434c8b7080ab01f42d08077001e0564021808300ca364402987a5030206140b0807507463314196914708aa13147e8860300a90196021800f0b42056403e807701060264032807900f60e8c04b87a5100e21340c0816b02ca05a464a8cb9169a4d94a69914b0ab6210442486e1065e1f040d3818f0f621edc94080a310ca122c22c87692ca614742f080a707ce105204cc5a100fa01dc0c287a5298e025e03b87eb2476210c9b28cb8810712cc7e388db0c06020c73b91c9241637ac3114083896601d4847802d263d01f6a63800f18d62ce4615816b0b42317c0ef94cb23e101de09a813d16fd010e3ad800300ee01f4005821d0086333c5c88707065a5884584407d800601846e3806114dd01de007806118f60874039c00318e9013e1ad8b728093012404482b106a603a413b830c80930224023821d0092004c657804f07fd011e0238361043a003c61c832d16b61c34b108acc80b3003c61c40478096004c1b080490112011c027c6b500221e0c16382c307f6090a023c0890096003c01a80470c820d8402486b50b6e066c1f486cf0f9a0312025c361043a51bc5ce91cd113a1fac027806e808f0d84a3780490096011c086946f00b20f52037c00f190901660258361009251bc0238233128a004c2cf91ee808f008c1b0821d1ba6011c35a80fd2cca23e4377810b0a4e598c2ef84090bda1d5a025c2290095013e8b68b1680970d84a37800f043a321463f898b106500fe0078c2c8077061402987a48013002437e87010d09002636b96e121da1bfc37e87010e06002470d803f02b200ec6fc403f801200fc1438ddf0342002401f804b1c360a042598e0d00b2013c700806f1c0e01cc07985511c3101ce08a81d525f2195a037c7010e0651942598737023606d427a8df51c2618c49e38e170252154430240598e6e1ce46fc81cb02fe4cfc700404f8e6e1ce43808703267e160a025ce1b0dfa00640008325267100fe70880098dd21b9c0048e3b009622fc01f8641094a38d433294f504ea09f429685331c3e378c71c848f1c6d00fe00486fd009638ec01f8335117e144407284b3013e013c003827504fa387c6f185231c72055c442404f8c8e191471a85371c79012e37386ed03ca078c1c881f900dd00fe37495eb020e0e4a004c6e904f6020c03b827b01061ba437381f9007e002433284a50aed00fe13d808303f2041c37380c30dfa016404f827b010607e41438281096600fc2a8807d00e6012c6f086470c8a013c45f40739c3a191c3228e2100e63892025c0f3110a1dec41f804a80fb38ac32386451c8a3944039c2f50a6e1b2a025c2670a8d00fe259804b1bda00fc45f83150a46144472780f30b71016613d80830dfa10b4039836109660c1437f8701002600040818e2d114e203403e86031c9e016417482eb0832475c49640838dfa10b403981070dce1bb41b49163072d01f63748077abd615dc07180d3013501be39b86ff0e721bf4380870302b2047a004c6e90dce039400440599c76012c14394131bda49f401f87731cc1013e6f285371bdd012e71182811c75009e025804f004e000c02f818a809f012c05e802700be083a025c00300fa259c02c804b01be009a025c077009e01bc02c8003120201f43508693194e012c674404f809e01bc6ac800301d901dea63802680df01bc02c948b063a009c37e80c915f101be492805980060922025c3e5258e4282013c0d10276000c03e80770096009c2a5805901060922013c04b000601f401380ee80c70f4419e810d0546196c04f950528fe0f84387868329821d12025c49700961b7c5f1405980fa0146adb821c8057004c6d183852929)))) (q (q (ReplayFast.packedGroup 6 0x57c0004021a182000408085a5011623d401091770b4201c48bf80ab095901c6037918c80b3168400040338b460002004c001006600240078c69011a330c040841d15fd00ce01980378b4a0002019c001011a02040018033006e2bdc34d80fa806f00bc04680cd2976000c02c8cba806700bc0078711019a30a400d83e502d600dc91885db0bba202440287a70fee254c8e9818306e20db402d946700f60ccc1758070805b00b48f784a900421134905803300c50206000809b0102000ca638cba8137020401780cd0136029ca5d80030055029e0018af68137000c2b5409387460002040c081007e365a040c28f01021a6400094c71955020601780cd246220148e98080811b531c000408986ba13b404693d88033013400c408780ca451a03cc0930a0500c6018871504dd00ce8f784a900f200cc062407980f2021c044809b00ce02bc759409ba35e16ac849408980fa01dc0534087810e01f403b8f1a810f3cbc03391b280f302c406d80830185004601a8011230100ee09e803a809f18b4a184049ab6a5a8c8b4808322dd004603e917e800300040084035806a01e404d8f00806b0224782400b8092025a000c003000200d4005807507a20a8c02780cf0245013e49d86b71e0e0bbc1918af905462efc1a283d1078e031c06780ad2d36013c1a14019810e0062064c32d0e261952062c1e12d35030e85191c70b564702057cf270b563cba030c0af230900be030802e808b01141ce40bd9fee02f47f695b51fde01e404d8e771fe6041447a40bd80ee01bc7f996a31fdd00de01b90fe805f000c363802e81633ccc3c68eb6815f462c2d5908a811302248c640ab8b4e0d9439a40a9896614fa013c4cb004d028e2668026813f133c013409b8976009a046c4b9004d022625e80268107130c013407b80f6009a03ec4c7004d01e625f802680ef1304013406f896e009a033c4c5004d016e2498026803316fc00c40518b820062027c4f9003101362e580188097172400c40498b8e0062023c425021100ae0158da4802b019c00a40458c4e0d6201fc0090006000401a845b00120046001802e80170c74005809907a2092ca5b83b90dad002e18e8003086a0a8c00540018002004201ac001044100be00089c0802719b4013400b825e00060228089007e004c081889b23a6000c000800f008e00d4022802f00160b0403c87f3003201bc14080490da21a84027952707a9004e009800a808f025c2e6800a808b56c4005403f8b3e002a017c00b0eb6004e2cf80508017000c005803f005e004c57b807d011a0d5c53f40138026002ca7d870700fa00bc01f800f019a012c00592b3008e2e0465d80010206588c92c889d114e0f8419787bb0fd6203432d934b069e106c6d081870d2a01140d240138016004c01f804c805f00bc025831906ee01dcb27879f0a9a0f5c0418a0107e610cc090831100b501de3ad8050805f00fc0058013001e00bc9599245113a02241138076810f065c00c407d80ea012e00184b10096002c09e8a188097516c005c00f007e000c26f803f0006003c0258c390eb61f74005404b801e00fc00180990026012c6168c5500fa53f4013407d820622744218099001e00fc001807d0ad5013e093803f807e2424027403f809e00fc00780870d26027c34c809b1ac9027e0098112810f004c34c8099013e021c62e409f8d26021c0d9809b809e0f4419e865b07c2100c20086750d065302043c103113a1a6411794fb14f1018e2de8018809f0264007821d020622743f58627044a0224113834f0d32286409a804e805f23ec642401f88ba009a008c9c11b7a007c68980110eb633640548597013e1a345cd8da3229a2c5200fc01f1382025c01785cd1b4500be04380111bae028c1518099173602a400c8d81005e0434459947d0c7a018c11c8cd88023003c641809b002204ba052c137299a47c204dcb15173604d405285cd0136344c04b82b91829029605280a98b8e025c4e040a5962a00646d18b9b026a27040978925044e29941a740a387c20f9432d8cd8805f0f443f586951baa24943c1822728a2368a00fc00f1905004600f8a84801302940518011001216940138599015200bc0a140a98022029405180090b4a009c0548598814b02942d280cb002202a64198e30814b16940138009014600442fc80a521ae439425b90ce814b029486984bb2195029626084b521b5028e2d285a10123000c23d4011800600242d292850922028c36b400980121684007809902b100262fb92d30022024436685fd0c0616842d293a301f24c0400440118e3617dc3aa860326ea440405480ab0b42003c00888d3014900462d0800f003617dc96986cd0b4a00441a782270011004600885a100321fbc423912911c60292055c97d004602962fb92d30a5a58bc38d87550aae0292054c71b0bee1d54969852d2c5e169406581050149029e75685ab1e2d029620480e68147028c1439374814716942d0847b011f1664013400980221c6c04794c700120a3201ec0030296340a004c0090079027e00495ba813b0024292409b80124a2a04cc0092b6d025e0048f2c812b1c6432f408d808e2b0a03bca63289d01be013838f27560252028c00300170024028800a80b31a64655403f8012401c10e400b8016016401f8c970012128c023405980b2002c01f95b10091) (q (ReplayFast.packedGroup 6 0x4604880070055002e01b8059007e0234001800b19b6001465d8ac3027a0034387864100a61e9445987430ba602640ac818102c2331c3f3847b195e007c1f1400b811a00fc34c8027196d001e0069598800b01640028099006e000c23d80350c0605647e480590006026400589ee800b017402c8003006e00d423d809902b2002c046803f002a47bc003802f0022001480192db00fa39e2003c059006e000c23d80990016023401f800725b602e40568030800f016401b801523de0234001803508f602640ac801b007e006401880ad000e0124066802506ba2cd200ac059000600dc23d8019011d004602c8037000611ec04c8159011a00fc00a8039005e10da005c07500b2006c046803f0022002c6188c73014a2d0a005c00306e601640088003006e00d448086a1243621048e993c9001500e6a0d8c5c806b016403c403380ce3f4200cc0510dad005e0048b848027007cab3400d801a1a84013808d1202000c240400d801e004c00680158006018434c808080270034007873f0d5a004c15583e506c2190435080030da21f9c028804f01aa032c02381eb0132016423d842102b2022434d8b3a80270f9400686a1001e1b44182841310121fdc480801b176205ac1b6864b12a5003600680130c96191400a8609065a0d843878641002e1d041b38019112221342ce803c803300642ac803d00661584025805f20c65a4c8df4017801a0cb438780170fea22cc1b8803d006a16343a34035801a0054387832d0c125b543f483490c661b9401a4017801a005400b803580b2024200bc32d0e1e182400b88908033024400bc55b0079003600a8609065a1c3c1f280552bb6239c20a880711221634006401380da005c00a832d0d420064009809100ca0d1c4808039228d004e00a80190026182419686a30e1e190401e805b0c9e21ac4378891043e15642b0836f012a012c3a0805f237e02bc0374033807a156c0194019802a005c304832d0e1e1a8400c80338066024200cc03d0ab622443fa8095120200d200bc69b002b000c00a80410d3a01ea00ac00307ca010419686a50d4e1c3c03180690c920964322864b009a576c0219227105221d45f7923b045601ac9d88413100e1eec00b858d03ba045c06095e1016e00543d8879b0abe159c0c78797028a02840d4401787ca104c40593b10b1a07742e98bef0456045c2ac923b297655dc0bf8b8b0032159c05f80b3002e1a7415e80f71076206c23680a9014501ae0208043244e5462021c3e5008501361f2804c80c70f94196921d009b1fd43fb87eb1012538a020c6a10082000c480804c80831a84020832d0d42000c1f2890100d62a62020c0031202300a006c32d007a0f94387800d0c8a1952006c03d0e1e0f9434d8609065a1a84036864b00aa576c0068413100e20243f5889110520d2c2ac8063025a00f4a5d813d02fe24045fa8b270ba21b3c33f853b013d0036352803d07ca1a6c353806d00d20154aed88e703ba0104078841500e602ec40488290c960032036c3e50191018e001803d001e240400d8b03152a08b436883052751001e880800680bb02ac0034051850e001a027c27b000d00e6027813d006900b60018059006e11ec00380a7013200dc30180f50bfe17e401680390162023c13f9223020219944ec88c50c3a08ea024c0c507760272018c031009201dc0418f1280933c3c03391a480634654784807d232d00a6002857910921eac0c280290106400a014c00500fa0612013c00701261a6434d8bc1000e024c34986991966001c48086b9291614b418e8093001e189c39f83d1012e3b8c57c806d004e0cec12281c501fe0eec2aa80b4804f0f4415180971dc62be41e381b7133900363198037004d001e046803700a2000c003800f2d1205ec0bc803101c20c74408400780a2018c01b803f000e1d3c25780c500923be2003c059001e026405e803f00c600dc003800d00ba033a006c00f00b202640ac803f001a1f6c05680cc800f01640078099017a021401f890700c600dc01480070186026401f80ce80534c6400787d704f209f401482d11335033e8b580ad019a42f2061c4f300b6192cacb803c817b003c02c809902b200dc05e4063801e016404c8159006e00fc05e802f920e02141f280c3005e0574048405fa3de38c40314039814e1882017c02f0071000602f8000819b00bc8b140cb805e56aa063c02f054101b6017806c818b00bc3e440c3805e051a058c02f0a3d02be2138000815b00bcadc40ab8e660002053c71d0001026e0178d10807b00bc01e4091805e0332045c02f19e902060178c3280ff00bc679407b805e33c2038c02f159901be0178ad080c300bc61c4057805e343a027c02f175101360178bce806b00bc54640238c5e013a002c6d7000200142d082871cfe405400185a500ce11ec7ff4021809a025a00ec009170100460048b36800b00042d2803522ee008402c8011231a008c0338f01241600740028044806b0164048402180b2003c055802124f6173c718917f006a0f4c03f402180b202ac02b917700b200847f98011001e0174ada917e80af01640088003008901468fb8000804300042d08001001e51948fb84ad22fe003c8c6806f0cba45da008c0211e0200dc02891ef00210146000800f218201c4010817d037a16842fc805700c20142038d0c124ce) (ReplayFast.packedGroup 3 0x2dea006c0590019005602c8005003a00545b98a7f00260cb40468b4e802b01640ac92b3003a001c00a801715d22c4400087d8802f01640ac92b3003a11ec00289cd1f921b8c3018028802b01640038005008a007c55d803b005a00ca006c693002d002e0058015001a0004349808a802b1a64005400d800e1a6403f400b800e015c000809b0d2a01ea003c00d0016005402c8091007e001c0894015801a00dc00580050022003401b800b00ca182438b80031432001419689cd0dca157401085f2802304f41968086801b0164005803f00060234002800d002a303400840159b7e001c01e400d962e01c4063800d2b2d))) (q (ReplayFast.packedGroup 2 0x44002800b00e600141968007045a006c5f680131535006e1138925000e2572008c005000e374c66e80111635006602c8cbc802f01645fd401580b2367a006c0591b51002602c801508f600140ac800d001204fc03280232005003600a8007129600540058001011a00342f9803f000a04f434c8b4728ae) (q (ReplayFast.packedGroup 1 0x46bf807500110016002803f000e003400a800b011a0064acc86a112021a6c00b4005807e0234002800b000e00440098b1103323352009c011004e) (ReplayFast.packedGroup 0 0xdc0078003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35768 : (runProg 6 (evenMask 217) (s35768,get4 s35768 0) p35768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,Z7149,(R u1 Z3 1)⟩,⟨(R u112 Z800 112),(R Z4540 u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u93 Z1590 93),(R Z5277 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2495 112),(R Z6174 u16 16),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R Z164 u20 20),Z3818,Z7329,(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R Z4746 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1762,Z5404,Z1762,Z1762⟩,⟨(R Z2745 u61 61),Z6745,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4056,Z7546,(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z4868 u76 76) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1922 u102 102),(R Z5617 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4279 u107 107),(R (R Z7752 u28 28) u116 116),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1376,Z5015,Z1376,Z1376⟩,⟨(R u108 Z2164 108),(R Z5741 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3375,Z6968,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,Z7185,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4590 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5312,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z261,Z3861,Z7387,Z261⟩,⟨(R u93 Z1054 93),(R Z4784 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1791,Z5446,Z1791,Z1791⟩,⟨Z2825,Z6763,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4091,Z7598,(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),Z4925,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1995 7),(R Z5658 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6864,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,Z4320,Z7784,Z652⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5775,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3428,Z7016,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7242,(R u1 Z39 1)⟩,⟨Z899,Z4646,Z899,Z899⟩,⟨Z1680,Z5353,Z1680,Z1680⟩,⟨Z2613,Z6602,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3935,(R (R Z7448 u16 16) u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R Z4805 u76 76),Z1105,Z1105⟩,⟨Z1830,Z5471,Z1830,Z1830⟩,⟨(R u120 Z2859 120),(R Z6785 u16 16),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z460,Z4192,(R Z7645 u28 28),Z460⟩,⟨(R u121 Z1277 121),Z4950,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),(R Z5679 u107 107),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3231,Z6890,Z3231,Z3231⟩⟩,⟨⟨Z693,Z4364,(R Z7835 u116 116),Z693⟩,⟨(R u93 Z1494 93),(R Z5211 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2345 u125 125),(R Z5807 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,(R Z7069 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,Z7275,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4704,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1726,Z5376,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z6722,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4011 u76 76),(R (R Z7477 u16 16) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z4845 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z1859 108),(R Z5587 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2946 57),Z6812,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4235,Z7718,Z493⟩,⟨Z1341,(R Z4991 u102 102),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z5711 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R Z4480 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R Z2425 u48 48),Z5978,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3546,(R Z7105 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7155,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4551 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1595 93),Z5286,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2509 57),Z6246,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u84 Z186 84),Z3824,(R Z7356 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R Z4768 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1766,Z5410,Z1766,Z1766⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6749 u16 16),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4062,(R Z7568 u28 28),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z4877 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,(R Z5624 u107 107),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4291,(R (R Z7757 u28 28) u116 116),(R Z620 u29 29)⟩,⟨Z1386,Z5020,Z1386,Z1386⟩,⟨Z2187,(R Z5746 u102 102),Z2187,Z2187⟩,⟨Z3382,Z6975,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7195 u16 16),(R u65 Z27 65)⟩,⟨Z873,(R Z4604 u107 107),Z873,Z873⟩,⟨Z1644,Z5317,Z1644,Z1644⟩,⟨Z2564,Z6426,Z2564,Z2564⟩⟩,⟨⟨Z270,Z3866,(R (R Z7413 u16 16) u28 28),Z270⟩,⟨Z1072,(R Z4789 u76 76),Z1072,Z1072⟩,⟨(R Z1813 u107 107),Z5453,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2847 u56 56),Z6768,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4100,Z7606,(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),Z4931,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2010 71),(R Z5663 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z6871,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4330,Z7800,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u84 Z1435 84),Z5195,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,Z5782,Z2295,Z2295⟩,⟨Z3437,(R Z7025 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z4676,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),Z5358,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6654,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),(R Z7455 u16 16),(R u7 Z317 7)⟩,⟨Z1114,(R Z4828 u76 76),Z1114,Z1114⟩,⟨(R Z1839 u44 44),(R Z5476 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2866,(R Z6790 u16 16),Z2866,Z2866⟩⟩,⟨⟨Z473,Z4204,Z7661,Z473⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4956,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5693,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3254,Z6894,Z3254,Z3254⟩⟩,⟨⟨Z700,(R Z4427 u102 102),Z700,Z700⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5236 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2380 126),Z5827,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z7074 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R Z7281 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z4715,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1735,Z5381,Z1735,Z1735⟩,⟨Z2665,Z6726,Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4020 u76 76),(R Z7491 u28 28),Z334⟩,⟨(R u7 Z1146 7),(R (R Z4853 u76 76) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1873,Z5594,Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6818,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z500,Z4247,(R Z7733 u28 28),Z500⟩,⟨Z1359,Z4996,Z1359,Z1359⟩,⟨(R u121 Z2115 121),(R Z5716 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3327,(R Z6934 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),Z4494,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,(R Z5260 u102 102),Z1563,Z1563⟩,⟨(R u112 Z2431 112),Z6010,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3563,Z7122,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3621,(R Z7161 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4567,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨(R u57 Z2522 57),(R (R Z6310 u16 16) u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7371,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4773 u76 76) u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1771,Z5433,Z1771,Z1771⟩,⟨(R Z2771 u125 125),(R Z6754 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4074,(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨Z1210,(R Z4889 u76 76),Z1210,Z1210⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6853,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4296,Z7769,(R u93 Z628 93)⟩,⟨Z1390,Z5030,Z1390,Z1390⟩,⟨Z2207,(R Z5753 u107 107),Z2207,Z2207⟩,⟨Z3388,Z6986,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7209,(R u65 Z31 65)⟩,⟨Z884,(R Z4616 u107 107),Z884,Z884⟩,⟨(R Z1655 u128 128),Z5326,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩⟩,⟨⟨Z290,Z3881,(R Z7420 u16 16),Z290⟩,⟨(R u54 Z1080 54),(R Z4794 u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1817 u107 107),(R Z5459 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2851,Z6773,Z2851,Z2851⟩⟩,⟨⟨Z444,Z4107,(R Z7616 u116 116),Z444⟩,⟨(R u57 Z1245 57),Z4939,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2018 71),Z5668,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6876 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4338,(R Z7806 u116 116),Z680⟩,⟨(R u93 Z1475 93),(R Z5199 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2321 u61 61),(R Z5791 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,(R Z7043 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7259,(R u65 Z63 65)⟩,⟨Z909,Z4688,Z909,Z909⟩,⟨(R u65 Z1703 65),(R (R Z5364 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6686,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),(R Z3986 u76 76),(R Z7465 u16 16),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R Z4834 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1845,Z5484,Z1845,Z1845⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6799,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z485,(R Z4211 u102 102),(R Z7676 u116 116),Z485⟩,⟨Z1322,Z4962,Z1322,Z1322⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5698,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6899 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z704,Z4452,Z704,Z704⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5243,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2393 126),Z5855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R (R Z7080 u16 16) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R Z7299 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R Z4734 u76 76),Z961,Z961⟩,⟨Z1741,(R Z5386 u107 107),Z1741,Z1741⟩,⟨Z2680,Z6734,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),(R Z4030 u76 76),(R Z7512 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z4858 u76 76) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1894,(R Z5602 u102 102),Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z6826,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4264,(R (R Z7739 u28 28) u116 116),Z519⟩,⟨(R Z1364 u28 28),(R Z5004 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z5723 u102 102) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z6943 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),Z4510,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1580 93),(R Z5266 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2453 u107 107),Z6030,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3570,(R Z7131 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7173 u16 16),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4576,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5303,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6330 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7378,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z4778 u76 76),Z1046,Z1046⟩,⟨Z1782,Z5438,Z1782,Z1782⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6758,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4083,(R Z7592 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z4894 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R Z5653 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6858,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4307,Z7776,(R u93 Z637 93)⟩,⟨Z1421,Z5043,Z1421,Z1421⟩,⟨(R Z2213 u44 44),Z5762,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R Z6996 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7221,Z35⟩,⟨(R u84 Z891 84),Z4631,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,Z5346,Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6550 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,(R Z7438 u16 16),(R Z297 u102 102)⟩,⟨(R u54 Z1089 54),(R Z4800 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1822,Z5465,Z1822,Z1822⟩,⟨(R u120 Z2855 120),(R Z6780 u16 16),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z454,Z4116,Z7622,Z454⟩,⟨(R u121 Z1270 121),Z4944,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),(R Z5674 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z6886 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z689,Z4351,Z7818,Z689⟩,⟨(R u93 Z1484 93),Z5204,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2334,(R Z5802 u107 107),Z2334,Z2334⟩,⟨Z3451,(R Z7051 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7267,(R u65 Z67 65)⟩,⟨Z932,Z4695,Z932,Z932⟩,⟨Z1714,(R Z5369 u102 102),Z1714,Z1714⟩,⟨Z2657,(R Z6716 u16 16),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),(R Z4004 u76 76),(R Z7471 u16 16),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z4840 u76 76) u107 107),Z1129,Z1129⟩,⟨Z1851,Z5497,Z1851,Z1851⟩,⟨(R u57 Z2939 57),Z6807,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4223,Z7699,(R Z489 u76 76)⟩,⟨Z1337,(R Z4982 u107 107),Z1337,Z1337⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R Z4472 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),(R Z5249 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,Z5864,Z2415,Z2415⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z156,Z3800,Z7314,Z156⟩,⟨(R u84 Z999 84),(R (R Z4740 u76 76) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1758,Z5393,Z1758,Z1758⟩,⟨(R (R Z2692 u20 20) u56 56),Z6740,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4042 u76 76),(R Z7526 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z4863 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,Z5609,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4274,(R Z7745 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1370,(R Z5010 u102 102),Z1370,Z1370⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5730 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3357,Z6959,Z3357,Z3357⟩⟩,⟨⟨(R u112 Z788 112),(R Z4531 u102 102),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z6110 u16 16),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3579,Z7139,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7150 u116 116),(R u1 Z4 1)⟩,⟨(R u112 Z804 112),(R Z4546 u102 102),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u93 Z1591 93),(R Z5279 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z6194 u28 28),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩⟩,⟨⟨(R Z165 u20 20),Z3821,Z7337,(R Z165 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4747 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1763 u102 102),Z5406,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2757,(R Z6746 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4058,Z7552,(R u71 Z366 71)⟩,⟨Z1177,(R (R Z4870 u76 76) u107 107),Z1177,Z1177⟩,⟨Z1923,(R Z5619 u107 107),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4282,(R Z7753 u28 28),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1377,Z5016,Z1377,Z1377⟩,⟨(R u108 Z2173 108),(R Z5742 u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3376,(R Z6969 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7189 u16 16),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z4591 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5314,Z1638,Z1638⟩,⟨(R u121 Z2550 121),(R Z6394 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z267,Z3862,(R Z7390 u116 116),Z267⟩,⟨(R u93 Z1058 93),(R Z4786 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1794,Z5448,Z1794,Z1794⟩,⟨Z2836,(R Z6764 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),Z4092,Z7599,(R u65 Z427 65)⟩,⟨(R u120 Z1224 120),(R Z4926 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1996 7),(R Z5659 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),(R Z6867 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,Z4322,(R Z7785 u116 116),Z657⟩,⟨(R u84 Z1429 84),Z5052,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2282 108),Z5777,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3430,(R Z7020 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7248 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z4647,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1689 65),(R Z5354 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6622 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z3967,(R (R Z7450 u16 16) u28 28),(R u7 Z306 7)⟩,⟨Z1107,(R Z4807 u76 76),Z1107,Z1107⟩,⟨Z1831,Z5472,Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z6786 u16 16),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z461,Z4195,(R Z7646 u28 28),Z461⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4951,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2053 u56 56),Z5681,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6891 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z695,Z4366,Z7836,Z695⟩,⟨(R (R u93 Z1495 93) u125 125),Z5216,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5810 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3488,(R Z7070 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7276 u116 116),Z88⟩,⟨(R Z942 u20 20),Z4707,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1729,Z5377,Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6723,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4012 u76 76),(R Z7478 u16 16),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z4848 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z1862 108),(R Z5589 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2947 57),Z6813,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4236,Z7720,Z496⟩,⟨Z1352,Z4992,Z1352,Z1352⟩,⟨(R u57 Z2097 57),(R Z5712 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,(R Z6922 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),Z4482,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,Z5256,Z1559,Z1559⟩,⟨Z2427,(R Z5990 u28 28),Z2427,Z2427⟩,⟨Z3547,(R Z7108 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7156 u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z4554 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1597,Z5288,Z1597,Z1597⟩,⟨(R u57 Z2515 57),Z6270,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z189 u76 76),Z3825,(R Z7357 u28 28),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4769 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1767,Z5411,Z1767,Z1767⟩,⟨(R (R Z2767 u118 118) u125 125),Z6751,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4063,Z7572,(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4878 u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z1934 54),Z5626,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4292,(R Z7760 u28 28),Z621⟩,⟨Z1387,(R Z5023 u107 107),Z1387,Z1387⟩,⟨Z2200,(R Z5748 u102 102),Z2200,Z2200⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7196 u16 16),(R u65 Z28 65)⟩,⟨Z881,(R Z4607 u107 107),Z881,Z881⟩,⟨Z1646,Z5319,Z1646,Z1646⟩,⟨(R u54 Z2567 54),Z6430,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z272,Z3868,(R Z7416 u16 16),Z272⟩,⟨Z1076,(R (R Z4790 u76 76) u107 107),Z1076,Z1076⟩,⟨Z1814,(R Z5454 u102 102),Z1814,Z1814⟩,⟨(R Z2848 u56 56),Z6770,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z436,Z4102,Z7612,Z436⟩,⟨Z1235,Z4932,Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z5664,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6872 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4331,(R Z7801 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),Z5196,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z5784,Z2310,Z2310⟩,⟨Z3439,Z7026,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7252 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z4679,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1698 65),Z5359,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6662,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R Z3982 u76 76),(R Z7461 u16 16),(R u71 Z318 71)⟩,⟨Z1116,(R (R Z4829 u76 76) u107 107),Z1116,Z1116⟩,⟨Z1841,(R Z5477 u107 107),Z1841,Z1841⟩,⟨Z2877,(R (R Z6791 u16 16) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z476,Z4206,Z7667,Z476⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4957 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2061 112),Z5694,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3255,Z6895,Z3255,Z3255⟩⟩,⟨⟨Z701,(R Z4434 u107 107),Z701,Z701⟩,⟨(R (R u93 Z1499 93) u125 125),Z5237,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2384 126),Z5833,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R Z7075 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R Z7285 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z4716,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1736,(R Z5382 u107 107),Z1736,Z1736⟩,⟨Z2668,Z6728,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R Z4026 u76 76),Z7495,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z4854 u76 76) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1879,Z5597,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R Z6819 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z503,Z4248,(R Z7734 u28 28),Z503⟩,⟨Z1361,Z4997,Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R (R Z5719 u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,(R Z6938 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4498,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),(R Z5262 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u112 Z2435 112),Z6018,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3564,(R Z7128 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3627,Z7162,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4568,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5299,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6318 u16 16),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z7372,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4774 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1773,(R Z5434 u107 107),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6755,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4079 u102 102),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R Z4890 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6854 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z629,Z4298,Z7770,Z629⟩,⟨Z1391,Z5034,Z1391,Z1391⟩,⟨Z2209,(R Z5757 u107 107),Z2209,Z2209⟩,⟨Z3390,(R Z6993 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z4618 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1656 u128 128),(R Z5341 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u54 Z2579 54),(R Z6526 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z294,Z3882,(R Z7427 u16 16),Z294⟩,⟨Z1082,(R Z4795 u76 76),Z1082,Z1082⟩,⟨Z1818,(R Z5460 u102 102),Z1818,Z1818⟩,⟨(R u120 Z2852 120),Z6774,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z446,Z4108,Z7618,Z446⟩,⟨(R u57 Z1250 57),Z4940,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3107 108),(R Z6881 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z681,Z4339,Z7809,Z681⟩,⟨(R u93 Z1478 93),Z5200,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2323,(R Z5792 u107 107),Z2323,Z2323⟩,⟨Z3446,Z7045,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,Z7262,(R u65 Z64 65)⟩,⟨Z910,Z4690,Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5365 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),(R Z3988 u76 76),(R (R Z7466 u16 16) u116 116),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R Z4837 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z1846 108),Z5487,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6800,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z486,(R Z4212 u102 102),Z7677,Z486⟩,⟨Z1326,Z4965,Z1326,Z1326⟩,⟨(R u112 Z2074 112),Z5700,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6900,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4454,Z705,Z705⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5246,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨Z3506,(R Z7085 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3794,(R Z7300 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z4736 u76 76),Z969,Z969⟩,⟨Z1746,(R Z5389 u107 107),Z1746,Z1746⟩,⟨(R (R Z2688 u20 20) u56 56),Z6735,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4031 u76 76),Z7516,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z4859 u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1895,(R Z5603 u102 102),Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z531,Z4266,(R Z7741 u28 28),Z531⟩,⟨(R Z1365 u28 28),(R Z5006 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2131 u107 107),(R (R Z5724 u102 102) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,(R (R Z6944 u16 16) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R Z4515 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1581 93),(R Z5267 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6038,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3572,(R Z7132 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7178 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5305,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6342 u16 16) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7383,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u29 29),(R Z4779 u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1787,(R Z5443 u102 102),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6759,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4084,(R Z7594 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z4897 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),(R (R Z5654 u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),Z6860,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4308,Z7777,(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),Z5045,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2214 u44 44),Z5766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,(R (R Z6999 u28 28) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7222,(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z4635,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),Z5347,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6562 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3895 u76 76),(R (R Z7445 u16 16) u28 28),(R Z298 u102 102)⟩,⟨(R u54 Z1092 54),(R Z4801 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R u120 Z2856 120),(R Z6781 u16 16),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z455,Z4118,Z7624,Z455⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R Z5675 u107 107),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6887,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z690,Z4352,Z7824,Z690⟩,⟨(R u93 Z1485 93),Z5206,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2336,(R Z5803 u107 107),Z2336,Z2336⟩,⟨Z3452,(R Z7053 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7270 u116 116),(R u65 Z68 65)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨Z1717,(R Z5371 u102 102),Z1717,Z1717⟩,⟨Z2658,Z6718,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4006 u76 76) u102 102),(R (R Z7472 u16 16) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z4841 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z1853 108),Z5498,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4231,Z7712,(R Z490 u76 76)⟩,⟨Z1338,Z4985,Z1338,Z1338⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6911,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),Z4474,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5250,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨Z3522,Z7100,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3803,(R Z7322 u28 28),Z159⟩,⟨(R u84 Z1001 84),(R (R Z4742 u76 76) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1759 u102 102),Z5395,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2719,Z6741,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),(R Z4044 u76 76),(R (R Z7529 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z4864 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1919 u102 102),Z5611,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6840 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4275,(R (R Z7746 u28 28) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,(R Z5011 u102 102),Z1372,Z1372⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5731 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u112 Z794 112),(R Z4532 u102 102),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1586,Z5272,Z1586,Z1586⟩,⟨(R u112 Z2489 112),Z6122,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3608,Z7145,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7152,(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4547 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u93 Z1592 93),(R Z5281 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6210,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R Z166 u20 20),Z3822,Z7347,(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4749 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1764 u102 102),Z5407,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2758,Z6747,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4059,Z7554,(R u71 Z367 71)⟩,⟨Z1182,(R (R Z4872 u76 76) u107 107),Z1182,Z1182⟩,⟨Z1925,(R Z5620 u107 107),Z1925,Z1925⟩,⟨Z3018,(R (R Z6846 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4283,(R Z7754 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1378,Z5017,Z1378,Z1378⟩,⟨(R u108 Z2175 108),(R Z5743 u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3378,Z6970,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7192 u16 16) u28 28),(R u65 Z25 65)⟩,⟨Z859,(R Z4602 u107 107),Z859,Z859⟩,⟨Z1640,Z5315,Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6398,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z268,Z3863,(R Z7404 u16 16),Z268⟩,⟨(R u93 Z1064 93),(R Z4787 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1797,Z5449,Z1797,Z1797⟩,⟨Z2842,Z6766,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),Z4097,(R Z7603 u116 116),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4927,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1997 7),(R Z5661 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6868,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4327 u102 102),(R Z7789 u116 116),(R (R Z673 u16 16) u30 30)⟩,⟨(R u84 Z1431 84),Z5053,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z5778,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3433,Z7021,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R Z7249 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z4674,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1692 65),Z5355,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6634,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u76 76),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u7 Z315 7)⟩,⟨Z1108,(R Z4809 u76 76),Z1108,Z1108⟩,⟨Z1834,(R Z5473 u107 107),Z1834,Z1834⟩,⟨Z2862,(R Z6787 u16 16),Z2862,Z2862⟩⟩,⟨⟨Z462,Z4196,(R (R Z7650 u28 28) u116 116),Z462⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4953,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5685,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6892,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4422,(R Z7840 u116 116),Z696⟩,⟨(R (R u93 Z1496 93) u125 125),Z5218,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2347 u125 125),Z5824,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7071 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,Z7278,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4708,Z943,Z943⟩,⟨Z1730,Z5378,Z1730,Z1730⟩,⟨(R Z2663 u116 116),Z6724,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4014 u76 76) u107 107),(R (R Z7481 u16 16) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z4849 u76 76) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1867 u116 116),Z5590,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6815,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z497,Z4240,(R Z7721 u116 116),Z497⟩,⟨Z1355,(R Z4993 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2099 57),(R Z5713 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,Z6926,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z739 71),Z4490,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1560,(R Z5258 u102 102),Z1560,Z1560⟩,⟨(R u112 Z2429 112),Z6002,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3550,Z7112,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,Z7158,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4555 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1598,Z5290,Z1598,Z1598⟩,⟨(R u57 Z2518 57),(R Z6294 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z194,Z3830,Z7364,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4771 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1768,Z5413,Z1768,Z1768⟩,⟨(R (R Z2769 u118 118) u125 125),Z6752,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4064,(R Z7578 u28 28),Z386⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4881 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1937,Z5631,Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z6850,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z623 u29 29),Z4294,(R (R Z7761 u28 28) u116 116),(R Z623 u29 29)⟩,⟨Z1388,(R Z5025 u107 107),Z1388,Z1388⟩,⟨Z2202,(R Z5749 u102 102),Z2202,Z2202⟩,⟨Z3385,(R Z6980 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7199 u16 16),(R u65 Z29 65)⟩,⟨Z882,(R Z4614 u107 107),Z882,Z882⟩,⟨Z1649,Z5321,Z1649,Z1649⟩,⟨(R u54 Z2572 54),(R Z6442 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z285,Z3875,(R Z7417 u16 16),Z285⟩,⟨Z1077,(R Z4791 u76 76),Z1077,Z1077⟩,⟨(R Z1815 u107 107),(R (R Z5455 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2849 u56 56),Z6771,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z440,Z4103,Z7613,Z440⟩,⟨(R u57 Z1239 57),Z4933,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),Z5666,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6873,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4334 u107 107),Z7802,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1443 u76 76),(R Z5197 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5785,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z7036 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R Z7255 u28 28) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z4686,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z5362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z6666 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z319 71),(R Z3983 u76 76),(R Z7462 u16 16),(R u71 Z319 71)⟩,⟨Z1119,(R Z4832 u76 76),Z1119,Z1119⟩,⟨(R Z1842 u44 44),(R Z5479 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2914 120),(R Z6792 u16 16),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z483,(R Z4209 u102 102),Z7673,Z483⟩,⟨(R (R Z1312 u28 28) u58 58),Z4958,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2062 120),Z5696,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3256,Z6896,Z3256,Z3256⟩⟩,⟨⟨Z702,Z4446,Z702,Z702⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5238 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5837,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3501,(R Z7076 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R Z7295 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z4730,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1737,(R Z5384 u107 107),Z1737,Z1737⟩,⟨Z2669,Z6731,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),(R Z4027 u76 76),(R Z7502 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z4855 u76 76) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1885,(R Z5598 u102 102),Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z6822,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,Z4254,(R Z7735 u28 28),Z514⟩,⟨(R Z1362 u28 28),Z4998,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5720 u102 102) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z6939 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),Z4506,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1578,(R Z5263 u102 102),Z1578,Z1578⟩,⟨(R u112 Z2437 112),(R Z6022 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3566,(R Z7129 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R Z7165 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6322 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R Z7375 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R (R Z4775 u76 76) u107 107),Z1030,Z1030⟩,⟨Z1777,Z5435,Z1777,Z1777⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6756,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4080 u102 102),(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4892 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1984 7),Z5642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6856,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4300,Z7771,(R u93 Z631 93)⟩,⟨Z1392,Z5035,Z1392,Z1392⟩,⟨(R Z2210 u44 44),(R Z5759 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3397,(R Z6994 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7218,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z4619 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1657 u128 128),(R Z5343 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2584 u58 58),(R Z6542 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R Z7428 u16 16),(R Z295 u102 102)⟩,⟨(R u54 Z1086 54),(R Z4797 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1819,(R Z5462 u102 102),Z1819,Z1819⟩,⟨(R u120 Z2853 120),Z6776,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z452,Z4114,Z7620,Z452⟩,⟨(R u121 Z1265 121),(R Z4941 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),Z5671,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6884,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z683,Z4347,(R Z7810 u116 116),Z683⟩,⟨(R u93 Z1479 93),Z5202,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2330,(R Z5794 u107 107),Z2330,Z2330⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R Z7263 u116 116),(R u65 Z65 65)⟩,⟨Z915,Z4691,Z915,Z915⟩,⟨Z1712,(R Z5367 u102 102),Z1712,Z1712⟩,⟨Z2655,Z6714,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u76 76),(R Z7468 u16 16),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R (R Z4838 u76 76) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1848,Z5494,Z1848,Z1848⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6803,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4215,(R Z7690 u28 28),(R Z487 u76 76)⟩,⟨Z1328,(R Z4980 u102 102),Z1328,Z1328⟩,⟨(R u120 Z2075 120),Z5701,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6902 u16 16),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R Z5247 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2412,Z5858,Z2412,Z2412⟩,⟨Z3517,Z7089,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7301 u16 16),Z141⟩,⟨(R u84 Z997 84),(R Z4738 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1752,Z5391,Z1752,Z1752⟩,⟨(R (R Z2689 u20 20) u56 56),Z6736,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4032 u76 76),(R Z7524 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z4860 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1897,(R Z5604 u102 102),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4271 u102 102),(R Z7742 u28 28),(R Z540 u76 76)⟩,⟨(R Z1366 u28 28),(R Z5007 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2136,(R Z5726 u102 102),Z2136,Z2136⟩,⟨Z3352,(R Z6949 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z754,(R (R Z4520 u102 102) u107 107),Z754,Z754⟩,⟨(R u93 Z1582 93),(R Z5268 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u112 Z2484 112),(R Z6042 u16 16),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3574,(R Z7134 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7179,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1633,Z5308,Z1633,Z1633⟩,⟨(R u121 Z2544 121),Z6350,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7385,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4780 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1788,Z5444,Z1788,Z1788⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6761,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4086 u107 107),(R (R Z7595 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4899 u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1992 7),(R Z5655 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6861 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4310,(R Z7780 u116 116),(R u93 Z644 93)⟩,⟨Z1424,Z5046,Z1424,Z1424⟩,⟨Z2215,Z5767,Z2215,Z2215⟩,⟨Z3425,Z7003,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7224,(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z4643,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),Z5348,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6566 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z3911,(R (R Z7446 u16 16) u28 28),(R u7 Z302 7)⟩,⟨(R u54 Z1095 54),(R (R Z4802 u76 76) u102 102),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u120 Z2857 120),(R Z6782 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z456,Z4119,(R Z7633 u28 28),Z456⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4947,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2031,(R Z5676 u107 107),Z2031,Z2031⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6888,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z691,Z4356,(R Z7825 u116 116),Z691⟩,⟨(R u93 Z1487 93),Z5207,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2342 u125 125),(R Z5805 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7272,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z4702,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1723,(R Z5372 u102 102),Z1723,Z1723⟩,⟨Z2659,Z6719,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4008 u76 76) u102 102),(R Z7474 u16 16),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z4843 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z1855 108),Z5502,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2941 57),Z6810,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z491,Z4232,Z7713,Z491⟩,⟨Z1339,Z4987,Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R (R Z5708 u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6912,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4476,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z5252,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2420,Z5958,Z2420,Z2420⟩,⟨Z3524,Z7101,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3805,Z7325,(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R Z4743 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1760 u102 102),Z5396,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u54 Z2729 54),Z6742,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4046 u76 76),Z7533,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z4866 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1920 u102 102),Z5613,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4276,(R Z7748 u28 28),(R Z545 u107 107)⟩,⟨Z1373,(R Z5012 u107 107),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5738 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6964,Z3372,Z3372⟩⟩,⟨⟨Z798,(R Z4535 u102 102),Z798,Z798⟩,⟨Z1588,Z5273,Z1588,Z1588⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6130 u28 28),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3609,Z7146,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7153,(R u1 Z6 1)⟩,⟨Z811,(R Z4548 u102 102),Z811,Z811⟩,⟨(R u93 Z1594 93),(R Z5283 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2507,(R Z6234 u16 16),Z2507,Z2507⟩⟩,⟨⟨(R u84 Z183 84),Z3823,(R Z7355 u28 28),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R Z4750 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨Z2761,Z6748,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4060,(R Z7555 u116 116),(R u71 Z368 71)⟩,⟨Z1184,(R (R Z4875 u76 76) u107 107),Z1184,Z1184⟩,⟨Z1928,(R Z5621 u107 107),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z6847 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,Z4284,(R Z7756 u28 28),Z599⟩,⟨Z1384,Z5019,Z1384,Z1384⟩,⟨(R u108 Z2177 108),(R Z5745 u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3380,(R Z6972 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7193 u16 16),(R u65 Z26 65)⟩,⟨Z864,(R Z4603 u107 107),Z864,Z864⟩,⟨Z1643,(R Z5316 u102 102),Z1643,Z1643⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z269,Z3864,(R Z7405 u16 16),Z269⟩,⟨(R u93 Z1067 93),(R (R Z4788 u76 76) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1803,Z5450,Z1803,Z1803⟩,⟨Z2843,Z6767,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z430 65),Z4099,Z7605,(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4928 u107 107),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2007 71),(R Z5662 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u107 107),Z6869,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4328 u102 102),Z7798,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1433,Z5056,Z1433,Z1433⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5781,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3434,Z7022,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R Z7250 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z4675,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1694 65),Z5357,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6646 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),(R Z3975 u76 76),(R Z7454 u16 16),(R u7 Z316 7)⟩,⟨Z1113,(R (R Z4827 u76 76) u102 102),Z1113,Z1113⟩,⟨Z1837,(R Z5475 u107 107),Z1837,Z1837⟩,⟨Z2865,(R Z6788 u16 16),Z2865,Z2865⟩⟩,⟨⟨Z472,Z4202,Z7654,Z472⟩,⟨Z1288,(R Z4955 u102 102),Z1288,Z1288⟩,⟨(R (R Z2055 u48 48) u56 56),Z5686,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6893,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z699,(R Z4426 u102 102),(R Z7846 u116 116),Z699⟩,⟨(R (R u93 Z1497 93) u125 125),Z5221,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5826,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3491,(R (R Z7072 u16 16) u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,Z7280,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4714,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1734,Z5380,Z1734,Z1734⟩,⟨(R Z2664 u116 116),Z6725,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4018 u76 76),(R (R Z7486 u16 16) u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6817,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,Z4246,Z7722,Z499⟩,⟨Z1358,Z4994,Z1358,Z1358⟩,⟨(R u57 Z2100 57),(R Z5715 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,(R Z6930 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),Z4492,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1562,(R (R Z5259 u102 102) u107 107),Z1562,Z1562⟩,⟨(R u112 Z2430 112),Z6006,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3551,(R Z7118 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7160,(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4559,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1604,Z5291,Z1604,Z1604⟩,⟨(R u57 Z2521 57),(R Z6298 u16 16),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z7367,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4772 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R (R Z2770 u118 118) u125 125),Z6753,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4071,Z7582,Z387⟩,⟨(R u84 Z1209 84),(R Z4882 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u54 Z1940 54),Z5638,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3029 57),Z6851,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4295,(R (R Z7768 u28 28) u116 116),(R Z625 u29 29)⟩,⟨Z1389,(R Z5027 u107 107),Z1389,Z1389⟩,⟨Z2204,(R Z5752 u102 102),Z2204,Z2204⟩,⟨Z3386,(R Z6982 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R (R Z7200 u16 16) u116 116),(R u65 Z30 65)⟩,⟨Z883,(R Z4615 u107 107),Z883,Z883⟩,⟨(R Z1654 u128 128),Z5323,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u54 Z2573 54),Z6470,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z287,Z3880,(R Z7418 u16 16),Z287⟩,⟨Z1079,(R Z4793 u76 76),Z1079,Z1079⟩,⟨(R Z1816 u107 107),(R Z5458 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2850 u56 56),Z6772,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z443,Z4104,Z7615,Z443⟩,⟨(R u57 Z1244 57),Z4937,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2016 71),Z5667,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6875,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z679,(R Z4335 u107 107),Z7803,Z679⟩,⟨(R u93 Z1474 93),Z5198,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5790 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z7038 u16 16),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7258,(R u65 Z62 65)⟩,⟨Z908,Z4687,Z908,Z908⟩,⟨(R u65 Z1701 65),(R Z5363 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z6682 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),(R Z3984 u76 76),(R Z7463 u16 16),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R Z4833 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1843 u44 44),Z5482,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6793,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z484,(R Z4210 u102 102),Z7675,Z484⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4960,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5697,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3257,Z6898,Z3257,Z3257⟩⟩,⟨⟨Z703,Z4447,Z703,Z703⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5241,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5853,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3503,(R Z7079 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R Z7298 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4732,Z958,Z958⟩,⟨Z1738,(R Z5385 u107 107),Z1738,Z1738⟩,⟨Z2674,(R Z6733 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),(R Z4028 u76 76),Z7506,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z4857 u76 76) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1893,(R (R Z5599 u102 102) u107 107),Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,Z4255,(R Z7736 u28 28),Z515⟩,⟨(R Z1363 u28 28),Z5001,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5721 u102 102) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z6940 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),Z4508,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u29 29),(R Z5264 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2443,Z6026,Z2443,Z2443⟩,⟨Z3569,(R Z7130 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7170 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4571,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5302,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6326 u16 16),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,Z7377,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),(R Z4776 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1779,Z5437,Z1779,Z1779⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6757,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4082,(R Z7591 u28 28),(R u1 Z402 1)⟩,⟨(R u120 Z1217 120),(R Z4893 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1986 7),Z5649,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6857,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4306,(R Z7774 u116 116),(R u93 Z635 93)⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R Z2212 u44 44),(R Z5760 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7220,(R u65 Z34 65)⟩,⟨(R Z888 u20 20),Z4627,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1658 u128 128),Z5344,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,(R Z6546 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z7437 u16 16),(R Z296 u102 102)⟩,⟨Z1088,(R Z4798 u76 76),Z1088,Z1088⟩,⟨Z1821,(R Z5463 u102 102),Z1821,Z1821⟩,⟨(R u120 Z2854 120),(R Z6777 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z453,Z4115,(R Z7621 u116 116),Z453⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4942,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u71 Z2022 71),(R Z5672 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z6885,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z687,Z4350,(R Z7815 u116 116),Z687⟩,⟨(R u93 Z1481 93),Z5203,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2332,(R Z5795 u107 107),Z2332,Z2332⟩,⟨Z3449,Z7047,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7266,(R u65 Z66 65)⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨Z1713,(R Z5368 u102 102),Z1713,Z1713⟩,⟨Z2656,Z6715,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),(R Z4002 u76 76),(R Z7469 u16 16),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z4839 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z1849 108),Z5495,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6806,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4220 u107 107),(R Z7691 u28 28),(R Z488 u76 76)⟩,⟨Z1336,Z4981,Z1336,Z1336⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5703,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6907 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4470 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),Z5248,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,Z5862,Z2413,Z2413⟩,⟨Z3519,(R Z7093 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R (R Z7305 u16 16) u116 116),Z152⟩,⟨(R u84 Z998 84),(R Z4739 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1754,Z5392,Z1754,Z1754⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6738 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z360 u16 16),(R Z4036 u76 76),(R Z7525 u28 28),(R Z360 u16 16)⟩,⟨(R u71 Z1167 71),(R Z4862 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,(R Z5608 u107 107),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4272 u102 102),(R Z7743 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1369,(R Z5008 u102 102),Z1369,Z1369⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5728 u102 102),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩,⟨⟨Z787,(R Z4523 u102 102),Z787,Z787⟩,⟨(R u93 Z1583 93),Z5269,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6054,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3575,(R (R Z7135 u28 28) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7182,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4586,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1634,Z5309,Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3860,(R Z7386 u116 116),Z247⟩,⟨(R u93 Z1051 93),(R Z4782 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1790,(R Z5445 u107 107),Z1790,Z1790⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6762 u116 116),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4087 u107 107),(R Z7596 u28 28),(R u65 Z422 65)⟩,⟨Z1222,Z4921,Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R Z5657 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6863,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z647,Z4311,Z7782,Z647⟩,⟨(R u84 Z1425 84),Z5047,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z5774,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3427,Z7010,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7232,(R u1 Z38 1)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨(R u1 Z1672 1),(R Z5352 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6578,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z3927,(R (R Z7447 u16 16) u28 28),(R u7 Z304 7)⟩,⟨Z1103,(R Z4803 u76 76),Z1103,Z1103⟩,⟨Z1828,Z5469,Z1828,Z1828⟩,⟨(R u120 Z2858 120),(R (R Z6783 u16 16) u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z459,Z4191,Z7637,Z459⟩,⟨(R u121 Z1276 121),Z4948,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5678 u107 107),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨Z3211,Z6889,Z3211,Z3211⟩⟩,⟨⟨Z692,Z4362,(R Z7830 u116 116),Z692⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2344 u125 125),(R Z5806 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,(R Z7068 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,Z7273,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4703,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1724,Z5374,Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z6720,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4010 u76 76),(R Z7476 u16 16),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z4844 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1857,Z5505,Z1857,Z1857⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4234,(R Z7716 u116 116),(R Z492 u76 76)⟩,⟨Z1340,Z4990,Z1340,Z1340⟩,⟨(R u57 Z2091 57),(R Z5709 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R Z4478 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),Z5253,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u48 48),(R Z5970 u16 16),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3545,Z7104,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z163,Z3817,Z7326,Z163⟩,⟨(R u84 Z1004 84),(R Z4745 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1761 u102 102),Z5403,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,Z6743,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4055,Z7540,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z4867 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1921 u102 102),Z5616,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R Z4278 u107 107),(R Z7749 u28 28),Z548⟩,⟨Z1375,Z5013,Z1375,Z1375⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5739 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨(R u112 Z799 112),(R Z4539 u102 102),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1589,Z5275,Z1589,Z1589⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6142,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3610,Z7147,Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35768 ok35768)
