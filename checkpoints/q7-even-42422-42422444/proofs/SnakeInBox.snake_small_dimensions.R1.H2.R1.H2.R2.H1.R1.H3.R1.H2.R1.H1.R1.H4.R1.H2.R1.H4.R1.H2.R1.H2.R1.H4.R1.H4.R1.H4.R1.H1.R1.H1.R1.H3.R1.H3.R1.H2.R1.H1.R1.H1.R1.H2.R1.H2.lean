import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 6493992585651732906004) (lf 57349)) (node (lf 10773348923200854310916) (lf 8855256896282189807644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575462789314) (lf 1026920777310224438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974385) (lf 1130494775330652172) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 1080962874132037643) (lf 828752502127362080) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1116978477548781596) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 125351439925306) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712122552) (lf 1130534359360454692) (lf 16712122552) (lf 16712122552))) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 1071961176328224810) (lf 100615582834835)) (node (lf 99517816152213) (lf 1116987273641672748) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586587) (lf 8412679177889687191624) (lf 6107586587) (lf 6107586587)) (node (lf 3490073) (lf 666607517547266056) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228692) (lf 83569997873176) (lf 1071965570348154950) (lf 846764701413228692)) (node (lf 1581121) (lf 8412679166894570913844) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 9150593984532266614870) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3547567) (lf 936823496263729160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3506559) (lf 81370840498196) (lf 1597573)) (node (lf 125905692565637) (lf 8265006121918684200988) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 9150620988537844842550) (lf 44535120437257) (lf 44535120437257)) (node (lf 1085498367919390896) (lf 1130493676490096662) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957261) (lf 1008916274136809479) (lf 999903581619077152) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 8264961094718503436332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 8855337980866691924032) (lf 6107586627) (lf 6107586627)) (node (lf 17248952545) (lf 138000118644778) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619751945) (lf 8486313005409049673752) (lf 114361961480272) (lf 18143619751945)) (node (lf 1396180759362191382) (lf 7084369478396991160372) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510338127) (lf 8486529204579442917448) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 828750301493461000) (lf 3227941) (lf 3227941))) (node (node (lf 18143888220177) (lf 8412724187497681911832) (lf 18143888220177) (lf 18143888220177)) (node (lf 7121298999747529801888) (lf 8855473082258443518004) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846534) (lf 1080989262411497562) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391821) (lf 7674512144379207122956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 85767007469579) (lf 7305703369191469744150) (lf 9463472261)) (node (lf 11879637157) (lf 85767947386908) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792520) (lf 1008916274136809530) (lf 114362699792520) (lf 114362699792520)) (node (lf 1859795) (lf 1130496975293464602) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 125351037190155) (lf 101166076330020) (lf 14161191059)) (node (lf 62126769446929) (lf 864785691555921964) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 9150548936441364922432) (lf 52232641470487) (lf 52232641470487)) (node (lf 3416479) (lf 138004682702958) (lf 3416479) (lf 3416479))) (node (node (lf 720660063086346376) (lf 963853888912834584) (lf 12348883032) (lf 720660063086346376)) (node (lf 101717107974297) (lf 1026919677798334516) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1117010363385823308) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 765686709349597192) (lf 3440941) (lf 3440941))) (node (node (lf 12953329817) (lf 7084324429206577840156) (lf 12953329817) (lf 12953329817)) (node (lf 14161600707) (lf 864791190053584950) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 1117015860944126048) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178845) (lf 828755799320117260) (lf 3178845) (lf 3178845)))) (node (node (node (lf 79791760533807327459983364) (lf 963864884028997643) (lf 1071939182069088278) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 85769021243420) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 1026938369496236090) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 138001461280800) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 702645108646051864) (lf 999900283486847014) (lf 12147925139)) (node (lf 3691405347) (lf 1008900880974053420) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348761) (lf 1035933474525855808) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 138002668585034) (lf 3162383) (lf 3162383))) (node (node (lf 2214830107) (lf 8855301930079440338968) (lf 12751536216) (lf 2214830107)) (node (lf 16711622809) (lf 900818887560986676) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 126450951569484) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 104462732165128) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 7896017197248293535772) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 963870381587398710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856897103) (lf 1130493675550572552) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457383) (lf 891789699013197836) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 828755799856988180) (lf 548869)) (node (lf 15369281699) (lf 963856087936090140) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 1116992771199811638) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454063665) (lf 138001461116940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11543879812) (lf 1080963973643681803) (lf 747685504979615776) (lf 11543879812)) (node (lf 1351104630041640972) (lf 7084360466799689891884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 1080990361923141690) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056381) (lf 138001461329958) (lf 2056381) (lf 2056381))) (node (node (lf 118209782161559) (lf 8486276976612030644248) (lf 93465468289066) (lf 118209782161559)) (node (lf 846777897163571364) (lf 8855446056262632734764) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12765570287405265141786) (lf 9150548940839411433544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 6051207670890045292552) (lf 3244315) (lf 3244315))) (node (node (lf 1319067) (lf 8265105198911463276568) (lf 1071971067906162768) (lf 1319067)) (node (lf 175926222913568) (lf 1026919677798596660) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 1035945569153761366) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293509) (lf 1071931485487693832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106663500726404) (lf 83566776221707) (lf 720658409657204758) (lf 106663500726404)) (node (lf 56628540137507) (lf 8855301932278463594524) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333810761) (lf 900825483422728250) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 138001058545686) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 6040420359) (lf 87967910264864) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 8855256905078282829868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1008911876090331200) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 1130512369932877872) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454868) (lf 819738698957897752) (lf 130854635896942) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 819754094268170292) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756520526) (lf 1035937872572366920) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211559) (lf 738665111585325064) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 9150593950447406153752) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 9150666023434607001652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720617126) (lf 1117019159478976602) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260753) (lf 8781316788803793485836) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 1026906483658555403) (lf 101165136691222) (lf 10000375941)) (node (lf 11879637129) (lf 85769021128732) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 1080973869248479290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1130512368456482842) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 136347495645195) (lf 104464611213348) (lf 1220629)) (node (lf 11216124835161333678096) (lf 864785693569187884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 105560230543424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3547567) (lf 138002669486160) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635262088) (lf 1035911484024504344) (lf 891820491110137924) (lf 828750302635262088)) (node (lf 136902151184567) (lf 1116991671687921716) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 7114276940) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 792708307113869320) (lf 3211569) (lf 3211569))) (node (node (lf 123705863938201) (lf 774704903854850076) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715075) (lf 864791191127326774) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545428901930) (lf 9150621013826612281444) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244383) (lf 855780695619272716) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10268778629) (lf 1008900880973791243) (lf 765696604014723098) (lf 10268778629)) (node (lf 58827831861283) (lf 8486511165991677591580) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 123151745499194) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 137999447425056) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190661) (lf 7895909108658213191704) (lf 104464745562150) (lf 99516071190661)) (node (lf 12148170915) (lf 1080958476085723180) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1116998268758081600) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 138002668781648) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 900803494398197784) (lf 891820484265033796) (lf 2214830101)) (node (lf 172627285393434) (lf 8855337974269622157364) (lf 172627285393434) (lf 172627285393434)) (node (lf 1876069) (lf 136347495776332) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7305793433487435923464) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1035927976699068470) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 138001058430984) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 828744804740546580) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 882806691967041556) (lf 286731)) (node (lf 12148121765) (lf 1035913683047759900) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 8855446061760190873654) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792259289136) (lf 1130534357749841932) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 139271) (lf 125351036928011) (lf 792721501253402656) (lf 139271)) (node (lf 95119232770189) (lf 8412526040109193527340) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097864) (lf 1117024657037197370) (lf 15034097864) (lf 15034097864)) (node (lf 140754267504828) (lf 137999850209318) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 963870386017198226) (lf 810731499703140376) (lf 936849889374634032) (lf 963870386017198226)) (node (lf 846777897163456660) (lf 8855464070661142249516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794701) (lf 109958277054536) (lf 794701) (lf 794701)) (node (lf 3178785) (lf 855766401699463176) (lf 3178785) (lf 3178785))) (node (node (lf 1269911) (lf 8855401009271242670104) (lf 130849266532440) (lf 1269911)) (node (lf 106115691389105) (lf 1116991671688183860) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 9150666042126304673878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 6051198665889813790732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 1026904284635267083) (lf 738672808166719510) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 900805693421453340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877828) (lf 1008911876090232890) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1666396739890462770) (lf 1130517865746268182) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 126450682920971) (lf 7674611236765148987428) (lf 1812111379)) (node (lf 3154468903) (lf 94563100737580) (lf 3154468903) (lf 3154468903)) (node (lf 1720516) (lf 1080969471202000960) (lf 1720516) (lf 1720516)) (node (lf 3227907) (lf 138000521297968) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 819738701105381400) (lf 108863999901766) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 819754095341912116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338137) (lf 1117002666804592712) (lf 6510338137) (lf 6510338137)) (node (lf 3326247) (lf 828753600028393480) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164750401552) (lf 9150611964845915668504) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 8486529217773582450784) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359063) (lf 855768600991186956) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 1116978477548142603) (lf 891817189890899990) (lf 13221666949)) (node (lf 12416491657) (lf 8265105201110486532124) (lf 12416491657) (lf 12416491657)) (node (lf 5436448843) (lf 123151745384506) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 1130525562596212762) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029701) (lf 1117015860944044039) (lf 828755801064947750) (lf 29138736029701)) (node (lf 132504104607917) (lf 900814489514475564) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951430) (lf 8486511185782886891584) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 138004682752110) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 7379562404179991855128) (lf 999907981678854214) (lf 50031738724379)) (node (lf 12953526453) (lf 864790090541957172) (lf 12953526453) (lf 12953526453)) (node (lf 140752589553824) (lf 1035951066443415628) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326257) (lf 101164197167112) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 774704904928591900) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 7896107283534492270646) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676909) (lf 1080990361923174502) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 936849886958714892) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109961364447364) (lf 98959939239947) (lf 999900282681540634) (lf 109961364447364)) (node (lf 90068884532267569981440010) (lf 8486529180390187106332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 131948912263226) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 1130494776941264932) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537312389) (lf 8486204919017992585240) (lf 792726998811541546) (lf 10537312389)) (node (lf 819754100241744018) (lf 8412679162496524402732) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691900407449987498056) (lf 1008916274136842312) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 900803495471939608) (lf 936856481612562500) (lf 88521223397517)) (node (lf 12953559213) (lf 1008905279020564532) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339044) (lf 1035945568885227606) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 882780300735184904) (lf 3506491) (lf 3506491))) (node (node (lf 55528357404707) (lf 7379517370382741323804) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768226848774) (lf 963870381855916086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 137997836812296) (lf 7449927759) (lf 7449927759)) (node (lf 3408241) (lf 855768601528057876) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 104463537471508) (lf 548899)) (node (lf 15369412773) (lf 7379562406379015110684) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 8855464076158700388406) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057660081) (lf 1130525562193559572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593105863934033926) (lf 105558217064459) (lf 101165807894560) (lf 9961593105863934033926)) (node (lf 130304007577765) (lf 7379517379178834346028) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 25636487262) (lf 138001461362730) (lf 25636487262) (lf 25636487262))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 96764003287088) (lf 48929945346069)) (node (lf 1396146124410372118) (lf 9150620983040286703660) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1826911) (lf 8486511190180933402696) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 6493947543058389352456) (lf 3293473) (lf 3293473))) (node (node (lf 1826967) (lf 1035911484024766488) (lf 1826967) (lf 1826967)) (node (lf 106115557171377) (lf 9150593965840568942644) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 1080987063388209242) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 855765302456254476) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 774704900767711243) (lf 6494019608349008805910) (lf 4630618117)) (node (lf 15503515811) (lf 900805694495195164) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 1116998268757737530) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 1130534358420930582) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 136347495530507) (lf 7674638258362913259556) (lf 5570256915)) (node (lf 35737416622125) (lf 94565114003500) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 8412679173491640680512) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 16845832266) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 8855256894083166552088) (lf 130854232637514) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 900818886352912436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 1026938369496236108) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 6494019600652427411464) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972785569808) (lf 1080947480969691160) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 6644392003) (lf 1080963973643714614) (lf 6644392003) (lf 6644392003)) (node (lf 62129454227529) (lf 1035951066711900256) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227993) (lf 7674584201973245181964) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 94561892663307) (lf 891795195497594902) (lf 319495)) (node (lf 96768164659336) (lf 8855401011470265925660) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167996941) (lf 131948912148538) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 1130494776672829472) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516071190675) (lf 1080989262411497483) (lf 891813892429758502) (lf 99516071190675)) (node (lf 3691421747) (lf 900814490588217388) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 8486529200181396406336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 1130517868967493702) (lf 3178765) (lf 3178765))) (node (node (lf 10470252690) (lf 8265006119719660945432) (lf 12751536202) (lf 10470252690)) (node (lf 16711622837) (lf 864790091615698996) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 1035953265466703948) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 1071957875511640072) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 810733698726395932) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 8486403093894271664182) (lf 15369576645) (lf 15369576645)) (node (lf 7584211051) (lf 1130480481410842632) (lf 7584211051) (lf 7584211051)) (node (lf 3539301) (lf 882809989965053964) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 98961147199499) (lf 891797394520850458) (lf 614411)) (node (lf 11544125602) (lf 1035913683316555804) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 123152416636986) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 138001461313572) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 999900283755282474) (lf 1237015)) (node (lf 1387137825643986964) (lf 1008900880974168108) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087635) (lf 1080973869248512072) (lf 6376087635) (lf 6376087635)) (node (lf 3227927) (lf 828743704423596040) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 83568924131352) (lf 936857580050448454) (lf 88521223348365)) (node (lf 12684992669) (lf 1080962874132234292) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 8412724221582542372950) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 8781541966586139164680) (lf 3408193) (lf 3408193))) (node (node (lf 55528357404677) (lf 8264961085922410414108) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023060679) (lf 963870382929657910) (lf 127008023060679) (lf 127008023060679)) (node (lf 16108085478) (lf 1130485979237498892) (lf 16108085478) (lf 16108085478)) (node (lf 3539313) (lf 828750302298767380) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 828752501322055700) (lf 90117)) (node (lf 10773348927599370608644) (lf 9150404801462079504412) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 126458200129735) (lf 1035927976699183158) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129856913489) (lf 1130496974353940492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 738678305724858400) (lf 95118293049477)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1080989262411497530) (lf 62128917192781) (lf 62128917192781)) (node (lf 17181909176) (lf 1130496976098770982) (lf 17181909176) (lf 17181909176))) (node (node (lf 118207768879251) (lf 774702704831594520) (lf 882798990419591210) (lf 118207768879251)) (node (lf 103916265447573) (lf 8412724198492798189612) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107521051) (lf 8486466154184659615816) (lf 6107521051) (lf 6107521051)) (node (lf 3522841) (lf 8191020976244990836744) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413228684) (lf 1080947480969445400) (lf 6980042826) (lf 846764701413228684)) (node (lf 175926222913568) (lf 8486466143189543338036) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741613220) (lf 8486529212276024311894) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178821) (lf 8781587002582412951560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3539327) (lf 693636811892932630) (lf 1335443)) (node (lf 125906229436549) (lf 8412580074508629049372) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 1080963973644107830) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011731607728) (lf 1130494776001740822) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214731785) (lf 1008916274136809483) (lf 104464342908960) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 8412535047308448284716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470404365078690807826) (lf 9150485886046581620800) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952513) (lf 1130534359763107882) (lf 17248952513) (lf 17248952513))) (node (node (lf 48930482233365) (lf 810731502924365848) (lf 12752191576) (lf 48930482233365)) (node (lf 105015777091751) (lf 7379517383576880857140) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 1026930673317609544) (lf 6376087639) (lf 6376087639)) (node (lf 3260709) (lf 855771899257683976) (lf 3260709) (lf 3260709))) (node (node (lf 35736342732825) (lf 8486511163792654336024) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545776) (lf 9150620987438333214772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846502) (lf 1117018059967332442) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 666609716570521612) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 963856087935844363) (lf 792716003695263766) (lf 10000343173)) (node (lf 12416508069) (lf 1008892084881031196) (lf 12416508069) (lf 12416508069)) (node (lf 114362699776136) (lf 1026930672914726970) (lf 114362699776136) (lf 114362699776136)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 126450683035659) (lf 999900283352629284) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 7896071249239915102252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1008911876090445888) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 138001864179780) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635278484) (lf 83568923983896) (lf 130854232637528) (lf 828750302635278484)) (node (lf 136901614297269) (lf 1035926877187293236) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345490641) (lf 123151745499212) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 765686710423339016) (lf 3457325) (lf 3457325))) (node (node (lf 15100813465) (lf 7379472334386467536924) (lf 15100813465) (lf 15100813465)) (node (lf 15235342531) (lf 8265006136212335362102) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 9150666047623862812768) (lf 58830516477995) (lf 58830516477995)) (node (lf 3195229) (lf 765688908372852748) (lf 3195229) (lf 3195229)))) (node (node (node (lf 9740205138888510980100) (lf 94564040146951) (lf 855771900465643546) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 1080949679992815644) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 1035945568885194810) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130743) (lf 1130512368859136032) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 7084252369413516525592) (lf 101166210678822) (lf 86321931657349)) (node (lf 3691405331) (lf 1026915279751970860) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 8855473088855513284672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 138003608223818) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 9150449835259330035736) (lf 122058542219358) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 8265042163909842763828) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007363) (lf 1080990361923141708) (lf 15504007363) (lf 15504007363)) (node (lf 3473719) (lf 999903580008464392) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 810733700873879580) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 100061598548022) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1130494775062216712) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 76972793987084) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3473785) (lf 765693305479839764) (lf 286727)) (node (lf 99517413499043) (lf 85767947239452) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 8412724203990356328502) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138960) (lf 1130512367516958732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11544002701) (lf 105557411708939) (lf 765699902549606432) (lf 11544002701)) (node (lf 97318390292645) (lf 7379508371979579588652) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1117019159478976570) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105581) (lf 137999849963558) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 774702705905336344) (lf 93465468403754) (lf 12282159251)) (node (lf 846777897163571348) (lf 9150593961442522431532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 794715) (lf 1008916274136957000) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 6272568599774962565128) (lf 3277083) (lf 3277083))) (node (node (lf 1319063) (lf 8412679151501408124952) (lf 999913473465630800) (lf 1319063)) (node (lf 106115691421881) (lf 1035926877187555380) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 8855473100950141190230) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 5534689831825006821388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 864774695634010123) (lf 720658410730946582) (lf 1089541)) (node (lf 56628540203047) (lf 9150449837458353291292) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 105558217064506) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 138001461198870) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 6040420363) (lf 999887085186564128) (lf 5436088337)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1026926274868248640) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 138000521052208) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 7379517368183718068248) (lf 891820490707484740) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321431) (lf 8855473093253559795784) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 738665112659066888) (lf 3227943) (lf 3227943))) (node (node (lf 35736342700049) (lf 8486529178191163850776) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602263833815416992) (lf 900819985864540214) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454243941) (lf 131948912394330) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 6051207673089068548108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 101165136805910) (lf 11074117765)) (node (lf 12416508041) (lf 1080949679992700956) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 1117002666804314170) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991351) (lf 137999044657178) (lf 991351) (lf 991351))) (node (node (lf 29138736029715) (lf 1026943867054456839) (lf 1071961175925571620) (lf 29138736029715)) (node (lf 11216124835161333661712) (lf 9150449846254446313516) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976631495) (lf 1080969471202115648) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 16845881432) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 83569997725720) (lf 107764890927172) (lf 1269787)) (node (lf 12416639129) (lf 7379562419573154644020) (lf 12416639129) (lf 12416639129)) (node (lf 123709957996704) (lf 131948912263244) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244337) (lf 792708308187611144) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454621) (lf 8264916049926136627228) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150531) (lf 8855301946572114755638) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630361895557480490) (lf 1080989262411546724) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3277151) (lf 792710506137124876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110511187370117) (lf 1026915279751708679) (lf 101165405126682) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 1008892085552283676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 125351037190202) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 1130525562998865952) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10268876933) (lf 702645110793535512) (lf 1071961176059789350) (lf 10268876933)) (node (lf 12148170899) (lf 1116987273641558060) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 9150666030031676768320) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326223) (lf 1130534362313244752) (lf 3326223) (lf 3326223))) (node (node (lf 2214830093) (lf 8265042148516679974936) (lf 891820485338775620) (lf 2214830093)) (node (lf 172627285327898) (lf 9150485879449511854132) (lf 172627285327898) (lf 172627285327898)) (node (lf 57731139264549) (lf 1117024657037197388) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 7674728314962298044424) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 8855247889082935050268) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 100062672289846) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833839) (lf 138001461084168) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539307) (lf 855766402504769556) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 101165002588180) (lf 548875)) (node (lf 11611185285) (lf 85769020981276) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 9150593966940080570422) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192107217) (lf 1130493676355878932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 385041) (lf 7114014727) (lf 792721502327144480) (lf 385041)) (node (lf 130303739125925) (lf 8486313016404165951532) (lf 130303739125925) (lf 130303739125925)) (node (lf 16107839688) (lf 900825483691229248) (lf 16107839688) (lf 16107839688)) (node (lf 210014640652382) (lf 1130534359494672422) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1253401) (lf 7084360455804573614104) (lf 101166881636400) (lf 1253401)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 794653) (lf 1080973869248626760) (lf 794653) (lf 794653)) (node (lf 3211553) (lf 7305586267904576503816) (lf 3211553) (lf 3211553))) (node (node (lf 1564827) (lf 9150548914451132366872) (lf 1564827) (lf 1564827)) (node (lf 106115691389089) (lf 8412724202890844700724) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 1026943867054456922) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 6124985642184786214924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 1080947480969019403) (lf 738672809240461334) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 8265042150715703230492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1026926274868150330) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 137998776336406) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 7114162183) (lf 765702102512386084) (lf 5570207763)) (node (lf 7449468971) (lf 94564040261676) (lf 7449468971) (lf 7449468971)) (node (lf 1720468) (lf 1116998268757835840) (lf 1720468) (lf 1720468)) (node (lf 3252619) (lf 1130534360165761072) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 8412535036313332006936) (lf 108864000032838) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8855256909476329340980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338129) (lf 9150666034429723279432) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 7305658325498614562824) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516209176) (lf 1035911484293300248) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5570601027) (lf 1026920777309962294) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243913) (lf 1026943867457142880) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424599) (lf 693631313395269644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 810742494416699403) (lf 104463671689238) (lf 13221798021)) (node (lf 12416589961) (lf 8412679153700431380508) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 125351037075514) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 137999044902938) (lf 974951) (lf 974951))) (node (node (lf 83417800140907063963435012) (lf 1117015860944044043) (lf 828759099599880230) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 8265042159511796252716) (lf 16174817457) (lf 16174817457)) (node (lf 999917328870719638) (lf 1008911876761583680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 138001863229508) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 864774696439644184) (lf 108864402686022) (lf 50031738707987)) (node (lf 106115288703129) (lf 8265006135112823734324) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 123152416637004) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 101164197281800) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 900819987072614454) (lf 13490495683) (lf 13490495683)) (node (lf 131957302001836) (lf 1117019159479009382) (lf 131957302001836) (lf 131957302001836)) (node (lf 3391845) (lf 101164465717260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 864790088797028363) (lf 104463940124698) (lf 106507)) (node (lf 11544125602) (lf 1026906484061798428) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 136347495645242) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 1130496975964553252) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12147990677) (lf 702645111867277336) (lf 792726999885283370) (lf 12147990677)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 1026930672914759752) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277077) (lf 5534689829625983565832) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 8855337958876459368472) (lf 107759119564868) (lf 86322065875085)) (node (lf 12953559197) (lf 1026919677798481972) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 117654858448982) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 7674737322161552801800) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275619) (lf 819740899189112860) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 1130525561388253192) (lf 7449927727) (lf 7449927727)) (node (lf 3441009) (lf 7305604288900155785236) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 104463537602580) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 864776895462899740) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 9150611981338590085174) (lf 57729259986953) (lf 57729259986953)) (node (lf 141303419117745) (lf 1130534358286712852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140957193) (lf 109956263641095) (lf 101165808025632) (lf 1140957193)) (node (lf 130304007577741) (lf 819749695282135084) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 8412616123096857378880) (lf 6107619411) (lf 6107619411)) (node (lf 17249018097) (lf 1130512369530224682) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619768329) (lf 810731501850624024) (lf 1071953475720118320) (lf 18143619768329)) (node (lf 1396180759362289702) (lf 1080958476085968940) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690034775) (lf 1008916274808094792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 828747002958528520) (lf 3326241) (lf 3326241))) (node (node (lf 1827007) (lf 83569997987864) (lf 1827007) (lf 1827007)) (node (lf 106115557171361) (lf 8486529193584326639668) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941351) (lf 1117015860944044122) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 7231790286609372577804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 810733698323546123) (lf 828755799991205910) (lf 2483200005)) (node (lf 15503646887) (lf 8855337961075482624028) (lf 15503646887) (lf 15503646887)) (node (lf 114362699792580) (lf 109956263641146) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056419) (lf 1130491477735243802) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 117653784674311) (lf 792723700276658212) (lf 10134659219)) (node (lf 35737416605713) (lf 1080958476085575724) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 8486466149786613104704) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 16845832280) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 9150404799263056248856) (lf 999913478834339920) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 98961147248692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 1035945568885194828) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 828755799051681800) (lf 3309867) (lf 3309867))) (node (node (lf 10805813401) (lf 1116976278525526040) (lf 10805813401) (lf 10805813401)) (node (lf 13356277955) (lf 1116992771199549494) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 8855473106447699329120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277145) (lf 738667310608580620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 900814488306286599) (lf 936831191771381782) (lf 581639)) (node (lf 101166211170440) (lf 1008892084881145884) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448837) (lf 136347495530554) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 1130496975696117792) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 131948912394247) (lf 101166210433062) (lf 10268876947)) (node (lf 3959857203) (lf 9150485875051465343020) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1026926275271098432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 1130525565549002822) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 8412580072309605793816) (lf 114361960693840) (lf 1286173)) (node (lf 12953526425) (lf 8855301945472603127860) (lf 12953526425) (lf 12953526425)) (node (lf 7181459523) (lf 125351439925324) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 882809989696618504) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 900819988146356278) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929871) (lf 1130485978969063432) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359079) (lf 104463000485900) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 98962086723595) (lf 891797395594592282) (lf 1155085)) (node (lf 1400994) (lf 8855473069064303984668) (lf 1400994) (lf 1400994)) (node (lf 62127843434569) (lf 1080987063388209210) (lf 62127843434569) (lf 62127843434569)) (node (lf 17181909238) (lf 137999715745828) (lf 17181909238) (lf 17181909238))) (node (node (lf 47832447000599) (lf 6715389545532692463640) (lf 101166479114282) (lf 47832447000599)) (node (lf 169328347742228) (lf 1026915279752085548) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 1117002666804346952) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 855765302187819016) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638229) (lf 1008889885857775640) (lf 936857581124190278) (lf 103914654638229)) (node (lf 864795044384964764) (lf 1116991671688069172) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741859012) (lf 8486511197877514797142) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440961) (lf 74773770616840) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 8412535038512355262492) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 8855401025763917086774) (lf 127008023044291) (lf 127008023044291)) (node (lf 1966319) (lf 1130488178260787212) (lf 1966319) (lf 1966319)) (node (lf 3359091) (lf 855771900062990356) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 828753600833699860) (lf 155653)) (node (lf 11611185315) (lf 900805692213379100) (lf 11611185315) (lf 11611185315)) (node (lf 126458200121538) (lf 100062672404534) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856913457) (lf 1130500272888872972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94568470126724) (lf 1008906378532012043) (lf 738678306798600224) (lf 94568470126724)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1117018059967332410) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105595) (lf 1130500274633703462) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 8264916047727113371672) (lf 891806191687614506) (lf 12282175639)) (node (lf 101716973625493) (lf 8486511174787770613804) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905947) (lf 963880278534307912) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 5682272789415183171592) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 1116976278525280280) (lf 999913472794493008) (lf 846763051944411276)) (node (lf 21475369008) (lf 8855401024664405458996) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 1026938369899003990) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 74773770731528) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 774702701744422923) (lf 828750302432985110) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8486367050803601473564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1116992771199942710) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011597390000) (lf 1130496975025029142) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288473609) (lf 1026930672914726923) (lf 891800694129475616) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8486322023603420708908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 963875879145537600) (lf 1761491) (lf 1761491)) (node (lf 17248821441) (lf 138001058758704) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 8855247886883911794712) (lf 122058542874718) (lf 48929945329673)) (node (lf 105015777091735) (lf 819754093328646196) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087631) (lf 8855464086054305038408) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 720650713075810312) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 1008889886529028120) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545760) (lf 1080962874132480052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071983720075411622) (lf 126450951569498) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 8191020978444014092300) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 85767946993675) (lf 792716004769005590) (lf 11074084997)) (node (lf 11208532105) (lf 1026906483658948636) (lf 11208532105) (lf 11208532105)) (node (lf 58829174317131) (lf 1035937872303685690) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 138001058578458) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 7114276875) (lf 101166076461092) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 864785692495446060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1026926274868363328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 138001998397510) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 1008889885857628184) (lf 1071978769453793374) (lf 828746454143238280)) (node (lf 12953526455) (lf 98963160514612) (lf 12953526455) (lf 12953526455)) (node (lf 123710025113761) (lf 125351037190220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7305703361494888349704) (lf 3522861) (lf 3522861))) (node (node (lf 15101075617) (lf 774704902915325980) (lf 15101075617) (lf 15101075617)) (node (lf 1017928977795809475) (lf 8412580088802280210486) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1630363545429098570) (lf 1035953265735155812) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3293533) (lf 765688909446594572) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9740205143286557491204) (lf 94564040146955) (lf 720660607740936218) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 1116978477548650524) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1080981565829988410) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 137999447310368) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 7379400274593406222360) (lf 1071957877524906022) (lf 99516339658901)) (node (lf 3959840787) (lf 1035922479140929580) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 9150620994035402981440) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 16845176906) (lf 3244303) (lf 3244303))) (node (node (lf 1946378261) (lf 900803493458673688) (lf 130854635290728) (lf 1946378261)) (node (lf 32439015923739) (lf 8412616116499787612212) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 1117019159478976588) (lf 15504007331) (lf 15504007331)) (node (lf 3506487) (lf 104462732296200) (lf 3506487) (lf 3506487))) (node (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 1008906378532192310) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584210991) (lf 1130496974085505032) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 1071933684510949388) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3506553) (lf 828759098391920660) (lf 548871)) (node (lf 125905692565667) (lf 1008892084880883740) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 8486511180285328752694) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662138928) (lf 137998105133068) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 94568470126724) (lf 109955995090955) (lf 765699904562872352) (lf 94568470126724)) (node (lf 97318390292621) (lf 810742496027377708) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 131948912394298) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105533) (lf 137999850078246) (lf 2105533) (lf 2105533))) (node (node (lf 118209782145171) (lf 8855211858086892765208) (lf 1071950177185366058) (lf 118209782145171)) (node (lf 828761849185206420) (lf 8486529189186280128556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745549) (lf 1026930672914874440) (lf 745549) (lf 745549)) (node (lf 3293467) (lf 6493929528659879837704) (lf 3293467) (lf 3293467))) (node (node (lf 1564833) (lf 8486466127796380549144) (lf 1071971067906293840) (lf 1564833)) (node (lf 106115691421873) (lf 98963160776756) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365607) (lf 1080981565830152278) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 5682263784414951669772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 83568923705351) (lf 6272631657866327261206) (lf 872488965)) (node (lf 10846928735012479320070) (lf 900805692481929244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 963875879145439290) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 1130512368188047382) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 123151745384459) (lf 828753601907441700) (lf 5436219409)) (node (lf 3288719399) (lf 864785690750566444) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1035933474257207360) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 1130517867491098672) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454856) (lf 819738700165857304) (lf 107764488273988) (lf 10330573015638421454856)) (node (lf 135802505322663) (lf 8412535051706494795828) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212566) (lf 9150620998433449492552) (lf 15034212566) (lf 15034212566)) (node (lf 3260711) (lf 6272640657369000624136) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 1026904285038542872) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 100060658876470) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 136347495776346) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162451) (lf 6272568601973985820684) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221601413) (lf 1080949679992307723) (lf 101165136936982) (lf 13221601413)) (node (lf 12416589989) (lf 1116978477548535836) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 117653516156986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 1130517866014703642) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 1035951066443415559) (lf 90166933520420) (lf 29139004465171)) (node (lf 12953460909) (lf 900814488574951468) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068487) (lf 1116998268757950528) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 138003609010270) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1080947480969297944) (lf 936857586895552582) (lf 32437539397651)) (node (lf 16711622839) (lf 864790089602433076) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668512) (lf 136347495645260) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260721) (lf 104465953783816) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454617) (lf 8412490002516081475612) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 1117018059967381604) (lf 16175177957) (lf 16175177957)) (node (lf 3318163) (lf 792710507210866700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 94565113888779) (lf 936849887898239002) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 8855446047466539712540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 126450683035706) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 137999447556128) (lf 2039929) (lf 2039929))) (node (node (lf 12147957909) (lf 8264843990133075312664) (lf 91266445148198) (lf 12147957909)) (node (lf 12282388643) (lf 963864884297777196) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 963880277192048712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 138003608305758) (lf 3178773) (lf 3178773))) (node (node (lf 10477894764999764770828) (lf 8412616101106624823320) (lf 936856480538820676) (lf 10477894764999764770828)) (node (lf 1414162721943142426) (lf 963869282075770932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 1008923970718351446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 882780299661443080) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 9150395794262824747036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1080963973643862070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 137997836697608) (lf 7449960527) (lf 7449960527)) (node (lf 3285391) (lf 675621312932266004) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 101165002719252) (lf 286739)) (node (lf 15369347237) (lf 1080949679992553500) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 8486529194683838267446) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363537) (lf 138001461182484) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 385035) (lf 7114014731) (lf 104465953980448) (lf 385035)) (node (lf 130303739125901) (lf 8855247897879028072492) (lf 130303739125901) (lf 130303739125901)) (node (lf 16107962577) (lf 7896107289032050409536) (lf 16107962577) (lf 16107962577)) (node (lf 25636552814) (lf 1130500274902138922) (lf 25636552814) (lf 25636552814))) (node (node (lf 18143619768341) (lf 7379508360984463310872) (lf 101166881767472) (lf 18143619768341)) (node (lf 30239992635415) (lf 1035922479409578028) (lf 30239992635415) (lf 30239992635415)) (node (lf 630813) (lf 1117002666804461640) (lf 630813) (lf 630813)) (node (lf 3244321) (lf 675614716802023432) (lf 3244321) (lf 3244321))) (node (node (lf 1826971) (lf 1008889885857890328) (lf 1826971) (lf 1826971)) (node (lf 106115691323553) (lf 8486511179185817124916) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214755541699262988326) (lf 1035951066443415642) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 6493920523659648335884) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 1116976278524854279) (lf 828753600967917590) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8412616103305648078876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1035933474257109050) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 7114162187) (lf 765702103586127908) (lf 1812127763)) (node (lf 7449468967) (lf 1008900880973905964) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 963875879414054976) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 16845881528) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 8486322012608304431128) (lf 1071965575314260038) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 9150404814656219037748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 117653784674380) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 747672310840082440) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516209168) (lf 8855473066865280729112) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 8855464099248444571744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 855771899526119436) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 819749693805658123) (lf 999903580947988502) (lf 73735)) (node (lf 828759099600830600) (lf 8486466129995403804700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996997) (lf 126450682921018) (lf 5167996997) (lf 5167996997)) (node (lf 974935) (lf 1130534358689366042) (lf 974935) (lf 974935))) (node (node (lf 10182728842672787832836) (lf 125351439925259) (lf 104465954029606) (lf 10182728842672787832836)) (node (lf 131954281685164) (lf 8412616112101741101100) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108007568553951382) (lf 8855446067257749012544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 1130534361507938372) (lf 3293449) (lf 3293449))) (node (node (lf 10404224881745549475850) (lf 7896071238244798824472) (lf 1071965575716913222) (lf 10404224881745549475850)) (node (lf 136902151184565) (lf 8412580087702768582708) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 1080987063388209228) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 999900281473581064) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 8265042165009354391606) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 9150666050922397696102) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 999900281742016524) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 900818886352863243) (lf 999903581216423962) (lf 221195)) (node (lf 11544125602) (lf 8855464061865049227292) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 1026943867054456890) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 1130500274499485732) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12147925125) (lf 8855139800492854706200) (lf 104465954062378) (lf 12147925125)) (node (lf 169328347856932) (lf 8855401020266358947884) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691900407449987498008) (lf 1035937872303718472) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162391) (lf 5682263782215928414216) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186389) (lf 9150485864056349065240) (lf 108857557336134) (lf 103914386186389)) (node (lf 12685058221) (lf 1035926877187440692) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727093284) (lf 1080981565830021206) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 891787498916200456) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 7896026204447548293148) (lf 29140078338053) (lf 29140078338053)) (node (lf 118210990497987) (lf 8412679167994082541622) (lf 118210990497987) (lf 118210990497987)) (node (lf 16108085478) (lf 137997836943368) (lf 16108085478) (lf 16108085478)) (node (lf 3457393) (lf 693635711441780756) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 891794095046443028) (lf 1204357)) (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1035927976967716918) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837136) (lf 1130488178931875862) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214731789) (lf 963880277192015879) (lf 936853186835775520) (lf 2214731789)) (node (lf 130303739076749) (lf 7896026213243641315372) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8486403099391829803072) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 138000118399018) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233367) (lf 8264952076524132401176) (lf 108864403341382) (lf 48930482233367)) (node (lf 1396180759362289686) (lf 1116987273641803820) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510338139) (lf 8855446071655795523656) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 693629114372014088) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619568790) (lf 1080947480969560088) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115288670369) (lf 8855464075059188760628) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1035953265466703962) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 85765799510027) (lf 765694405930991638) (lf 4630683653)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 963880277192015930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056403) (lf 1130493676758532122) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 123151745499143) (lf 792723701350400036) (lf 10403094675)) (node (lf 62126769446957) (lf 1116987273641410604) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 963875880487796800) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 138003608961118) (lf 3326211) (lf 3326211))) (node (node (lf 101715631349897) (lf 900803493190123544) (lf 114361558171728) (lf 101715631349897)) (node (lf 106115288719541) (lf 98962086772788) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288929) (lf 117654858416204) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 7305676339897124077576) (lf 3375405) (lf 3375405))) (node (node (lf 12953329821) (lf 9150666008041444212760) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 7379562420672666271798) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642313) (lf 9150621011627589025888) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342681) (lf 738667311682322444) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 900814488306286603) (lf 8781587010278994346006) (lf 1122313)) (node (lf 101166882275464) (lf 1026906483659063324) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 117653784674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 1130500274231050272) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 6346382606463792283672) (lf 936849888703545382) (lf 99516339626131)) (node (lf 3557187603) (lf 963864884029259820) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 8855464081656258527296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 138001997692998) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 8486367048604578218008) (lf 999913479236993104) (lf 18143888236565)) (node (lf 16711688377) (lf 900818886621462580) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1080989262411497548) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 891817188951375880) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 7379508363183486566428) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8855337975369133785142) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929839) (lf 1130488177992351752) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408231) (lf 104463000731660) (lf 3408231) (lf 3408231)))) (node (node (node (lf 42334217805837) (lf 1026919677798285323) (lf 84668301525018) (lf 42334217805837)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1117015860944044090) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754200477880) (lf 1130525563267301412) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256632912558071889926) (lf 7379472332187444281368) (lf 882809991978319914) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 94565114265644) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 963880277460566088) (lf 6376087579) (lf 6376087579)) (node (lf 3293463) (lf 7305577260705321746440) (lf 3293463) (lf 3293463))) (node (node (lf 103914386137229) (lf 1026904284635693080) (lf 108858631192646) (lf 103914386137229)) (node (lf 12953575607) (lf 963869282344288308) (lf 12953575607) (lf 12953575607)) (node (lf 129757741858980) (lf 1008923971389489238) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473729) (lf 936823495189987336) (lf 3473729) (lf 3473729))) (node (node (lf 10773132750418740527108) (lf 8486322014807327686684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117661167575234) (lf 9150548930943806783542) (lf 117661167575234) (lf 117661167575234)) (node (lf 16108085478) (lf 1130491476795719692) (lf 16108085478) (lf 16108085478)) (node (lf 3391859) (lf 720657310145576980) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 6494019607249497178132) (lf 286725)) (node (lf 12148056227) (lf 85767007715356) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1080963973643976758) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 138001058463756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10470137988) (lf 1026920777309929483) (lf 828753601639006240) (lf 10470137988)) (node (lf 1351106279510458380) (lf 810742494819418156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 126450951569466) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056429) (lf 138001058676774) (lf 2056429) (lf 2056429))) (node (node (lf 14429659287) (lf 8412490000317058220056) (lf 93464394547242) (lf 14429659287)) (node (lf 103915996881045) (lf 1008900881645305900) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 8855401035659521736776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 5903633718300100444168) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413179532) (lf 963853889181499416) (lf 114356189331536) (lf 846764701413179532)) (node (lf 21475368992) (lf 1008905279020679220) (lf 21475368992) (lf 21475368992)) (node (lf 61029942616135) (lf 8855464093750886432854) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 999873891047030792) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 819738698689216523) (lf 855771900197208086) (lf 1597603)) (node (lf 1368103) (lf 864776897476165660) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9150666024534118629430) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 1130500273559961622) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1035937872303685639) (lf 936836690403262496) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 819749697295401004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 105559156686912) (lf 1728707) (lf 1728707)) (node (lf 1157561459784024256) (lf 138001461411888) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48930482233353) (lf 9150395792063801491480) (lf 12752191592) (lf 48930482233353)) (node (lf 101717107859607) (lf 7896026217641687826484) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054863) (lf 9150611991234194735176) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 720650714149552136) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732817) (lf 8855446045267516456984) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595480224) (lf 1116991671688314932) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108012517094375590) (lf 1080990361923141722) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 666609717644263436) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1008892084880637963) (lf 104465953898518) (lf 13221568645)) (node (lf 12416589991) (lf 1035913683047907356) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 109958276907066) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126035161941164210) (lf 138001461231642) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7748434236364146507923) (lf 131948912263175) (lf 882809991575666724) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 8412580083304722071596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 1035933474257322048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 16845881418) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635278472) (lf 1026904284635545624) (lf 130854232637544) (lf 828750302635278472)) (node (lf 106115288719513) (lf 1080962874132086836) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345375905) (lf 126450683035724) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 792708306174345224) (lf 3178801) (lf 3178801))) (node (node (lf 106113677893785) (lf 7895981168451274506268) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 8855473108646722584676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3211615) (lf 828759097855049740) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143287027277830) (lf 1008900880973791239) (lf 828753601236353050) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 8412724189696705167388) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1117010363385823290) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 1130517866417356832) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345173) (lf 702645109854011416) (lf 891817190964641830) (lf 10537345173)) (node (lf 12282405043) (lf 94565114150956) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1080969471202246720) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 138004682096714) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 7896107267041817853976) (lf 7674737355146901635140) (lf 18143888187405)) (node (lf 172627285393450) (lf 8486403092794760036404) (lf 172627285393450) (lf 172627285393450)) (node (lf 1035953273856082082) (lf 131948912394316) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 1071961174046523400) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 1026920777310109750) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960551) (lf 1130500272620437512) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 5903633724897170210836) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 104465953882132) (lf 155659)) (node (lf 125906229436579) (lf 1026906483658801180) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 1008906379203444790) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 1130525561656688652) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139275) (lf 117653516009483) (lf 828759099197227040) (lf 139275)) (node (lf 103915460059301) (lf 810742496966901804) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430984) (lf 136347495776314) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941693) (lf 1130525563401519142) (lf 1941693) (lf 1941693))) (node (node (lf 14429905047) (lf 9150359763266782461976) (lf 104465954111536) (lf 14429905047)) (node (lf 846776247694688404) (lf 1026915280154820652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 745501) (lf 1035937872303833160) (lf 745501) (lf 745501)) (node (lf 3440925) (lf 828744803935240200) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 963853890255241240) (lf 122052770775128) (lf 1826977)) (node (lf 106115691421857) (lf 1080962874132348980) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 1117010363385987158) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 5903624713299868942348) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 1008889885857349643) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 7896107269240841109532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 105559156588602) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 137998776221718) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 125351037075467) (lf 828755800930730020) (lf 1543675923)) (node (lf 7449485359) (lf 900814488306401324) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 105560230428736) (lf 14161584277) (lf 14161584277)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421438472) (lf 7896026202248525037592) (lf 107764488405060) (lf 10330573015638421438472)) (node (lf 135801968320663) (lf 8486322028001467220020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1080973869248757832) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 6494001586253917896712) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976674545680) (lf 8855464059666025971736) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 4765294659) (lf 100061598400566) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1117024657037197402) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277139) (lf 6493929530858903093260) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 1116978477548142599) (lf 1071957876451164182) (lf 11074183301)) (node (lf 11879620745) (lf 963856088204754972) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 6040420410) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 137999044771866) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 1080987063388209163) (lf 1071946878650482724) (lf 29139004497941)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 8412724209487914467392) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 16845881448) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 1116976278525132824) (lf 108864402554950) (lf 50029725442067)) (node (lf 136901614297241) (lf 7896071253637961613364) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564843680) (lf 1026943867054456908) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 891813890416492552) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453062808) (lf 8486276978811053899804) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953832472922519257092) (lf 900819986133090358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177901) (lf 9150666049822886068324) (lf 16175177901) (lf 16175177901)) (node (lf 3514795) (lf 104465953816588) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490135177) (lf 819754091852234763) (lf 101165405241370) (lf 13490135177)) (node (lf 90068884532267570048622602) (lf 9150593952646429409308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 7114276922) (lf 6375989323) (lf 6375989323)) (node (lf 66528440295513) (lf 1130534359092019232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516339626117) (lf 8412417942723020161048) (lf 828759099868315690) (lf 99516339626117)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 109957203198024) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 8486403077401597247512) (lf 8191291225207982391364) (lf 88521223397525)) (node (lf 12953559221) (lf 98962086920244) (lf 12953559221) (lf 12953559221)) (node (lf 1603338648727339076) (lf 1026938369496268886) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 8191237149027105013768) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 819740897981153308) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1116992771199696950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960495) (lf 1130517864806744072) (lf 7449960495) (lf 7449960495)) (node (lf 3375473) (lf 675621313871790100) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 891817189756682260) (lf 548883)) (node (lf 12148056197) (lf 1116978477548388380) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 1026920777712959542) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507191877809) (lf 137998642003988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647175) (lf 131948912001035) (lf 936849888300892192) (lf 647175)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430984) (lf 900825484630753344) (lf 131956429430984) (lf 131956429430984)) (node (lf 25636552798) (lf 138001058709546) (lf 25636552798) (lf 25636552798))) (node (node (lf 13745439023113) (lf 810731500911099928) (lf 936845485422542896) (lf 13745439023113)) (node (lf 65424633159703) (lf 8855473077860397006892) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567305452923486236) (lf 8412724213885960978504) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3277089) (lf 675614717875765256) (lf 3277089) (lf 3277089))) (node (node (lf 1564823) (lf 1026904284635807768) (lf 1564823) (lf 1564823)) (node (lf 141300197744817) (lf 8855446060660679245876) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 123152416637018) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 828743704692031500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 1116976278524854283) (lf 747680007421476886) (lf 2483134469)) (node (lf 12282290339) (lf 8486403079600620503068) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 105560230330426) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023635) (lf 137998776467478) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 131948912148491) (lf 855780697229885476) (lf 5570224147)) (node (lf 1450033) (lf 1035922479140782124) (lf 1450033) (lf 1450033)) (node (lf 1605780) (lf 8265105220901695832128) (lf 1605780) (lf 1605780)) (node (lf 3285391) (lf 138001998348358) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 819738702179123224) (lf 114361557975114) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 864790088797077556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 1008923970718318668) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 8781397851398063046664) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516176400) (lf 9150620972045170425880) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5570650179) (lf 100062672142390) (lf 5570650179) (lf 5570650179)) (node (lf 66528037642341) (lf 9150612004428334268512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178841) (lf 855774098549407756) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 94561892663303) (lf 104463671820310) (lf 188423)) (node (lf 101166882275492) (lf 963856089278496796) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 7114162234) (lf 42336231399437) (lf 42336231399437)) (node (lf 974903) (lf 1130493677161185312) (lf 974903) (lf 974903))) (node (node (lf 86321931657363) (lf 1080989262411497479) (lf 882806693175001126) (lf 86321931657363)) (node (lf 1466419) (lf 8486403088396713525292) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9150593972437638709312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 138001997447238) (lf 3326217) (lf 3326217))) (node (node (lf 10404368996933625331722) (lf 864774697379168280) (lf 12751405130) (lf 10404368996933625331722)) (node (lf 12416622745) (lf 8486367063997741006900) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 1117015860944044108) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 101164197412872) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 6715425576528734748700) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 8412616117599299239990) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929895) (lf 1117024657037197418) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457381) (lf 101164465848332) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 98961147199495) (lf 104463940255770) (lf 352267)) (node (lf 1409195) (lf 9150611967044938924060) (lf 1409195) (lf 1409195)) (node (lf 7449862223) (lf 1035951066443415610) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 138001058660388) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6641530511650192507012) (lf 9150287705672744402968) (lf 101166478983210) (lf 6641530511650192507012)) (node (lf 169328347856916) (lf 9150548925446248644652) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900403601495359512) (lf 109958276939848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211543) (lf 5903624711100845686792) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 963853888912982040) (lf 108858631077958) (lf 103914386186381)) (node (lf 12685058205) (lf 98963160662068) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 1117010363385856086) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 891787499989942280) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 819740900128636956) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 8486466144289054965814) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085478) (lf 1130534357481406472) (lf 16108085478) (lf 16108085478)) (node (lf 3482023) (lf 693635712381304852) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 891794097059708948) (lf 1335429)) (node (lf 125906229502117) (lf 864776896402423836) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 8855473083357955145782) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153054011731837104) (lf 1130491477466808342) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3288473613) (lf 963880277192015883) (lf 104464342777888) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 819749696221659180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 900825485704495168) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 1130525563669954602) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346057) (lf 8412526029114077249560) (lf 12752191562) (lf 48929945346057)) (node (lf 11437512780695877238806) (lf 9150666019036560490540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338135) (lf 9150593976835685220424) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 693629116385280008) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1116976278525394968) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 9150611980239078457396) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 125351439925338) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 666609715630997516) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 765694407004733462) (lf 4630814725)) (node (lf 126456052375714) (lf 963856087936237596) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514207752328) (lf 109957203165242) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 1130494776270176282) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 123151745499147) (lf 104465954013220) (lf 12013707411)) (node (lf 62125695672337) (lf 7379562415175108132908) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 16845832296) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 83567984459800) (lf 1071971072872398928) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 1008905279020417076) (lf 12416639157) (lf 12416639157)) (node (lf 6510223393) (lf 1080981565829988428) (lf 6510223393) (lf 6510223393)) (node (lf 3391789) (lf 765686708410073096) (lf 3391789) (lf 3391789))) (node (node (lf 15100813469) (lf 774704901707366428) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 864791189114060854) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 1080987063388291168) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 828753600296828940) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9739988966106397196292) (lf 94563100622859) (lf 82470352125974) (lf 9739988966106397196292)) (node (lf 101166882259080) (lf 1035913683048022044) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436448781) (lf 1008923970718318650) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 138001058627616) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 6641530511643681980440) (lf 101166210547750) (lf 10537312403)) (node (lf 3959873587) (lf 94564040409132) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 9150611986836148224064) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 1130534361642156102) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 864774698452910104) (lf 122058542137432) (lf 18143888236557)) (node (lf 136902151184537) (lf 7896107282434980642868) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 1117018059967332428) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 936853185225162760) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 810733699934355484) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 9150485880549023481910) (lf 15369543813) (lf 15369543813)) (node (lf 7584211047) (lf 1130491476527284232) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 891789697939456012) (lf 3424615) (lf 3424615)))) (node (node (node (lf 80999653353768227677749252) (lf 1080962874132037639) (lf 84669375381530) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1080949679992946716) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1035953265466703930) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754200477880) (lf 137999715991588) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777027746147745798) (lf 774702703892070424) (lf 104465013751850) (lf 10256777027746147745798)) (node (lf 103915996995733) (lf 1080958476085837868) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586635) (lf 8265105225299742343240) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 666607516607741960) (lf 3326231) (lf 3326231))) (node (node (lf 720662262378037388) (lf 1035911484024651800) (lf 999907975907491910) (lf 720662262378037388)) (node (lf 12886466742) (lf 8265105214304626065460) (lf 12886466742) (lf 12886466742)) (node (lf 125909249589412) (lf 8855446079352376918102) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522881) (lf 8191291192222633558024) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927599370608674) (lf 819740901202378780) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 126457260597442) (lf 1008906378532306998) (lf 126457260597442) (lf 126457260597442)) (node (lf 1958118) (lf 1130493675819008012) (lf 1958118) (lf 1958118)) (node (lf 3424627) (lf 6272631656766815633428) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p39289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c0cb8193031a4a9c03b82b3254a39d47108e3d1cae39f405484771c261adc08d8e7704963782709c15b02ba02140248e12a54b386c95092a7056601dc0c6819703364a9472e8e271d5e11dc95492ad1bcd1ade02b86b6a55b092c75252a980ae00c4051811b24d7017c04c926b0d994a9670d92a1254e07541598077031a064c0cb819b0d121a1c150827f254a4aa4191837f07020b0c3a386ab0e6609b42e08e2f00ae3b02952c09101524a9473252ab9c523af402b847701314aa67148057254a3ae2953c18d0326065c0cd8e951c82389474f8e5b055e01d402b84770152026437086ab0e8e3a5c157832306fe0e0416486051d414a96159807708e2170457e826d0e6a1abc3718099015238ec2838e6aa4b30a840444ec1856601dc7558e7b1cca3b8c13f80a908ee49c270dc6890d0e386c92c8e931d824a8e15092a183c609ea760ce93252a3b0294fc43307c14a561c8927d86460dfa759d1e905853a4e749929f1d664a8470d9295051a3a8c158807700b2066c777926301321b94359872b24e60c4c93e52a1a53e3acc0c68e6f014637dc0cb92a124fb49f41bf52a18c7e18cc1298336a53f49647408e9303a6386c13e81931caa01d494f929d01520634737529fa4c6066c777529d855a016404c92710dca0e04359837f0e560c4c1165259a52a386c13e8291052e3a8c75980770556066c0cb818d1dde38e4737926300ae02a404c86e50d661cac92c8e9324e249cc94dc38106260dfa92cd2951c360a447518077052e3acc155819b1dde498c0cb8e3900ae063473780a901321b84355874704fa0b0c1c0925906fd4a661a283aaa52b384470d9293031a39bc04e80730d121a1c94a8ea3054e066c0cb81931dde38e472a815f2536046c94c529b80ae498c23d8099056209047495299849e37da94bc8130e0d4a567088e1b25260634737809d00e609f41458e81006e064c72a815f00fe1b6435587050336065c7778e391dce02d42838156a5271a243439291854a4a3e154928d83ba09ea945c8110f194a2640986e29c37386c7604eeb8e2206c223dc0b500ae11ea70dc2771d4606347378e1b1d660e441bf8313064a0c8c71c8e9300ae075c158824d04a608b47408df70e4e00c4051811b1dab1aac366805e9c3709dc7518e1b04fe3a041408e11009639bc1288df71daa056c0424ed580aa02a415580770336065c0c98eef1c723954931811b0d6f02d404c847b8dc21b8c37286ab0d5e1acc38887070df206c40ab851b01fd0f9e0548059035e1c4438a87170d561acc35b86e10e4e1b443a68099045e019c02f82c90b0a0f9c23d80331dbe3bac8e48ed4a50f1bec3f6872ca50b03f402f86f510221b32941c7132503204c3774e1b8336064c0c68eef1c363b9a93fc8190ff549f61c88ec0a4f7010404452798d761cba93bc81b0fcb20543f252758e5e026435d86e8a4e7075c1165271858649be04c926d8e8e49ae40886e09c3739547378e1b0d12141c4e492698306499e0c080490111386e0ad815d02be386c708926580920212931c46f1dcd1fd61a6867c8d8b1b143fa52618c961a5492fd1ab0ce1497631d86330476168a92dc3d9096147e610c91f8a35f192c8d7525986463b023b3c5ff0c3d1b263648766a43f487c3b4525783ca079c3235255a46249169228816a4a7042419b52518c961a5a90ad2150ed1493e16d924d8cea492e17b9249900a491e40a87548d87201c361877b0709491636588030ce9490e32c83e909894906173830aa47f032417b43498cc61a7c1a4867ea47b1a6c33e523b8d3619ea91cc64b0ce948de8ec8028a46b1b2c3bb5233894a48b2918c6570d2d48be0d68386a45b03cc259522b8d961ddc1c35229870e0c74913c7770ebb20643ae5225894a488e07384b28eaf1d5c1c386c30ef5488640b921f90321d4a90ec2d905ed486e0378440a43303ec18e52179606144457149cd8a2627323ffc69f06ba19fa380c7ff0c611b1e3638700a42b2064401521383961542908c6c30ec20c723d8c8190f61483e387920d90121d5a905c023004a159a904c65d09c2481e07d84c6a40b1a7433d5203879e006c3c188110d514806349860b23ff205c40c87eea3fb195c18d51fb860202fc07b51f986a247de1b78308a3eb02ec07b51f1a3e247ce8f985ab0b6e35928f9cd6b0b5a358a8f8cd5f1aba16c46ac51eda3da3df42098f74a3df1a7434151eda3c63e0420b8f72a3d70b148f4c72723cf20443a351e586e21a428f1c42908223dda8f0c3ff0cca0ff28efc13700e147763c991db8fda1bea8ecc1df03c2191a8ebc67b0cbe198420251d58c6a190426a51d38d3e1a0a26cc65f0d01134e26c863709a547462a386908a87150c34851cf9bda141c6f951cd8432160a8e5c4d509a619948e4c433238f0eec1ff51c5886e0ffa8e1c43900e1470621b83fca37f088c1078028a37b19442768674a3770de434851b986e61a428dbc1e304e546d63398571236720143e9c8150fa546c632286370322064c19a51af8ce646b634a91ab900646a640c8816a34f193c2738674a34b1a741a7867ea347194433a51a1894e12a4014519f8cea18a417a519d857a18428cdc2df06cd46660f1823ea32f465c26f84e31931465e64a84e9196d46568ca8bd109d22fca8cac4df09c62f528c9c481090a355a218c3e90861) (ReplayFast.packedGroup 6 0x38ec051811b01fa1bec3f686e7013211bc7254b31868a0d4459852fb85be0da240bc819102e494297cc6ef10261b3a97bc2db06d24bd63b48819100619ca979ce410b82392a8e7d1cf1bb90b2e16582b70d121a1497992e106fd4bce16592e30c7e18cc978c197066d4bbe31d863325db169c2ff4e8385560ab474152e9856e0972971c2b7057e1a243428dfd25c306341d54dfd86fe08ec2ff42cb84ee0adc6fe82bf031a065c0c9819b0bfe17ec957860125c2092c11d859d0d5e0dfc1c082cb0e96200436892e91c4a376c71a82ab00aa4b8c93752e98d5e015c9748e5b1cd6398c155847324dd4ba602b92eb055649bc9718edb1be64ba477652eb80ae37947508e9b25d3046c20d8066a5c711cc2378ed6a5c3388c7418e591d1e015c15580a924de4b362378e8a9bfb4b9497192db031a089c13b863b0c664b8404f80ad015217fc6fe8e67259a169a971d2db031a09dc35792e1855a01640cd85fb0c02064c95792e124de3a742378e9ea5c30ab402c85ff0bf6161430091eb1c254b6e15b82be9c070b6c701524b84da026494487349da7200439546bb8e2a1ace40086d08d57016492543f3816a1aca15fc097057e3a2c0cb80970d760afc0cb8e1b07e6025c34386850c7618cc97286ab04a2187c2d18e2f1bda3b943028589136a046c0c68e649c070bd490f8368962f20643b446ab857e0fcc04b8e1b0d0e1a1431d86330c3e168c73d863b0d0e15f412c92e5162e074c02c82af25b63b94701822f0c0a1c9c3558747031a0b140548e64962f3b9470186050b122c5c6e392930ada0104769843500e1380e13e827f0d8309dc74e46b3832638fa357c0a9014a377a15fc3f3012e386c36092e11c06170435980a9057e0e4c97142bf8d661b0470181d71c36170402c807907e60abc343868506fe0c4c93987290d5e1cd413682bb057e187c67346b39c36380c360847100f21acc1f952bb99c2177c95d52e586b60d2c1bf52e38d0e1a1431d86330c3e168c9718e6c8d67016415780990dc21b9435586b30e8e1cac709927306260dfc1c085df05914a7617a8e73a49219ca701d2e525c21b0402c8e1b08e201e41f982af253a09dc701818d1cb6026437286b30e564ba46f282511d4239cc2c481d3045d4ba602c80990dca1acc39586e10d561b3408d805f000e3a842c4822e9c0709dc052809f1bca49ec701529da5c21b0402c8e1b08e201e41f982af0d121a1c13e929d054209447508de50c0a0294937529d84fa1b0470d847100f20fcc04b86870d0a18ec319827b031a074494e80a90c3e168c73686050b12369c6e884471ac54b963608e1b08e201e40cb83f3012e4b94712827704f6063413e81d11c3e02a494e52e58b824b92973c73525560b12972c6870d0a18ec319861f0b4638dc971c6050b123742970c097032e1aee0c686baa5bf12f46b952dd82b6055a8efc04323bd1b0604b86c11d0d492e017805e8d83386c04b83f3032e4b7474185c125be39641c9837f069a0cfc3604ba5a49619ca360c6870d0a18ec319861f0b463a443028dd1191a375c5d292bb0b5a0b6c1c38dcb0ef215f436081ef0eaa0bd296fce1b012e0fcc0cb92dd1d061704711805708e201e415786870d0a02a404c86e10d561d1c30f8e910c0a49bc164827f070239c41bf82510696378c08d89b8a5bb388c02b847100f20abc13b827d031a3964054926f0c0a3a4296dce8b0b1e3b5a96cc8130db549be93782c48d971b2c40b8696a5af46a43e8527f8c6249fc3e852d5878e12c2969c04b01094b4603b805903ae384c13692cf8e52204c39a52cd808210dc03852cb83960eaa964c0591c254b1e0258088a56b010404252b388e211d476b46bf8f2e026435f86eaa54f1b9404c5259a56a018a756c8010f213aae95b82c49d4b074413d4e1383ae08ba1f9c1971c4e4a9c7528e1b1c26025c74282b50c7618cc0cd818d1d5e397405580a31d5a379c35d82510b463ac42c483f28d771a24342863f0c660cdc1d5837e87e7010402c86890d0e39d40e9822f0e5e1aec3ca83f3004e09ec92c43f3a38a3aac75483b509860fca953ce1b1c26025c74282b500b2064c721807501321b94359872b1d62162411781d103ae09ec74a4ea59c36384c04b8e85056a01649498e0504ee3a5475281d7056a016437286b30e5608bc2c48eb09d4b01cc0c68099013a3972709c4711d5537fe2e083b50a0e113258bcb170bce2c6a04bce1b254e384c0c686890d0a025c1d5837f0656066c75282b300ee381c140809f1d7a38a423b805701321b843558747058a181475f4097856601dc949827704860c8c125837f0702066c0cb809725663b046fe8df91bfe4aa46ec52b39cba39d46f392a91c4d3b0603b8281013e4aca04bc09708e23b02953ce13252609dc9538e1aa58b02d40c98e40a587017c00280fc858f0b1c04c52c180fe0b0c95fc6db2557204c3a44e139c26090c70992a11c361a24342819b032e064c0c683ab06fe0c4c1228e291d4a4abc95552bd90021be295dcce70bce338a95cc6f910021b92955cde900ae0abc0528e5f1c8a4aac08d80b50dce476c07e42c78dd20b1c95bc6bb0e9d4ad600483eea5670abc16192710e8e002c02b86ab1c4a1ccc13692b18b8238ba957c07500ee3902956c5e715254a960bc92649caf204437a4e138d121a1c95082a11c36)) (q (ReplayFast.packedGroup 6 0x398476885ff0bf6185c2ce854f1d92136c762853b0986317a76ac0551da9399e0a580d30312028c0538e6726523992997c19503263b32996cee31ddf11b42388edb1dde4cae2ce85fea4c70154019842700c13b5e237847708e6498c2ff859d1dad4ca62e092a91cdd3a4e34286871d26187a993c5c11d31496602a85ff0b3a16147168e3708364962992c0a30d5e3972991d273045a3a967528e5aa50b015496187cd0e5e08b400a800725094b0e02a86d50dfa4b0a944c47724c5025604a88938326224a76aced50dc137e61468df88db711bc71740958312064c02a93011cc2028c08d805f0d9a1b3c40888130dc21b6c9448095055a0ac47538e9904ee0a3413d827d1c12008c03f815b02b14a260c981891cc2028c0ca8ecd00aa3b1c03c846f01313a5600d809925121ab239dc7cd0e7539d673a928d1d294c8619292a485170774145478790021e1a98fc6eb07e21e5e3ba8796851b0a3413b531d8dc6026298dd2e30711381e0ad815f260a381a145c28b04f14c6635d81ae9cd30c8c1d34e339cd238ca98bc055013601fc03093158d661b72989c0b501f94c4603b826aa617206c3b5c8150ed54c1e02a80a3035e03f495e87148e731fb439c522b8c661a1431e922aa60b0a5c96952fd839a1542971c8070ef539a67348e1f024e376a734c11f023a377a719ce331cd2046c6f852a98c2e17ea952c39106fd48d63258672a45714e425e851909aa15346be4769a4561da2403c809100d479e37480989cff391c449c1911c5520863da87cf1041098e08a82f684670b6c17b40d381a6098c119889303223a9c71580570312398405481951d9a39fc74c92a11d120ab4763807908de49bc3008e538bf6394c7684e7f815201dc1558e7f1da217ec2ff86010b0a49bc96884731d123a4e2ce8ec49cff11dc1558077015249bc729c6051d9d37f61218eb4968b09ec74c47338e66479c1614b1d819212ca449ce470467098c06982bf0326390c4498e3f00b20ab458e837f0bfe0c4c0c685850bf638ec1198601015247aa58ec26301a6064c7218893070238fc1568059031a066c71d8e510152392c03c846f24e1224e16586890d0e4a8497182430541098e06982630326034c131889306fe0e44722489381a6098c319868511260b341c882d304ee2c6c7208b45047619f47298b150b622c725a2ce3f05624b442c285df0bee3a4a449c0d304c6063471d863f0c7618cc34381971c3a224c19b92e5049a094c1a68ddd1ca615f408d89ad121626ec16785b71371224e0cd8e51032e38740c68e3b048209246fe92a11c7a377470d8e41255e11dc15992a884c7391c31d8eb5049a1a1c2be81910c7e18cc123833b0d0a3b3c4498263154e305c1678c230b6e19ec612426384c60adc16f894b06d1224e31d824d0d0e15f444982470c662b2466d82cf19ce16ac3768ce092970e1491a876891270b341ae82d316362c3c2db8b1c84c72ae416782631d6a323431d86330d0e091c126857d19023b3c2d58c870ddb17ec2d142638326098a069c0d303264bf2131ce45031a38ec9728253032e1bb44a540d39126098c7238eb503220adc31f863b0c661a1c123824d067615f45db8c8101a630dc1ae835105a6323c5a28e7f1919034e13e827703220e147158e991d121de41588315248e034a449c263254a4bf475386890d0a224c9828c36a5ff492417a48939d6a0aec15c827d04ee064444a88931c563a64985827f05023a2473c8e0903ae094497f82711bd6385439b9301022e2004368805ea5fb098c72392a584fa09dc0c98e411c8a4b940c6819725fa252c71d86ed9c3a046c6ee42638dda064c1318e449663195428f8696924717fc15f42638dda09f413b9307254a1da440c875325ca06340cb8193033638ec70e8e41255e394413192fd1bba046c49b899b067e149449192a9261d1bb698392a50ed220643bb86ed1d4e3ad41268e79070a2cc2376d3071c8e0644715827d04ee3a6413192a50ed220643a9827f0502382497f8e15015e1bb4987c2db05e94c1e952876910321d4c13e82df260e064c13b8e9904c6034c744930d9d6a4c2e12182471cf209fc75340d3832609f413b8e9900ee06447158eb501a609fc75382531bd606540c48ecd1cc24aa4984c46f1d8d4be676384711da1034e75a827d1cf20bd4128824d1bd63a9c0698e0905023a64355c1dd04f1034e0529301032238ac97f8e15015e045c35592f901a54c1e16f8313254a1da440c875304fa391c13b837f1c82065c0c68e1d1c763914972835107224bf47218ddd04fe046c17a892296b309dc7204b318c761a1c2be8b591792305c0fb8b3096b30d1419f8b5903ee336a73fc1f70b6e39fa982c189074d4c0e2d691b4a54b0da41b582e505be0b6c13186ec8ddf4a941d546ed8dde1bb40c98ddd1c8a4bf612982511c8609fc71e46ed84fa391c6f581911c564bf470492b525fe05c470a8e61022a064471592ff1c2a015c07e86f50df620443f686ed0e5a034c939803b1d12091473c52fd85060a0473c824f1d4d1bbe97e8e470dde062473046ef832238ac051811b2602015413e805f0d9a1b3c40888130e4e1bbc9398e8901a6382414182811cf2090475340d3a5fe3854069815b02b200740425301805a00bc7048e1525ff02f40b98158a5fb015403b8193032e066c0c68e1d1ca2) (q (ReplayFast.packedGroup 6 0x388c15883b91c6a1b6c04a8e1d00ea015471785070b8238ac0c68e1f0146026437188130e0e1e741f2c44d002e05840ab43b9800606640cd8e2a862f07440eb827b1c49000e04a83e71c8e000c73083e5168a03e423d83f3062e015475a86b907723b4437a8ea7014a178237ac5fb1d8e141c6178cc9059e09dc56282651d310ee604a8e4700ea2d1402a82b508ee1bd475383b9045e1cbc3e686e90132026c7638e090a0e0a349938cc88deb0ad402a80a501321b84372881110021d1c39582c9045e18042eb858525751ae604a8e4700ea2d1402a81bd073a3a9c05282ad0bc23b4423b927104fa09dc74c8ec104fe38249698e788bc30ab42ff85fb0b0a180411791e905910f9e001831707ca02540c68e3b07ce178415682b1056a397472d8e6f04ee0b442fd45e180aa397c1c88e5d014a178473785ff0bf6161430082c90e962004395822f1c263a922f0c5d5057d0c5e001809508f60c5c723818d1c7511ee0c7819b1cc10c5e00183f307020f941f3847b062d0e0e1ff840700c50c5e2f08317062a2d1405a80550d7208bc39787cd1d8e11bc28383828d7316142ff8ed107731624767438380ea015437486b90e1a02640ab80a502b64c941c1801b0ef20edc1dc86d1902a1ff431845e1968a015423d822d0e5e1f3437e9313023e3b2a23dc2ad05620ad47538e9908f63b421f3c3e5000606341bf831307ce0ab415882b51cba396c737847b84ee0b3c2fd43e780aa03e402e83e687e73b340c68e6a87cf38cc98986fb0fda1cb499143e5800639640c68e8880070f940cd889300063a3c1f9811b01460154748823100ce10bc74642318d9a1b4440888010dea1c5407f851f036d000e0cd811b01460154118847b16b21c5438b88010fda1b4437c872b0dce1d3402f811b00aa001407f84b90236028c02a8067080e000c73a8eaf0562384c261858508063aa2001c02d000e000c01580a300aa0ab470882c9013208bc0ad86010bc217ec1f34b598462046c0518055035e056c5ac86f50df620443f686cd0e8e1b9c396805f0056000c003802d1c0a384615682c305920264117827d0c02178404285fb1c2138160438e0496b3028c08d81af02b606dc23d819b012a01545ac80b502be03fc28f8e0f1cfa381e025808696b3394429c8e4e88f708c408d80a3012a015472086cd0da2204440086f50e2a1d2c0db81af08f6390c15682c304fa09fc5ac447b82b6066c05a815d02be03fc28f8eaf1c1e386415682c304fa4992118c2310626066c08d80a3012a01549528e451d7a02d423d8e771c821b3440886f501fe12f475d447b812a391403a811b014601541458e071d2e11ec158809908de3ae2720c0551c810f96449811b0146025402a83e51d124c047238ea7016a4c4c98386f502b6057c408926b1c121b340309305006239e21f2c89307ca3a22751c6b30e951c2605a80750e1205521f2c19f012a046c05180550d121a147238eb5168a01d405a92cd02b6060c75181af074e1c5438b828d10021fb474c86b10da21be437382b101fe026425c933100c2006c20383e5075a0ff476253318062093473c48938702224c189837f1d464b32997c0951c8e02d40cf80f9033a046c05180550d0a018436688110dea03fc25c85510a594b3693580951c8e02d40cf80f9033a046c0518055264a018436688110dea03fc25c852d0a5e4b32992c02b005a021c70452cd812a391c051805500c21b444008715258606c25a2c1d103ae2d12935c407259a3b249358ec3084a3b2a966c42b1d9549ae04a8e47016a046c051805524d603fc37a88110e224b0c0d8852f09214b0e0ae815f1c2a3804704526b89723b2c25f92851d893a8e04a831306fe391c05a811b014601540ad926b03621c5440086d10df23a8c07f840709723b2c25f84251d8a3b0c942c3bb07f949ae0cf809506260dfc72380b501f2067408d80550a5e14b425c80ff0dea20443668ea31d96101c297854109223b22751c11b1d17028c742c05500cd1c2638487071002204c37c871301fe39c60d88e67897214bc2964e018092021a449c11b0146025402a8e67046238fc03a93130dea1bec40887ed0d9a1b9c44980991c0239c4720c03100bd3806051805500be00ac0168e01260a021474282911d0538f6016932491274b3444942318236028c04a93011d16390c1188e3d051649ac72042318236028c04a805503a64a1496182b50f9a395439782309d174c04745811b0146015498986f510221b347518e05005a017a980c11b01460ab49424ea380aa046c98986fb0fda1cb437a88110d9a028c980928500be0ad400380311d4608c611893298b0a17fa992c15f00fd3a8e751828b1d014c0608d80a324d70ac49424e679cce1a240cf809503063a2e02a811b1d164c4c37a88110d9a1bec3f6872d0236028c02a928500be0ab415882b5000e00c473a8231051a16142ff8ea29d17046c0518095250a0ab41588e43051a3902733c09502b6046c02a8e3f00ea02d498986f910021c240ab8e8b0a0e224e747819b1d1102560c980951d124a849978e671dae224a733c07700f23a72449d2a103263a6444981890326399c08d8e609ccf064c980818900ba399c99281931cce3b5402a926a9dab0aac7534e67a65e224c0a580d3031206540c9819100aa18cc342863d1cce3b5404c82b304ce) (ReplayFast.packedGroup 6 0x19c08d8e710e19224e37288010df21b8440887110f4600ac001809500aa067494a8e5f11262d1608d81af25364c4a449c7a31c6a141c71747a384620fc404a800325424abc02a80f9032e019c74c8ed10566026437188130f3a37fc763414d87e20f8c00192a10c6618f40a8814d0f46067c0c5818d031e0fcc71584db1d321ff676884c3062e35ca3d1c38303360fc41c18e1b032e0f8c00192a10c6618f426d878d0f230acc7128e9f098617bc6b9478d8706065c0158003252a08c404a92a1255e015404c86e510021be472f8e290e1a130c75e438382b608c41f8802b012a000c95092af00aa3a647688e61056605740af80991c2a3824371930524ca204c73c827d0e6a0e0a135c09500064a84957826b04de075474085c11cf51d3e04c86e110221b34031472f87e21c22386c055023603fa384c0032542025406992f31ca91bee2e0844c8deb02240c1423187e20f8c118447182361c221f8c02b0bf6185c1f8846d08ce3b821f8c02b000602541f88e47252a39121f8c02b0bf6185c2ff858507e23b3c774818d032e066c20a8e6d1c6e11c477643f1805617ec30b86010bfe161404a800325424abc02a841b0dea0fcc3868e611d92062c71580b509860fc43c6878f0f26204440987ed0f461c1c37d848b01fe14bc0898eb51d8e0e7428392dd039d1c360158003252a063472f43f388f60fca37ac41b005617ec30b86010bfe161402a86f50a32066c0338ec9023602d438683ef0f1a1e4c40887ed0f461bec2458e6701fd1c36004932e8deb00ac00186f51d9a4a5475e46f5883600ac2fd86170c0217fc2c280550e1a065c37a8471816a11c2386cec90a76122c3d388010f220fbc1da8ec68deb067c0158003012a067435fd2951c511ae635987a688e3015408d84708057000c04a80550056390c753818d032e066c04b8e5d1c4e3abc2ff932b023602d42c28eb11d52106c2398471898603fc8ee83f0805711c400185ff0b3a1614015809525424abc02a847b0d72396c7308e6d1cc639ac1558197083611cc70f809909864c7a35cc02b08f611c400185ff0b3a161404a92a1255e01540c5818d1c561ae47678ec51d9a106c26184730d7e0fc2238c02b012a000c95092af00aa025c35c84708dab141c74e447188f639847238ed11d323b340c593091c56026405a86e310261c1c3ce8ec70b82141c0ab844b8a2a112a1c1c00325423a6404a92af03aa09b418bc5c11d8d00ae01580030bf6025c7298003005617ec04b831725424c3474c431780064a8401585fb012e1ae4768831708e23b1a18bc09500064a84957805524dd00ae34286870056187a118d2b31dbe11b477340679d9a0664715402b8462025400192a1255e01542ff859d070609f436a82ab04fe0a04033831703363bb401586cd1dc6204477786db8dc20262033c00300ce066473e82431d790c5e1c186d5050209f400185ff0b3a180404a92a1255e015436d802b1dba0c5c2368ee48db71b5415580030bfe025495092af00aa1b3440886e101323a4c2368ec680cf046c71082431c5100ae02a806700be106c01580891c151b56001823125423a7c0cd8e988707000c2ff859d0462180404a92a1255e01541c18e9f1d363a740cd846d0d7249ba1c1c2310c020aac36a819b07051b5600185ff0b3a025495092af00aa3b6c771846d24dd0e0e00185ff0b3a01547668ecf1d8a066420d8e2b058a046c3a780670f9a1b52118c0031dae180434286870c3e025400192a1255e015411886b91bfa0e0a35cced51d310e0e9378e9904fe39e2118c0030bfe167404a92a1255e015435c927d070208c41558383013108c6001927d0702065c950805500ba3894962811b04624baa35cc003032e067c95086890d0a0eac1bf83130d720aac74b46b9812a000c95092af00aa026437086e51022200436687910df2496408d93131c890c5e9508ea10556026437088110e8e0b24767838124fa3afa001c317032e000c74443e58a7610b424543b980f2392a1c1d26d0591000e1f283830bfe161418b818b032e0ee400180551cfe39845a28ecd00ea028c98486e887cb0e0c2fd8317032e1ae415682b11d320f9475346b9862e065c74443e5859e09da1c1c317032e0e0c76882b51d110e0e18b81971da20c5c0cb83b91d9a1ae418b819707060f9436d8e890dea065c5a246f588ee015403a80990dc220443a381970dd23a64753827704fa177c16246db862e065c04a8e4687cb0c5c0cb809507ca391a1c1c4770d72025436d80d31c7e4bcc04a805504f60a3401381d11bf601cc01680990dd21b842c2858f1022392436683828db70c5c0c581971cc211dc35c805500ea02641f286e110221b6418b819700ea3a6413b828d04fa38f470443e588ee1ae402a807501321b8c409879d0e0e0c5c0c5819700ea11dc7308ec70a0e17041f246b9862e062c0cb83e78146398218bc3b90006025402a8e1d1c4638d403a83170db60f9c712827b004e1ae471c82b50dea1ba4052809b1bf2389a37ac6330c7a16142c78e2d09aa101235cc003012a38741dc8e3507ce389471182770db60c5c03a80550bfe17ec2c286b90dd20ab41678e268dd349d411743e780060ee471a86db1c460c5c04a8e1d00ea015415883e71c7217fc2fd8585045e1cbc3e686e901321ae605280a71c4e185c71843e78006)))) (q (q (ReplayFast.packedGroup 6 0xc6ef91cf1bca33246378365070a1de440a875525ca0cfc4cd826317190266373822f0336063403c809905170a2c146827704fa094c0018ddd1bbe473c6f08dd9016a00dc0af809d00fe055c36c86eb90221c1204cc22f031a094c0018de31bca0ac42e080991bed1b9e11793210006094c6ed46e5a4e60994759422f845e3ad2238c073013e0a1401b807e845f08bc2388ec70dc2092c1288189032208d403c8e891cc23a9c7678e79055a02a40e981951d9a4c2437485850b1217fc03346e1800637aa36ac0031bd1112e31e8271096108d602b80591c45026603c805900064aa46f7844b08ca026437288010e564ca411a81d103ae09ec6f2422f845e000c6f5824b1d6909ae08080c6845f391c2388ec7045e063c36a818f1d1201d4766846f0a0e3ad40018deb0c761a1c09e825104d609c476185810dc2005413d84370dc7007c03846e19cf23a9c34486871d320a8413f8afb0ada3b3a138c047238509ae75380031bd6094473c81d3055a016434286871d9202b4374858504d508be2388ec7045e140c13846d59d9a141c138c0671d4e18ec31986850d0e187c2d18ecf0c0a09ba117ceb51d4e39840548e89055a01640018deb04a239e40e985fb0c0217fc2c2822f0e4e20443a382c504fa09fc13846bf880e122a2fbcc03180e16ac60044db80b208ba23dc6e7013111c60018deb04a63ad2225c0031bbe02ac6f743f38a0e3af21f8c7ed0de50f9e246862487cb4a2c366438386960cca18bc27d058509c613b8e9884df36ac2f38da684d718942fb4231856249ca0aac78f029f204c3ce414d81324ae407f40958842121a033ce1b1da100ae13f82ca802b18ec31992a125d9000e04a8015014a029c0018e431c9a4aa43844003805606340c78ecd02aa000c00a80a5014e019c0a7814d0056063c0c6818b0c6618f47158ed11d8e170426a92df1d950556001802b031a09ba0a7c5fb26563aa430b8ed880cf00ac0c7818d0316000c9508067029a3a6431e863307c6136c76687fd1c5505360a7802a80cf00ac0c68015014e02942fd8ec90c2e3a9a015c015014a028c0018e5d00564a5472f402b87ce00560018095029a0054724932b0e1100560a6802b012a000c95092af00aa00540aa818b031a063c033831701321b8c40987070f3a3b1499582711d323b4476385c10895055600a814d012a000c95092af00aa08c40cd819900ce055413582710e0e204c37192f9013109c60ab80b51c5509ae0aa823103364be40ad826b02aa000c0a682310336019c0cc8015012a4a84957805501321b84371881110261b343ce8ed11c563984763926b02361bec004806084d70e0c1184155800608c499581548463000c950826b046205340338e1b056600ac94a8e9684d708c4001802b029a0c5c00a809525424abc02a809904d64a540cb8e1b012a000c95092af00aa026437188130f3a005413883e5002e02d437d8e2e87cb0f941388e5f012a000c95092af00aa026437288010df21b8c409879d0dc2204436680151c521c3408d84b907e21bec75c43f180aa0eb400483fd080e01821f2c14d1d6d09c600192a11d2d09ae37188130f3a1c1c957826b02ae005c74c8ed10df63b1a135c15b25863982118c0030056053418b809525424abc02a823107ca1eac0cb877500ce1bac04c4015802a053e0c6818f029d00560a6800304d6066c033801502aa4cac97c415583360534762406784de0acc762932b1da10056287826b0332066c0a6809500064a84957805501321b8c40987070e6a3b14995838300ce055400a80b504e24ac471c406784d6143c37288010df21b844088711033614640a980671cc10e0e0cd800304df4a8474c426b829a00ac04a800325424abc02a86d5062e0e0c0ce83e51c360acc04c86e10dca204440087110df209ac1378e35168a39aa137c26b00064a840a686d5012a0e0c0ce83e51c360acc0158317255e141c7328e2f02361ada135c09500064a84957802b029a0c5c02a86d5070606741f28e1b0566026437188130e6a056c0a8826f02a2056c04a800325424abc015814d062e015436a8383033a0f9470d82b301321b8c40987350a0e39940ae815f1c2e3834982926504fa09aa1f2c02b000602540ce9295029a4cac75b4383832e053a18bc31725124cb218bc5fb2656185c76d84691db109be735815d02be3b8c70c8e0f0b82499413e826e8463053401580030bf64cac30086171db6398c76e83e51db1053e76685071d8d053639783f100064a841f9814d029e31bc118819b1d320c5c768423187e605340a78c6f0f460fc41f180950c7618cc0ce8e1b0bce1684636414f87e605343d18055029e08c40cd847b08e238aa118c3f30f4608c41f8809500064a849578055070637e404c4383829e0fcc449414f87e61e8c1f8814f0706066c6fc878c87e71e8c1f883e300064a84319863d033e06340c783f31d323b4471584db09863b1c2e085071ae505360a687a304620fc404a800325424abc02a8b590d7e02646fd83e30c6618f426d819d0f22386a35fc7a30056025400192a1255e1b8c409870702ae02d435f8e2a96b305343d1823107e2025400192a1255e01540a98b59013237e46fdc19b1d320acc7684df980064a8404a819d1c360acc36ac6d51d3d2d6637086e51022200438886f9112614640cd847b00cf) (q (ReplayFast.packedGroup 6 0x491c9874fb79f6e0a0485b519f8aae15c2880c2650b8d43fe32e92189ff7099422390fe9f6b1b143054ee18f9a1dba76fcedf1dc13ec63288fb09dbf3b7c7fd81631f69418e3b5875e9fe3484440e4ee19dc2418a7d8c31d0cea1b244074eef8ca20b7c776c2f70fee0c72775c65105be48a2774c70110393a261b88e889dcf0f647054ee58cc23b8e34f867e9dc33fc40b38fb09dbf05740af8f989dbb1a140f4c1e903d6191a76dc0770556479a76cc08906f2021a354c05903a61aa276bc0b502993b560e981fc9da3194c34a4ecd9fae00d480a4ecb8ef21dec9238807233d3b2602280709d8f16ec2db8d2a9d8b16c42da85ad1a493b0e2ef8d32902f205c4014ec18aae46d275ec5b70aea3ae68d986729d6f155c2b94eb39c46171a758c60d1d5f1b144054ea99c5e468a70cce1907d918a67d1811f1f150c863ba86d686330c6431483209d4f167411f4ea5877612c2404c8090db93a8601e80d49d3f02bc05a8f8c9d3b1ab4367414d80ae053274dc05300513a662b186670c8d0e8615582c307424c4223ac4750b0e0fba74bd2bf05893a4e173837706153a46906877a9d1f09942ec91008a4b14942f686929cef073473b4e8d8aaa15c2744c2cd07553a061ae91d29cff03941854e7d84220c221a9c0ed06a60c2a73dc5d90d2939e6320857a9cef15340cd83a49ceb18dc2584e718d361a42737c5cd0c4939b639f87f09cd719ec31a857c9ccf1d6c17a48c3833e1532284c5230a1122c646188b09ccb01cc03b8286918714344614e63843e0c3a730c6a305a6187a72fc4a5096939761ec84b69cb70dbc10c83109cb31a843484e558d4212342a84e5385b20c72728c4a50965393e1b786909c9b0b9c1864e4b86de0c2a724c7c30e79391e3b6920d046517262ec85c89c8b072c1d24e438cd2042426a4e3f8d1e1a3430e4e3d80de110a71dc6a305a60eaa3c2c7850f4938e640286749c6f03c425a4e358ac2157c0144e3180f201dc2e44e2fa5c60e1a716c0f3061d0a1e15e82869c571d141444e2984320c22713c2db06d9389603c80770f29388e40387e69c430b341d14e1f900e19d23cac5570b95004602c87951d5a49e4953801109b5387602680869c37059c03f4e1987ca018270bc64723b200a42af8224902b09fc0ea88149c2b01340444e138ace191a1e1c3c30782191a708c3770611383e05880d49c1b013425b4e0b894a12c214dc29b0111382631a867c9c0b0b9c1844dff87321a426fec0611bf74c540404df9826603da6fbd2270709186e30d86190d2137d62aa85729be71244249861923a11c16016815f0e0937c635d81b09bdf0b6c1b34ded88ba02026f5c16301a937a617a8de7a48e1de41c24de58a8206c26f1c02707c1378615685890c0a47ac26d4ddf8db63baa6eec56d0401376e01182249bb30354636c3f10d692d661dd8404968b476411248198d66018a151c6310ea50a7e151868f053d205615592e704d9030e01180c30616089207ec231250e03f2409c6b300bd20461dd83e090131bc406a470980ee09fc0ea870890031dfc1c343bd877e0ef432347fb86361fde3ae87528fdb1a6c34147e98a1a055a385c11b01f90ce6024870a86630cc431c83388dcb0164372470985561c223f1c07325811ba602c86e88bc301642f047e18ca24bda04ac0a701291f7e03993168fb70ac496847d78006473a3eac42b23c5018e02a806280bf015402f406580aa0192030c05500c108b602c822c84db01dc136415780ea055a1f7c05b07dd01fe039807e87db016c1f640ff80ae03fa224c079089102060398080889b01e4226470190121c023e7c8090fbd1ece40487b28ec320243b047b990121f523d0c8150f411cfe40a873e8d632004358479b90021ee2390c8010e411bc640086f08d7b204435e46db90221b6a354c8110d511e06408879a8eff1e043bf47738f021dca3adc7810eb51d163c087448e071e0438147bf8f9e1efa3dac7cf0f691f363fb87e88f971fdc3f047998fee1e623e2c7f70fad18c640c86308f8720643f147bd90321f6a3bac7750f791eae3ba87aa8f171dd43c547258f9a1c92251c7ed09451f063f687ca8f771fb43dd47178fda1c5a3d6c8130f591ab640986ac8f0b204c3c2471f90261c7a318c7fb0c61145e3e085168f5f1f1428b47ad8f86145a251c7af09451af63d684a280371af400d46b58d6a006a358c6b100351ab6356801a8d531aa400d470581460154382423180b208c207ec0b500ae03f257dc65f0cf5224e330867e8ffb013c8fd47a38cbe48ea3cec0031bed1e460018df28f1f000c6f8478d800637b23aac0031bcd1d0e0018de48e73000c6f1473580063782399c0031bbd1cbe0018dda8e57000c6ec4727800637d2385c179010d1c26399826c8e0f049c0d84705a632017a37dc2890eb21be63fb87428de70dc415043f38d3a0ea6330867a87434aac39a43658082021a137c7390e15034e1d4868d074102661178193045e02641bf863b0c6609bc06982d30bf636ac2d1828b1c35034e13780d3045e02641b2426f845e02649528e45045e02641bf863b0c660fcc16985fb04dd1b9e28f8aec87e708bc1b2c19b254a0fca04cc22f0c7e18cc04c92f08517177c6d2426f8b46386c2ec826e813308bc0c6807903361b9c14582530626026406986e7045e0e440cd818d056e) (ReplayFast.packedGroup 6 0x399c2b9541b8c9a506aa1cc2b70c4150de0e6854ca86b07dca19c2d905e950c60f79332a85f07dc17d542d8ab2179c2e2454f833e153aa15c47724dd50a616782a0a84f0adc1505425859e5042a11c2a128430a941098086a83f0d94154541d8bce1a52a0dc5ad0ce5506624693e6a82f0b3c31254158cca1682a09c8011045504610a82a0a81f192c3298dc8a5ff0b6497f540d84660bdc16c8bb2a81706a40d189a0a7870dc49e1540982a228d22d4c5a90ce9501e2db85bb16d150162db85bb14754eae9d58a22a807500468b84ef1341500627484ed12d94ffe06d8028a7fb06a447953fb8a3e35ba9fcc1a31d514fde2db85b91a61387e3258e1ea7eb0d1419853f3817a03da9f8c4e909c635f29f7c1a91d514fb634e8690a7d712ac01453e9a63619d29f3c6a10a914f9616782a8a7c7195c34a53e1847616929bdc5590c9a4dea90fd21f1bdd4f7e91a92151bdd492611981eba49248d20eec1eb03ba15f29c9c64d27260f729dbd3b710394b062d892c0a7bb488434a53db8b7a19c29ecc75724394f5e2db860c916f192c45b87e6a7ab1fc430553d3859a4eb29e8c6530bbe1a4a9e7c66109a14f3690682fa9a5717642f38d2aa79717642f38dbaa3db17642f38ba08b5316a440247d5a3da1f529e4c5231af5153e350854ea78f205c33a53c587d216429e1c2cd05514f069a68d2ea77f03e426353bda3524d72930c5d924c14ce699c91a2a7771f3440f8694a77308842c053b7900e48d29dac5b51b614ece10a8582a76328f42db8a3aa75f192c8da53ad842a0aa29d5c1a512b5483e90782faa753388c2e453a780de05029b7c5d9235d4d7e97d930b0d294c4e2d59312a5bf029c96f52558cae4952061c0bb01851f8e04f87e2a58716b49614fc98ca64d7a004c0a700111e7e1d8879e9f6f3f247db470781461c1a915c0f9245537ae0588deaa6ab01649b75353a6a64d529d2c1c90a993b560188ed49d8f16b47634ded814237b270dc0351c35142624d850887cf1a841f347df805a1f7a73fc3771cfd0d4e1b78352a74716ac7464e5b86a2396a1dcc07507714e860c9822ea5571a74449484b81ca4aaa424c50b0a2222aa3f5c07300ee212c41c87eb1091217e2e6860110be22ba9cfc04b04494e769cc8890a7370f84258539980ea01dc7134e4983ee0a22715c0c905f522de40386728fd738940fb8e2b0fd5217e45b807300ee217c0fb88b50512392471248b78b9e22da9cbc3610d0521ee43c850d10f54e5631b867aa727388c33a53918c86169a9c7ce8d0ae2155c6b0538d8b7216cc2de8dc8a7170a5c16a534d8bbe176469451eda66e47b23ead3371f021f547c25337a69a4cda9c4c5ab0b7216dc69653879a4e3b1469053858c8e0ef49c1c5650051497e325925f0d254e061bc93458d424d129bfc1db047d4df62ef8695103a1d843e7831b0c5a164a3c2c3cf0f0a121a961c64d0aaa4b0c339537ba66a19ca922d2450d254de639484da9db702a40a6473ba6221cec76d5377819212da9bac4c301fd4dce15e8388a6e309342be536781464d9a409c8130e294dbe03b81d70d594db6334833a9bd700d46f5536b8c6e12ca9b4c64109693abe757860aa6cf046c6f8805e9bff202c33b439f873e37fa9b2c1d304594d8e0b88086a6c309948cd535f8bbe16429aec5df1da14d6e3278674a6b3105c2118f68a6af06341175355a6aa45a4217916aa6ab1094213917ca6a7103c20d841922e54d460eb86e8a69f07dc17d91cf0ae94d3620c841b082a461a964c2b125914d2e40b9234a6930b1438fc71f0e914d1e7bb840b1ee14d162e78690a6870d6c07b53418ca24cfe739921c9e730a0c79c402b80561d0a99ec0990f194cee1818690a6732014923921ca66f4cdc215842d22f94cde8bc842f22f54cd63188802a66715742be53318c8218d426b45a9a48e0bea2d2c5a90c6a1692997c41922653fbe08d8feea65b192c349532b83a64bca994c3b508914c9e181837301ce0d8a992d24705e94c8e2aa856ea64307dc2ba48099012020298fc75704654c662e6857aa62f1b3494583eca62b17443484de985b237a2151c2a305e94c4e7338e8ca403194c2ef9200a61b3d4c08e8f0ea61304547874ff99ff2046c0908fe89ff33fe408b9024a60f48c4980c38525f31dfc41152f78aba169a004c6d30f2610541f6800900c14bce15686e8a5db190432281eca5d70ebc20583eca5cf294c26f8a66a5cb074c15a84daa5bf121c40c87a68083010403852dd8042009c968d1a109691e7e232844f08920f3c3c3879e8c47014422083e08c4318843458622a59b38bc33b52c5926a16b449952c3900a1f4c2b752c18c9a19c295fc4a50cd2191a8f2c6a523c94aee202843ea57312dc25383e0a567198c3fa52b18aae15ba957c66909a94aae1a08e92a54b0f342dd856ea537171493b8692a52b192c33852898d1e49a293ec55d0af549e633484d0a4eb0bac070830e87bb175c2ac85c487ab0f541ee8028a4e70d5c0378144a4e3013404647f38f721fca771c65f1dc549b62ab85711ccf399c3ec526b84220a7a92cc211062148a687d8fd7050244527e0c2851f814866240860aa42318dc33f51fb839a0eaa8f5d1a90d2947a62e68690a3cf203c33a51e389324b528eec571239f1f143ac51c385b2033c17b4fc9850609fc7e450b7900a))) (q (ReplayFast.packedGroup 6 0x412aadcc519246156de0fb91b4ab6b560c18455b38bb23ac494a52078936481aad8c3c725854f162eb93c4ab5f2c7c0fb8ba8a7ab1f4c9ea55ad8cae1764ad5c2bd26012ff632a865717f956a697c8694ab4f504c9f155a58cbe48122a7c5190a9d568e4d084e71af1568626f84ed1315567e2888b72aabb142caae559d8a222f8aacdc51116f556663209597894e532aacac6650c8e4e0e2b19382aa671594a995593a352148c34b5591a5862e52ac7c65501f648c4410c821098d56362db93b729c5562e3329384a78f192c9e34dff9bfe15c2a23c6a3288d387e5988e1f10390a8e0fb82a30932562aa36c4ed28d9562e0fb82d905ea1d643e292d50ae5399e7338eb6aab3556425a5589878e12daac3c2d90df5561626f84ed130d560e103821700515606333823b0ac655fe1fb85a6aafb17542d2557b86b638eaabcc73f0ef155de2558e98aaeb14346af55218b6e54826ffc7c51bfd1cee155873aaae702b430382af24dd38e63288e38aae303ec82f51b38ce246cc8cf51eba3d61fbaa21c5d9288555be23d87c10a5155b62868d3685470b64151556b8a4634daab4c5232461559e07d84e507d24162ab2c2d90cba1c02989c1f72625558e0a581809bb7013c6ed556186ba3b8aaafc5ef24dd55762888adeaab70d843405559878e15caaabc51d0a3e35d2373c51d0dcd5556918922128651bee0fb86faaaa7147428f8986a9b31474a6c53bba77655462ab85c6a79b07dc9e68288aa9f48fc368554d85b249b60fb926ca45f550c1c24e91a45e3a4417b554b8a2233caaa4d1cf0ae5551e1de83e0a6270b64989554587861012a8cc64f2a3146b68d68674aa871b143be54d1835a240a062c0c5022139fe1ab8e7ea99b0d6471448b78bb25342111d4cd116d03be0778223061d0d7e1af91d2a41301340c2451b8936146c90455418bb24f8aa9fc34d0d0154f63298d02aa770af430655398f7a1fbaa9bc2bb057211eaa9ac3f9088154ce11c85a6a62307543588737262154c62ae857eaa57199ca95552f8b9a4ccaa96c5cd0b0554ae1fc85a6aa530d6c0a4552781120612a92c5d90c1507760ee8274aa47086c2c15521857a517a759ceb30ce51bee37d82f4a66b19342ac93352581547e2f385c6a6fb195c9be551d85b2194418d551b8316472a5d3cba3283a2e9aa8cc5590bae5142a8bd187215214ec8c7551587fa1692a89c4e91229544670a8184aa1f137c5af550d81be12d2a85c5590bae171a593c6510c9e2c9aa84c5bd0b662e8aa83c5fb0b4154162888b78aa0703cc25b4e7989621a2c73c4919923224742738b7ea9fb0e9412683a6923313b426f891896e353f45b85501831a0602a7fc5bd16cd497e2ec925ea9fb14442858b6e95ef243c2708af6a9f7267c2708d76a9f313b426f84e912cd53dea7b84e709de33faa7bc96b09c6262284ed09d22ba1504850509d8a7214dc84e54f5a13e456c29d915ea5db07bc97654f38ac207b2a78c511196553be288850b12f153b62888976a9d714442858be2a9d314346cc54e7932a14344bd54e581aa4a0c0d854e38bb24cb2a70c36109b13abe7579294a9bf144469a54dd8cce08eca6dc55d0b4548fe24c862f247d536628f8cb4a9af17347385301a6021a527dac80b090216f47da54d5893212c2a69c523265953467589234a99f177c2d8860aa99b16d491a8803235213eca2b54cb87fa169aa64c27f0c19531e2918692a47f48fc25a529d83de4a72a62c0e71cb9530e57c850d15c153065ff850d17c94f369e68740a97f0fa47e454bd83ee16dc8dac64b2369348ea5e85b70b7a348aa5ecdcb0b7634baa5dc2bd03ee37a2992c209234146d691a91b5100a18b499254b7a96e52e6288850b1a9152de6cb850d1aa552d607384b6a8b3516453554b18baa187aa57d4b1295d52ce2888cf6a963144ca2c54af9aa6145453554ad89be13a468253fb8a3a4feaa55c5110a163512a54c51315a5529e06781a327b152965c8850d16f5528ea51850d0a16355aa51cd9b0a223532a50c6670aca191aa4fcda30a1636da5c3c5230a3a36025b8cb710a1a2e1aa4ec2d92499526e605850b18015266a4c8ca90a1a330aa4cc50b0a22329aa4bcd4f0a1a364aa4ad2251a01524e8d084b0a92333142858ccea91f10a4211841722cd52362918d78a917138c6bc49ed93da14545bd5489878e3ae2a43d1b30ce1521602883e0916f16d445b942ca907032490e54818ac208242be547f8a2229a2a3ec5cd24f951ee3328646a8f3511475b5477847215940f65475819212d2537d475149a144453754758a2a144c6ab532b81524caaa39d46d28e314f4298946f870e4be4918546da3463aa44018535235248c2a35d4630a22144c5225469a8ca519e65485151441519628885131435518e6a7851514cd2796a318b710a2a2792a31c5110a26277aa30cb730a2a279a93bc5e7285a49dc768545f8d8619ca75cceb925615176a16927728ad516e16c8be4a8b3142c53054578bce194c3494e3985b21b4471c545589863e92a28c3e90b6a138ca288674a8a71ef4401545190161f2c2c853038aaa1934981544f85b2196c318544d973e16bc5d1544b8c9a2cbaa24c5590bce4f12a23c2d3074550e62ea9438a88b473c17d5443a6024f8aa20c661247550fe0fb92ffa5fe468aa1ec69b256550ee0fb855505b2) (q (ReplayFast.packedGroup 6 0x16c45718acd15d208642e683d90b055b5e3228e7f138a01bcb6a851315c15b562468442ada703b425a56d18b9a0864a4091cd0afa0c341df805101b200a2b67c0f31d255b362858ae08d2719342f386929dd33ba434b47c78a52055c94b87c6ad97177c2d891ae8fe7182c3f9856ead93176475c95c7089e182ab63c55d07b215fab62c1c12d870df406956c18f96207aa67c481299d5ac61b796b0ad7f08ec12b56bd85a61a8cb5dd52f0ecd5ae6521850d14b51bee16d82651cce118437d56b7a6ba4b5c9d156b583ea4c3ab59c33d24815ac619e8e048fef195c3fb56af8a0e419ab56c58f0b1244ca7f8c6571fe248c2b55c79700351d3e02a874ead5312f4b1952eb88e64baab53c46d076a0fb26fec42508ae37f2818c11b20615a96327924ead4719547f88b30ad434884119569f8456164ab4ec2db06d15a6e299860aad331dac1b3569786b6051a002c00501fd5a5608a8386ad270b6c3185691a48e0b6c91f86309d3b3a74031568f85be0c6ab46c5cf0d460b4430f568b810e0aa2b44c3d926314da62e893690b0149f62e683d924f95a1e0f4827aa7a70dc49e9400988ce0022915c19f24555a1608a9632ac1f0ddcb0755bf86de56fa077c37701dd58662e893b2a74b1a749d24e1b813a386a8d2c5d12c3139de33191a48dcb1a9473b426784ce1b9235bc0750d6d0a3e14786aaad07108401980609c33046c004841523b61c3400b80051c313b5e03a8ed6ad03011491b567f859e084412f567d808601c273ec3751cf959ee2bd948107a959e61ba8690acef03b425956758b9a15f2b39ce2f0ce559c616d966f819e4932b36c9ff2cd714545f556698bfe1872b33d0131ea6045c8254817902e4a52b32c51d2461366e2e68d9b06ee08642be86431c5958a69a98f6d2c523e12b31c10d07fe135ab30c68d0c490cee19a82430675597e0808336acbb0b6c3ab565b848a0cda063c6370c72031a6cdc5cd2902366c1bc8215059e160c2be82a90abe01349b656598aba595e333823b2995594e2af83d70af5593e1b981cb1c754f761328dee9b3717349ee8d9a9c2f52049b64d9b9c2e366c2e6961e9c2f1734a4085cd1b36582434296452342593c2c1857b096a190c31a80df1c2d593eb2596458b9a549e1ef95229b3717346cd93dda6660824a3e83df2c95366e13b96451b361584104823705da07b26cdc5cd2c8a366c1ef83d72c9a1734b228d9b2a4e1a8470a93dc9b37160c2bd8241049a366aa93d64504ee0f5c1ef96532a4e037cb10964f00515956123833aaca717fc2488e3eaca3190c31a8334ac9f1584104823703d9549e1ef8e152a4d591e32084b0a7bb06fc9ee5645ac8a082410d85cd2c8e15ec320855f096a593606f8028ac970f5c9b65527aa4e59260c48186ac8f0f5cb22820904364db2b22c2d30b9a160c2be83df0c82158411f922306c6590e038825aac83166c323563f86e6072c0c3563d8a321532b1dc6690212135ab1cc6670b4d58761ef961cac331584106857c9b37190c31a92f0970f2e1cb0c8d9aac6f09ec153563581ce07249eec54d032a05fa984d3dd261d2bde57b8b0a9ff33fe479093091df1574eae98aeaa507111c93b5113a5060352878c75505961caa877c27f070942ee1eb92dca16742cc634850d18a142ce2858511189d42be13f8dee9fa71a340c34fc1a1de3f048574fcba1ee444c1408fd29f871a3430f4fbb9f7643c47e5828321753eee7dd827f050a3f0a7ddcfbb050242ca015c755045e00ac39a5515abe25452ae0d0c11fa60a1488942cb84ee0b2c14087429bdb00e46f64d8f9aee57046c74ffda742060a7f7d62f1ffa3fbc7805633815e03fab18c2d1055158beb168f15024240a2b16c115022e3c92015c27700551d5e3ab82f4ac571dac368850506d1394e32b8e52ac5310347ba47f7a8661fdc72956098922189280cd609203158061329600ac4f199cb108646a9f30eecb1254f7a9f253da06ec57d0c86157c2b0830f01ba00a2b12c2e905d600a2b0ec37707ae5872b10c2ed2c41588e0cc8146ac430bbc014561f8d421d9a8d6c64b235949163259244ac3b03ccb0b561ba242150484a56198a3e35da978d2f10665585e93a830f05d200a2647cc8f0bce322ab0ac669095a0bbc32352438936148c921536da34200a406f84b29b7b066c296819926d91a6634c8ed11b5214746de56138cd2494ab08c1090661583e0728310ac1b19141995609ac12414ab05c4810861582608b8f60aaa7554c4ca85231311581e3b0881cac0b02fc060864697fb192c5fe560385de0ccab00d21f261d57fe16d82d9176157f685b9234a76f4edc99655fb83923952afcc479033e1542afbd489096d57d6afa8acf09de2402afac4e309ce23f2151c651054557ce32284b0abe319942d155ef83220502af6c50d19f557ae26b819909a157a65e4895f01f632f2af3cacd0a1a2b42af2ccf70a1a3442af1cb610a1a2d72af0c5572549577e2d685b71741577629194e2971b2e3c2868b7896ef2ddc2868b8cabb738540c355d98d3a4acaaebc99f0a1a2612aeacdad0a1a35a2ae9c50d160157462868daeab9f385425a55cd846e0cdaae5c3bb080157265d485b916d5571e2ab85c4ab8b09747648256ab8716bc6ea55938caa564aae0c4471a81481e2919206ab7f0d4471d55bd8d4a174c72755bb81f6) (ReplayFast.packedGroup 6 0x15e49a157078d4a153434785510d0e5becb82c19b074d5bf628689c8a03b1a940cf854d00f63fca80dc6a5033e153479c852b25093fde05a80fe9fdb05ac79c8ef5033e5b8c03d86a50a9a5a5c7f988e49e730e04297816b013a06e438a86b31dea067c35285512dc601ec20383d908665bd4b4b852f070206e438a879b080e3ce40cf8e550d4a15347f68ff3832a204a7f6c8ef11ea16dc74088f69e733c5c7c296f91eed3c16b0280f69e0702d40ab4f01806e017a77fc03708e23ce403f4efd832e08ba77ac19f0d4a06642a6481386e6060a0dbd6e3033e1a9477a81b7024615340cc8fee836f0274b71816b1dea14bc1c081b71026067c35281b90e2a1bc46f5854d2dfa066478248138a5e0e0404e8ef5006a05ac090881303713bd60cf86a50aa21a9404e96e302d601ecb1f819f2de63bd477e802d070214bc40cc1b510321c5277ece51033e15340cc8f011fee3bcc08e8efd0866239277ac19f0d4a5bf47288407250a0274b71816b070214bc0da871325b23bd477e802d0102116480e4ef5870202740b5852f2dc639440cf96f31dea06d4389814f00f658fc7f68eff03323fda77fcf0308e63bfc1da850708b211227f6cff3070202740b5852f2dc6394477a81b50e264b6494b802d0102406c0cb84591fd9406e05a87e89fef3c04779811d097e23a27f9d6e31ca2101c942901a9deb101c9428ef51fe610647fb570385020aac1615701877e0f82b7fc1e904e53a8e75182c2871b0e34b7d56fd832a153280dcefb202e106c80d534387c200949a1439987325bee30d8492adf312fc27956f788664a126fcc0bb1bf15bd60168060ade71a942a6819902815bb600e96ecade32a541198abaaddf15dc81d43a183aa09fc1d0537985624de20dbc0af036d5bb601283e0add70f84b74c027004a5ba20dbc11502ce00d488981b6add30bc41de56e793ee14344f956e38d4a067cb6c855106b61534b7196e58336034ab71c4392dc30b4c24956d984e21542a9fc6632a7d53d653488f1035a28928faca330a3a28c284ec69d0aa137960558de48dd34274a7a43ef8316060200cc04323e9004e088801d00e1004600883ef0026006437456d7adae06b40d488e8adaf25540d28a1cada7173473056d180ae016418f5379a6aa4de2b66c5ad0b2959de02082548de7173c3795613a57a1ac424e9632826704ccac5c0bb022151b60848146a83303b418853ff868a4bc2992c5d523593bb616c937705ed2a6e1a582d32d89030e56f8a9b01862b747768aeb15d3564c401935a95c7071c1b9957a9537030c56e8eed15d6137c57084e711fe138c5668a9b15d216dc2d88ae315ca15741ec8e5d0afe12c407593249537070c72a40c39dda2bac06186350cca2b942d685b50b622b8c566968915d1030e7768aeb15362b342dd85b50b7a2b8c5728ae928fa1734a97948104364ffc0615415adb65884b0953ff89de23fc1eb93ff1ca1030e54d80c3151a3bb45758acd0b7a2ba42dd8ae30b6a2b94325952f03de48f42d44a9b9dda2bac54d8ae50b5a3b9c5714a9b87f22a6c32084d10a565b3456f4a9b87f23bb457580c3151a16842d385d5044e08ec54d82d90c96129426884d70a3203e49969607063d40ee02982249ddb3bb456e83f315c240ec0618a8d06c20d341ae88ff15362b0416c8e91247b03247284eeda076030c546923d15c21a7433d86370c92198c2598a9b01920b641b088ff01f63bb291ed03b01862a3491e8a9b05b20d8447f933181f65a8a91ec34d20771a0c34d8ae9247a2b342d9903aa47b1a6c57484d90d022b9431b85ab09620f645714e098cc21a02061c0c315d60d645588ae31c121a6c57485ab207713645724e0981862bac1ac868295630d6410c8ab106121a3c3468e090af92ac631c86430cfa1a2c2be40c381865b621a1c3572da1030e1a18a9b247a2b8c2db85bb15d22b34558938515822b8c0f78207042e506406188ff00de0d5c36a903b15c2412456e83f9282a10fc99886410c86040cac5504989be387a81dc48d2daa38fc22083bb2c4a00a406d830a818751b4570848d1c7e1884120824d0b4a2b9c13a83f907ee2b7401480fb0186412482785c1207553362768ea8a8335334573881b0fa63adc1e39492a70b0dbcadf8351031a511a558ca9b15624e1431b866515ba506440e8807234e5b4c47f538595362ac49c254cd8baa4f8a9c2ca9b299a23fc9c28add094a4902a66d6d72da54e1632884e7234e200c3d8920715bd49061fc95ea95632ac4320863b0c8618d41ed938501c212ca558c65124822ac431b866515ba139cb3b88fe95630f6c1e9962515c653342ea93e315ce20749dd876104c22ac42d381ed086a468412c933d0c8d2ac6113968f156153362d085a30866188471f8247061149061ed83d32c4a468c401880d23521b1c920941927c617542d182390f1e468432354198cca2b74598923115c21464a0c524187a60f6c02e806f086a23fc92086370cca2b7407d8b1d02554906b1295330b4e00a412580e1061948f610c855d0afe54bc57485bd07b22b321a1d6e115d60d0c331867d0d1a3814920804f247a2ba417394cd15c616e42d58acd15ca560411d958301860cdab70d6df2db35b6457256df867e0b9c333823b25e15b7610c855d06121a3c2be523d868648f2b6dc56307f6169ab6cc5ad0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0c9819b1f1e3e2c74f8fa5023609047c8803100be1b3472b972b0e193b5e76b972b897a3e8aa2ad72b0b3a51547ce572b8972009c202972b1f395cc62ce8404ae5f092c7cb572d831a3e628e0c3c323813a6e1de8e9aa8ab066ca2a572b897e3e8a031c0a700c55ca67ca972784a63e5a9a8c07726a15c961288f96ae47090c7cb57219c8e5a7214bc2971c295b36b668f6d082a45b2b66c409081e3df2a29c50f1a891a6634a864b0d314f162e782cf27893f9ea0d94531fcd42669bf825e9e434264790811f204940be16590949fcf1554b664faf823e04940938fe69f573eac141827f1f5d3eae7d58281205d4abe08792aeae3f10145ac971d878212c2b8dc0a910291c8e4cb850d12f90fc61f88722ae33005c1f657178386152ab8ac263070d4e5e34d9396ae272f8428a89f4ae23068cad3570f96c608cc620553d8caa54f2b86d58306195c2e5e7851513e15c26a328c98ae0f107c8bc56ff894a51eab71c77f07095af611d825cad2f468cb41d215233559ce10c952ea7a717449e9563b8c8a12ca1d0c0ad074158be1e38e0aa0030a0c1409000ac1b0b3c30f55a98c72190c2d0500f822e403aa27c49b289d55ee092962eaacb1734b5e4f798b163de29c8c639272155667c8856d1f35057e0af81b09c430dc471055298d1a1a3ca0b54fd804e0094178462b893218acaac46e384760b3c12b82590696010414f86e304f55396108960e9ce3173c73844478936111cab287e70b89521e2dd864f18d3521c9584a0d941a31a42898a0a941b143c2858a0ca77317441ef93b8a84f021c15353c586ea08441505367ab520e1a066c2dd019a0bda9a1c9a909062612986c5ad136949feaef8b9b0b622e720ecc1d303b20bd2739c6511ce650ca900c62d05e9410e94587b687cb0f94b5350418396153281ed27f0add40c62338486a03b387421f501b8aaa513a7fdc23f04a93fb605396829e930734abd4f478ca259ca7a2c5b1135d3d0649381f713613cf60e395289e7729f42d58a829e730b6c132836c9d6715642eb85b11d653cbe8cd838504c2509a796c5570ce620144018eb91e530f1cb484de3803e378a789c97b0a2a23b2786d47505f13c2e10a8f098ba215f2780c5cd0c393bfe12b825900de0d8a77ac5b32789390e02a8e429d471a2434382a10055390e02b805b1e251c7e05282ab03aa00c413f82c30e3e07f2720c055014a0aac23d4e339d463902713c4a52c75208632a88210d2d38162868a3e987f02bca72494b894a390a40cc64b1d711ff6728874d80a212c238cc3a12aa11c1619f8e048dbf16ac90046a982fe3b640c0439fa23a162c86a43998c6e58321c6c6652a665b6c014431784ca30ec2238c3e8533252c8cd4293868a5afa147c3cd0add09d63b087b3063a06e631784c8836f00c403041b5833e1a941c0852f2dc605ac0db8ef5037238cc165827501e60dcc34881b50d520a3c1c88f091c4d0a3e04e96e3036e3bd40dc816b04ea03cc0cf8e330d4a0dcc34881b50d5200dc2a882cb070214bc1d383990c360f642e9827d0dbd06d60cf86a506e653f4165819f00a202741c0852f0722090c14c81b5052609f4713809d0e264b64147807f05560ab40168f2c853315e481d802707c239542e9428f8e324adc713809d062d09d6b718ef50372067c71986a50a9a05ac1c0852f04ea09f41b891e5051e1aa414c970487171c5c3a6428f813a00dc36f4275adc63bd40dc82cb04ea0a3c35442cba61a049c08d904a84eb0e2c0dc8ef50d4a067c0db855102d65b8c297838d070200dc3828283033e38cc08980512df60e641b780f7004609d41658f3a871b14bc1c0809d2dc605ac0db819f1dea06e41c580370e0a0a0c1c68e3300a20f6472a87fd023604747a985d3073d1ff608987fd1e163c3c1a88f2e8ffb0e0440c4705813a1b7e36f807e871706e477a816b2dc60e042978e271e52067c352854d2dca0a3e1c6819f2dc606dc77a81b91c66044c028816b0d4a0c1407b802320760f642bc8a2d13861a441478a05071628c47fd8a38871b067c04e96e3036e3bd40dc8e3302261a942a884af02d60e042978407071a1c141dd91e11c4e06d477f87130ffa4b6423886a89c4f389c093811b2085389e7138f0c8ffb0c143fe91d92dde191a77fc381013a06d438992d9033e38cc089805107560b2c1b780f72dfe008cb028eff2dde1aa21c6c407033e38cc1cc838d05963d32382cf01080e1a940cf83810a5e1c1434783ab26863ca678486a98d52049c8184f09813a11c436fc6df0e2e06d2382c19f1c66044c028809d0702393c07b8023036a1c6495b82792e061c12780d0410236389e08e8f488e0b3cf4016812726ce40f2354cf29023a3c22165c02d024e4d9c82541b9833e5b8c03d8f391e0206e4117875525260b2a0dcc19f013a5b8c0b581b71dea0e0429781b90e2a1c4c96c8f391fda406c80e97070d4a15442a687110d66065435480c91c9e47947a2969711c2237446f82db05f21d4c4798b1704ca389c3828f3d9e823cf420b8f429e8b5c1c8f286a51c9e067cb7181b71dea40740288f4506b63cba7a2c1471e5f03dc01182729e33008c07b4f018d4a5b842a846a9adc200dc03f827d08e201cc8208f011dfe3c647a38f45236e02d41da86a91e5d5c1e79c819f2e0d41068218f0d083241029a1c051060a) (q (ReplayFast.packedGroup 6 0x8ec9fa460f8d2a47fc30744d187f2199426857578bbe194c7d6575586c247baaddc4e72b755d4e252885b09615d461049542ae9f068c71791a6ae9315542d785909f3f3e7c8bc54118ba20dc41669410ac37193496183c728362014b48880285f315c48e782f8aa37546c6ea85e71bad546e2ec85df1ba553f633284d6a95315642f38592a8f709ec14f53d586e2511c925c18d1c7540b62ec93d52561393e3528e4e9f5b47ac3054fab82f60e6c0e74f9780ee492a6f0d02d1f563eb242ed61b2245216e2a4951b0a991ffe2ae947a8feb53f41e1435fa9522a2c3fa8a9901920d7c567866110b623f4ba487ff157d216e330955a86bf2abc3fa94a915160324ba78a9906be2afc32e82330ea61d74b478b172336075c16c831d248e1de48d4885b10ba48c49f18b31263e0e141bf84bd1f2e069c6f09160ae9f1fd454c8aaf29522a2c16c80c911fa08ccba6c7532e971d7487f574985b20bdc3a9875d21fe2b3c1f98e9115a51fd63fa974586922afa17cc2db05f11fd6a548a8b2e8a23f4331974915a61a743fa5749819206b498f8aaeae8b39dc56980e72e895d1ea2293a2ae8b144c4e157438d3e5d0a9bcc1d726f15d0e1b783552e830c2431c867ea67718dc31e933b0cfd52a607989c306b252a2b9fd3bd0fa152a68f794a8ae7b49ec09f573b894a3944258805107c20eecaf55227a44e0c6ab9cc2df0da148060fb87d3248e48042b84801a4724f1c407853510015cde2769238ae6b07dcb99d0b724715cbe2749238a423488c1b09210ae5b25a428689649c33119c70c572b82463792b94c1231d410f5632182ef05da0f5498c57278d36583281cc6a50d3a0d8a816c07b1f5640b41429038ae4b0f0c1fe57238bb25542821c4730a7212ec1f6904309e54c5e62081ad18511b6e36d8467262d5c36132950aa7d703049f552538696494ab59c3572cf703b4b33c4b31dc3191425384a92e19171e2e38ee106cd590671a821f1f2958461ba821f2c2d583e1e18400ab8758941178646a4a7199411d92532c220424322938d83361352386c70d271a570c2dd85b51b8d570e9c68dcf0ad24e34ae1556d8b6e46baaacc3572c1d550e71a857ea7cb173c10993e4aa47068c7a35455894a129cb2b5389acf6520471a83d52a454886a19922127c54e1e35185cf05a218921a0c57f0b06190c347830e81d30b9c1a080e906194d461308366a4b7068c966522f86f206028e2c3f927c104a633b81290d8e2032879c04f008a051285ec4ef2281398e1ba8e628c1b48bc30650b586ea08443824fe98902350a7e6ca5b0a2a350a268c4a509a13f1623c854a9f7b0af49b995430c193ea6012802101ed22964528fcd1f7a09fc7e24fa78d161a3c1d14fa58a3a35fa7d1cd710a3e36527d0d5571b313c3e285850f2d713be6b338ef91fd204947874ef9823e046477c43358c6e191419a4e458d4a0dcc7224f9fad9a10847ba4f9d8b9e124a3f9c5ab0aaa1fca790c2b126a10b2e1658f209f370b64b374f998bae16cc3054f978caa1d7c3bc881b063a0c6c1c383850d2e03ec15a80a90a4e377a7cac5d10b013e4e1eb84b09f2355b46b64e2d86ee38b27c7c0a924dd3e3618e84bd246109be8cd92fb04da09bc0ab4f8b85be03ec2738fb09de318dc92d4ed7843a03d41874ec78ba208549994629815218a274fc373074d229645290f3050642f2452c285050242d23bac61705a91d1e1b796b28e1b4e1c76393891a651c2e0ed8e9a80c700cc21080628db710540314629855e4a9a194c1e5065208fa23ac41b08e916662cc859f0c8d0b262cb964080bf028c093806080630eec96e40118e1a18a477886db080e00447d08031022601c40238f9b083e3e9a018c2c90062064c7cc40318c523bc40188f9300be0ab4b94405f9f1a00447d0846900be3b5a36dc0111f425cb47c78f99032e064c0cd8f8b1d3e3e9429d86db1f4612f409a80fe8db704747d1405f8156017a164cf8b032e3e6209ac6ff0eea13ca008c0111f2a18a4b938ef080233e9c3148ef12e5a3e3c0188f93055a02a409a8407086e3e742c58f97002104d624986291de25cb47c780a900623e4c1568fa700b21804b928f910e16074c09a827100e25564a968021114a25b4164874b0e8e3b4c36d84db1f2e16148e28f9c85933e3c05480311f260ab41648f990346064c0bf8a34826b00c47c986291de23e9cb928f9103a60adc12b972d1f1e02a41568059022604d47c58fa91f32064c0cd8f8d1f4a01d47cf92a69f5300c47c982ad257a3b4c26d85850b163e647ce819308063a7c25c80fe8e173e9c3858fa3082e3e7472892848e173e9c7cd84231f4518a67d386290146017a314c6291f461c2c7d2842f1d0a1b3472b8f99032e064c7c584bd1d3e03fa7cfc46f1f3d3e5e239870d9f4a1c2e0cd8f9880635cac314803080bf5cb47c740319f32017c72b8031032e064c3858f8b1d3e3e7438680ff1f525154753470b832e064c0cd8f8b1d3e4dd47d2405f8d9a5cac7d38f97014a3a142178fa280635c8c7c88f972e5e3bc40188313014a017c3668e571f3206340cb81931f1e1c2c7c546299f4618a4093818b1f1d1c367cc818d1f1e1c3408d972bae5e3bc27cbcf971f291c36b97819b1f4a11dc0c98f8d1de2028c3868ed68e171c2c7c64f97848e3e5a386cef101260abc7cc8f95031a) (ReplayFast.packedGroup 6 0x16c4758580f9c5a603632284b4a37717448dd580b842238b2875d16521d6162c8aa50efa1de466ac04c37905413ac63268eb0b00f491cc02cb1d24393ac62eb8eb0a0ab5f8c82a53b38ba20f649d95803878e52d2c00c5d11e5d5ffe1bc85d127d95ff60798377096a191418557fb8b9e59e2bfcd7e320a55fde2aa85ab0add48260289208afeb546c8b2435381da58ec1a957f38a2230eab9ec1912e795fc616f82db165539e61ec8e790cf55fbe07d87f6afdb173434d8e6aafd758142579236a7ef15840ed857c94b7296c2918a50a23748bc93d4fd18c06182488d4d239a4637349fb8dd69f8f5fac7e880ad1f8d5fae04f80a1222142ae352854c8b3f42ac2a0918a812f10d41dd83ff2fd610d412480470776167c2ce83fd094a394406d809724ae00a204bc097045d5fae21a9707808e01c2206c40d2e0d5fa68b9917d0812461abf3ca1902a2325a7d9c07300f23ecabf2c5cf07cd5f8ebf184c3097a453abf1d151097e457abf0d6c509695f7e2a8818f0a915f763e987e5256211541ee4eb38c9a3acabedc5110a2a5ae2becc4ef09c62642bc3cc4909de2532a85c1d7056209b2807d00f1e9949661ba9258a5834f2c6df51d5af0e292c2898d54a1734754af850b1897a3fda7dcd0b11f720a0485c51aba34646ac9f14e23a582388ca8550a7afb2429c29b9516afb314e4a8b57d799e6145451a40d781ae05fab56d1472d5a438a800d0010021445e8c48605222d5f5658c8b1f0b562c4abe9c37f22415f4625f96a688db12e4a7b8d1f09c225d20aac46d02aa5a9a749c33f1d255f3e32284a70952560c71657cda8264d72be5d4f7132634242758d80af9312ec25e9050af8f18e432185a2ac1b1a34347960c851f16bc2aa828eaf8b143453257c3896212dc71e97bf895203da913d227070d5ed61a689f69d570b3c75557b38a1e2e3abd6c50f17115e36330973a9d570de434782151d564ecabc2d23d2f1a5e123b4c76925f548f6bc6837106f248f4a34572f894a12c48e38e26a47b5ed4bd682db247a5f0c91e97b52f5a5efcb97851304661d4c58b9399248e1de48d4827d2f1a16f4bd9866f2d424c7cb4e83850d2a069c0a88def055611dc45e926eaf6748f4bda97ad0c96493ab97d7b5247a5eb4bdf978d06f25cbcbd99248ae5f5ed491e97ad04661d6c407972f2f7f0de4bdf97b18a265ec2bdfd7bf2f1a0de4be2850f1dce28cabe2d7bf2f1a3b9c68557bfaf1a0de4a3197b52f5a0b6c91e978d06f25efcbe1c64b17495efe2d697bf2f8329a42878d94af7f5ee4bdeca332f77143c68557b9894a49063329240af6f12947288e271d4a5b12bdad78d06f20dd44f257b38b7616d45338ec714d15ec6285851114815ebe2888a46af5b0de4bc68a0caf431464bd057ab8ed61d84943831aaf530854167952d1d57469470e947a8dfb194416f8eef05ee2e943a992470eba2c5c3bc951d25f60e1c1c282ad016a047405480ff250e1bf42d88eaaaf4f1294705852b10b55e969ec921d033e1d4c2a691a92b715e8e501850f18115e860cf946eaf3f14ac9574feb9df6047c7f54ef3823a3bca971c38725c648d2bcec365053d267e4cf850f11ed5e6e46f850f12355e66639850f142d286ebcc8a1f0a1a286abccc50f0a2a329abcbcc970b763312515ca2b0a1e3332bcac6892a5e15741eb9605246d5e4e102821300515e4692b859904760bc2bc7c18f23955e36295868d2ea5472e25291cb09615e2e0cf963caf134944985969c9fcf19347f35785af0a0de453757878a22572628a8a6ca80f501cae457858d1a0ea2bc1c1a9070d5e068d48ed0aeeb2e5428989e8ae07194c2f39366adeb2e4c4f381a916a938be7179238a7fb4ff46698a6b03462692b79c63909ad5a86b509250addf05741c35405a80a29d2943d2fb06ce3fdc94392c8adb718e431f86452d0d131624d852309893fa62428fe8ad8b036c0758028a953194ca5456a9835a5dd2a1bc09f2e05390603b8e409d0b02947425329839a5bca236c46d26514a4e3529436a0831a948204ed786ea3b5a878d29321e153961ab94e4803304c400c41e183c25bbab18c09b2de91bce16886f2aae71994b6d52eb82325aa2915c4bb25d51ff61a396c48e87173cb18472f894a1ff22e0c63b0c66168434386850c3a10dc2d1822f032e12341fc852d0f224d5c399878d00ce4a843a185c10f1e48ac39740dd86ee0372235c46b2ae5561632794509ffb1a247fe52078caa481aa7dd58529f558b608c962cac630dc4b1854258ba25092a50c2ed29415dfe67e851f1a15426684c825caefb10cc2485237809e48da0afc09d02bd07060e080d2ad9b0cbc1e15167827659f27cfc04f005208947b9c3d729253a5e04f8e9700fd3da67b496cd083210442058f6a9ed33e7c7b48425083a3dca7b4d16708563da27cfcf9f22d15dee34e8548ac1f18d4321863b2c1d5de607880df27054a7e1dd929ea7fb4ff40d281ad144d4ff69fe895eaeef03b47285775870e4b8cb9b57738baa5372bb8c5cf23755dbe3b0831a825303ec094576d81f6416abb5c0fb2ed5110e2218b5908814efe24c93bf06695dae16f96a2aed30de4738576781d60f6c25a57658d3a19fabb1c2df21fd5d8632a838525f21a5abafc19b1c895d761e984b0aeb7039c0a44eb19d6219cabacc0c92ac55d262049748a7eb))) (q (ReplayFast.packedGroup 6 0x1a84b1a893d1a2a139c61e84a5246639447058b390192216c16c86cb85ee14643658752a13f230c7544ec5a48e1daca1a930f23362b4c0f782610b9e0de4a144ebd8fee04743ab46b785be468c92a91ab1c5e3ec4402880f08ee1dac3bf919b06d20e1415586b69a2b1a8492a978b1c5d2f5e0eb8bd7177a34545ea96a9209224ac9128bd09a2b0dfc5d586a12c6a610c59183631d6a4e0485b84a51ca2032425887e190b61464b5045e384ca4eea0ebc1d71a2a075caf642b181f6148c7f841d78562075c2f193b10b6e61c22f1c2b12fad075e1588ebd1876178cb859235100a1dac97d98a3246a20143b592fb248e0b7c0eb850f02ca0bdc5b045e397ae2d94a0487e085630ac4386982f305a178c76285b730ae1a94b1a89731f161b0c6834ec5b0821a94b1a896d1f163404361c6652e75178e158982f305a1c3475e837f0d8616dca0382df0c96178c07392250966341c68984990a462f76774856b2aa9178e1b189731d6a3e2c2f18d068d870ac43868ebd0d862f74a0098551a2d2f765ee80e7244a07242599635096e18dc32084a71fa60134a65823926d92f761bf836330d23ad42f1c4a50cca39443978e0b2dd2037caf597792fd65e44b2142b182b63af415885e31d8a2f74c3181d785be194491a91af100a200c2f2876b23521d748cd92fb063a0c6c05a81d7213d2f765ee91af0bb22f6a762c37317ae2d943f09249029603240c081cb3081178e624989d17550ac60ad8ebd306e48d44028803248e1dac8d4875d0bc63b1432882df25f60d9c18e831b056202d40eb91af269611dc84f8b6919423d1ca2f82630d6f02a435b509fa6964bec3288e7b09fa2d84a5e826e9d8b48d4402876b17ba2c8c84f94bd24925a740cf8a990192052c91745e3a46a200c3ae91a9189222345d58b39185255b432891b52a3a4d747a3945f0bc64caa75ed88731423af43868ec506de0d4c1a898750b6e25cc7c58d07094a19942588e510e5e0384af594f907f656d2762d8a1310e3af4762870d05be1944c219875276216dcc158f2130f6489ca3793671dd6089c28c85d501f212f485c8d06b0f7068cb598972b0eb610cbeb4ebdb142610cc438ebd30ea629435282df0ca248d49a58805100614643b591a90eba15342a492fb1f1a062cbc784fd19f961d63288671102e20143b592fb09fa60945184ebdb142610cc4398751d7a28ec65096b330f53af675e80ed246a4d2c402876b25f613f45188c972a4625a2c52d34b0a625eec8fa4ebd896612dc32283c70ca248d475e8805101e07bc3b58a190efe0c3c97d8f4721de0dd40b089c2b0eb5accc3a58a39476054468958a1b0865c2ac43cc3b1756194462198871891627e35281cb1d3d627691a88032352194473d8c46b10f03ccc0b84b703de621a8fdc6a523f5626e3ed951c9e430b7c32591ab23463aa44028803101e49543b5875d0efe11dc8cd831b070a02a479046c3b05a349464d91ab2346181436156e3857a5b8ac4cc81b1cf55d7ebaf9040b03360649a55409a8123432c16d82d17ad625e0e481810322050ac4ac2bd0709427e5ef92e31779414e8298f610236427ac49c35b27a9624628a8cecb11f418c1b3587db04a61f2b0dc5552c356236289896aaaa30994aa8588b95a6142c56842a38aae0a8ac42c4e7187942de5918a99175662140fb90b6b11361c451d5887878e3af2c42cbdf1256469c5e85883894a5652c40d1a10965500669394011a2d61fe0d19372b0fb28c42868a2cb0f734cc4b9952317b961e624d84fd098d61de5028513188161d66938c9b146a25b4a918bd6b0e7087428a851319e1087651985111459082e1ba84b5301a12a4253821d041600a261dca050a2a30eac38c51519f161be67d85151479286650c986d8a2a324a0aac50702a95926b248184b0b312cc25b84a707c261640269648b0d72dac48a84e716bd61a6693896d09ce3402c33ccfb0a1a3452c32c50d1a1d618e689850d19f161861e3923f1c71609e2738cec99e7609c679585f97aa14445e757f3afe63102c2ecc930a223262c24c0f30966605c25b84a73091616ea2a9222b0b348241f056ebadd612c2c2bccf90a223472a87d50f16c5615626f9494a7b74f6c68c585399f6144468f585196c6613e2888b5c837706ec0a44adb95b62daac1bcc431a4e349464d8bd7306e2d92c26c2392995612eb83825ab093014c1f043ef83220fbac17d82f18953a4e0798e92b08f129c2585845aef2168aa2ac64128a92b6e0fb8adaaa03064ca80584381e65f3c2595635ac6a039c0e484b70a9a01340ca86a8b083552c68b583f99e260f62868d0ab077068c067931eb0730b7c97d8fb1070e02d40b081570dd6145ac1bc65105b62e943f0945f1e8e03240a582bd033e48bc56a5835a87a2a62c19d43d175560c60e4909cb05f310c2db8c48b05b2f742db8bdeb05732842db8ca2b05350f45e757278b9e5c9ac13c50d1a19609628a850f19dd5f2e3f8953aa7b7144467a446d88da5f2a7dacfb527b53bd62ac8ef4b0471a949095821875e0f3a094c4e702516076c0e825a9cdf1a8c737581f81921264259581d83de4bfac0dd63b06155bce32296f2a5971a941b992cab0331464820580db01a0c3ac07c0f3301d605e079963b1c596056b1d830e8af315e4348536ba6d64812c09c5d72a75604623383ec9d63) (q (ReplayFast.packedGroup 6 0x148c24d833701f220829f7cd2527de533651194b38a1e33129f7cd250fc24fbc273949591de520e2878996a8530b9c19f92f08fc3560411d8667069601bc94e87e080db08ec33382e7067e0cdc0cb806ca53b0bbcb2f4de79bce4c3a6e3c50d23e13496692866d0e1a0424325929d1b0e371c0848da10a4650a44d784e7234e491440185870f62131294ec5b11b060e0c2d88cd9253a50a60e4834b00de5d6a94ec9ab09ce4fba692c10907064a746c38d25135e50a48d34d25a53a361c08480d71a4a138c9ad9429900636848d494158a46494294ec1090706042494e8723282a32e48d388032b263312a0ac109253a1c8c9f7940989ce4e7e6b7850d1a714a761a5985b2ebe035a1c1c3452ebd035e1a581c90476199cac0806f0292038cb1080d7070504260849496a38b08f4b1c4f3d80de039c79e41098212387e2888d5c821351ac749866d271616f4084954b073317ec8e24109821251ac94385bd253a387a084c3990b6216f4a35941509be50240e3834702124e7c68054158cda4e2c0e38347021250529cfc23b0cce0dcc0e3834700de5af412d82cd23f6190431d8565168a4e7c0718186a3f708ec8fd54158b7a50a4acf41098476199c084941501c601a409f5429847650a40f7825b00de41246805429a0925ccc630439987325006336938b8a2247c298dc51112f94a1e2888d389d973b2c1c243998b7a51ac1cc834b250d4a4e2888caa873316f4a358399250f4a7498d9293250d4c6e64d96a912d901b611d86670666580cac0962100da1f86b5e825b2f260b521ccc23b0fc20e64911946a8fc316f4a3580d70fc2326a06bc23b2b0201bcb5e825b031a064c16a938b01ae5e4a94ec66d280213b426f898b26364652949d29d035a4a4aa04d2251b05501e2858d9ca7df48e4407877f235a4cae3028384a6375de4728529da35a48e4302931aa52741248d6898b0baa4712943d28712b647142769324a50f412465c52679cf6336a8fac06f01d247d292ac2e70e8e3f1405d8336a3f7199c37651f5a17204040145195847654aa85cc237040e096a074c21701d142de68b85bd1b69427e28f84df24893f16ac196b09d8b14647e24ebd89565652693ccf70a2a28e268ac2d925392f76a598d1a95b7478c3184a2d86b65d7a4b4c35b23f51b961ad86e491fb520c72847e98eba5472365c21d30de087436598528f9307bc71646cb91fa075e10e9853043a61bc365821d16d6075c3508ca318960dfc5ef82df1a4e1f24b1a897506c63ad4bb88adb1d791f260eb837f0d961a84b1a836322451b2e10e984330dd0876c12821c8c57621449e421d83ae18ac36587c9146a281410e82df0ca21a8c4b4851926961a5c7f885ad103620743b5876106364bec8cd80b525921ca494b87e9145925a694988e51f165d4c51747c98c565c2a365c62b03ae5c2c4b486cb30ee5c245ee8d150f9206a4bdd492b82a2342a3e4c2df0ca20e1c971946f1dd61f2491387790b5a12f4b54892a9a2b0b7c3288a33213e5aa4824853926961a5c7f885ad10365eac40e4bdd946a345c0d48ec48d9748e49e386cb100a203c3b5877f25f647d40a88c972f06342a4b4d70b1a2a30ec50c86a10a5e1944beb89690f92067c2a685190d2e2f7440d496985be14bc328909f033e153428c934b0d2e4c1c7f885ad10362074054811d0ed61d840d8919b063625a438a509f85be1944971946f26ce3bac91385ad0a32175407c84bd044e28dc85c8a2e9d8b50243b44d158d4248e49e388050a321dac76292fb1a2a5f9a762d09f18512f763b5816125f52f5e350854c8f930b7c328838725c651bc9b38eeb0ed2489c3bc85ad08ee12f40a8876b0a52466c3e489699da64b22495c76b250d1b2e6148a0527de310235bd267102518ae35b837303ae2f5c31586cb125625a4073985892d313b428589689257192c6208d1705be24ac5b18ae31d8a2f74b0d875f1036394468c831b0d2a5de4568c2270baa57c2495c0f306a639445ee46cb97aa46542769225125518ae91c88032352617cbf990b724aa59943159239100a1dac5b09733287e37bc0f786cb15a118ae91c88032352599416f875d0c960c6c11391ad100a17543e9864b1a22155c2f397390c56343a92ac2df2472200c3ae864b0636089c8d685d5100a1f4c68d85570bce5ce468c862b1d8a2d8a315c0f30c5607bcbe38e2ca16f48e440191a91a2e59946864bdd92d63e2c67f4bd78d6e23f60eb904105a6066cc4f485b9bc612c2365c2610de51ade5eb90b70d961adc64c9049192a48944a884ed24aa147464b46b785be19443f086b710b64894911849911fa543c7778bdd26953bbebbf851d0a4633fa47ed7cf2445216e2368e51019203cc42d896b122a5a8429c931e90b75aa45b18eef023a4c7a35bc2df02b6468c71786b71f6220140cf81152d52491c3b5970f06d20ddc07995628fc3345cb549049292a25b2365cbd7216e0b7c0eb865106fe1a84b1a87e112a23e2c64a84a5246639447058b4b01921b2c42d47e18d420b7c3f08d1530860d8c75a977111fa12947288e0b0192216c28c8ff128de5a8408e891491fb61ac99588fd12ce07dc3fb84bd2aa94cae16f8f8b159e07dc75e47e192da3e2c68084a5246639447058b6501921f8285bc1d717ae30a485b8c41209230f4912893d262e533285bcc290ca2) (ReplayFast.packedGroup 6 0x14ac6de40d7a32a19041fc9278800719b400180d701d65b7c07e88a309c661aa451c003264a228a54dcb390b762d0206bc2f30006035c075945512cf12cc2588fa9290903ae001834b0476199c94e80ea81af08eca2a84b309625de406b492b92ce16ec4c548a38476199c92e97c72e4a1692034c2cf2fc9000e0368069000604fe24686a10a92063c72a412f837e3952034c34505a64f5414996bd00d22a6c7644069808a0d1411d86672b0249546448224800708ec333800300d250a407e904916c616ec5c940fd96be16ec5c04069800601a407e96df13c903f6b6f8919125501a6ac080030cce08ec1a5929d01fa01bc12d9583027e2792001c00300d204bc4aa8cb709da144c50e95050baa5364922412f800601a48248959234e200cac98cc2800701a469294f7025e000c6bc85bb19fd000e91c880d0d8e192c94385bb12ce06b42898003145d04be824812f0b7625ac45088a301963102097d4f728aa12cc06496a518e9000ea2a84b301925de4926812f2cae0b5c0018e989a4b01a4692906f20e23e4284fca510a2a34da838c66d0a1653ea837c0691a4a19bc26f84e7134226942ab8f132a0a25142ea9553132a5e24281929a9a4b01b4333823b0c9648e4407877f235a0e142ea82b727c2168c31086412efa10dc12c81ef28ea16a2495d3252a0901a6034892b292216ecc2e492b81fa0d2c11d958100de04fca3390490a262872034c0fd06963494034945524463b2c8378a330326066c620892b1dde41c2837d0490a2628ba765c4e90b76522a034cd2500d203f2692c0fd069608ec03796bd04b60adc0f783850ef2491c17d80c918c93226176837d066503f61a5823b020a0cc2034c34b0476437c75d8667253a044c1898c8900d24e0cb2b96390786065cb6d8193209643dc07e906e9a3b1d2c1624c8984765af412d82b703de3b2a632c18d029104fe333818d020a0cdc09f80e32c410426acf8b9280db042403685ad0b6e19b48f9896d8a1a369a1ccc34b00de252c0c7946c81a30f4c014406d80da08ecab983991b3901b608485ad0b6e01b433680d112da29ea068c06d0212034474995de81a304242db806d0b5a192c6c58c65136a139c0688c8898cb04242db806d0b5a19b43868d1d069601bc6328a7b0cda14548f94c6583925d6a068c0d126b518a627391a701a32014401924701a101b6314806d0476199c08485b728525eca314c06d021216dc632806d0212192c31484e7019e16dc927850f18e118a631481090b6e1f8403646298c52347403681090b6e16ecab198708c5301b408485b70c5231962878d748c5304242db806d0c52319427387e098cb04242db806d0c5231942878cca98cb01b408485b726b6203c3bf87e1129b068c1c347e18a1e2672314c23b0cce0d2c94e87e101d7515425984b101d64e0c06bd657077658e2036c23b0cce347408485b700da0d1431480d7070650144f5958124a918a61c18a5881af035c03683451a3a04242db862909ce5d7c47a462980da04242db8d1d0c960e0c50a8a6309361ac4402923881af01b468e81090b7619b4ab193b1145a3472036cd1d021216dc2dd806d14b2341cb6f80d7170a18a4a8285d50b6e35d44c8864b0b6e32fc63282db26ce4c2434a81230ad6206cb1596a08c5316dcb6f8b850c9619d44028803248e0344632406d821216dc84f8629280a23d48d388051006491c4a6806d13d525362db88f509ce193c0688a148c5304242db96df0c5224948d388032b262e3a314c6290211032e27380cb1c5d18a632785b70c52139ca82899d0baa126ca69881b129a1ac692382db261e15ac36846298c9e16dc9ad88051006491c068959318e10346927981f1a49032e9ad880f0efe200c8d48805248e193c927930f24a20e1469280d1019607cc29386950c521274358509fa13e04242db87e12809427e68e80d730b53496987856b2d25347608485ad0b6e3474a008dba865308dc194802907a65b3421f4d1d821216dc2dd8d251a3a341c84f85132809427e11d8667213e51542ea98450965349608485b723f649cc6928667047656049ff8d7f134e193cb01834524aa31ecb388b96ac0716dc4d3974f19a94ffe2898d24a3f7199c11d9581069601bc94e96bd04b65e4c16a8667047647ec32193feabdb0cf4b674d25821216dcaf68d249c6f0f6c71b55ed8bf6541611d86670b464fbe320932daef212ca939d2731afe139c4d3527389da137c4c851f5aa0a2e5a85cc5111a7d3496536904914b113161a5806f038651b2084c66d021213148f8850d1b4113166928109821213146e3c23b2ae6367639783e11c1534962d88d0d8cda371c6ce44c587320422074c5230c9e46a43d8932d0b0e131206cc34b00de42e407491f5005203649394ae981c200a2084c1091a4a291653a8a358a1e3682084c5b102123494538866d12db14548f8482194ba143452241099a4a552c32793ef0cce16f4692866d04760d140848ae9146a60bc4b698692ce22d9417388211a192ba61a2823b0cce560492a95ed2f5a2ba4273948295d3580c5748c6aac07193c16d966f290557b633388ef14ba139c2918821248a1754be34109a7de16f469281092fae558e333823b068a4a740e6958123f601bc320863b04b648dc0a453ef9a4a4fbcaa5ca532a57143c6b753ef8b7a34949f797d69043)))) (q (q (ReplayFast.packedGroup 6 0xd04253931aa7ff16c44f4c51512fd25be69780e90b7a16c4001896f07ae596467a85bd0b6261924b7c00301d216c42de93e913d225ba9f4d455096134be07485bd0b62040400191fb1dce382c1ef83d719ea5884697936d0ac2520434392be9a5f145451b40e9820234bc9ff80e909ce4ed669f850d1ae903a608093e900060f649ff93b50c9619d440194291b1a03a46d55429900a200c8d487e50ab250b4a2b969109f631c2a0ecd3f0a2a2962a00c14b1e714ffe0018ee727d304049da85b530c54f8628a8d629a5f000c69793bf87b24ec62588341094e12a498d53ad87b201bc9cdd847257534be9cd93b102024eb4080939b0bea000c1a593b50b6a34bc2f393bf07be0f5cae591350b16439411b83e6a77f000c4f4c9e904360824a4953b5a73604044b6c96d1ac527a62bf86410abe27a29d8c0031dce0404b9793ad936a16d44b9539b820247ec001535b84321c1299ec2cd25953a6674c868f0e094c6e10d820900514a769999481043600a28fdc5fb29b90f9e8d088a287ab066c2a64341ac8e15fa135c57f0682157c2b08ae882172794b9990b28203000c2e6810104d60f9c24683d5021643de3509668821717349c486672a5e08ec126810a84d7000c2e6952704d619b46cd8087059e3aac9d64c4395d25842135c003020219b46cd85cd1d3243dcb29826b2c8a52048d08c4323f612ca929c50f0a2a351a8fdc6a12d8a59f42ff861f06f6090499e8e58a1ef1734135857d0c7642be1bd8e589887157494d96568217042c19b426b86fa47ea080c0030b9a09aca409389003a0f648d0950d04d6000c2e683d9239a4e2400e9481234242bc0808c43096942be135800307aa17349c4802524fa0f64705952d257609442e6857b2a5a4aec31a965a9d33520419f82e7043215f4186855f15d13a4e33496629c5f53d40d181a9134509ae001866d1b3661cc13580030cda366c2da87b38f665f026acc51319a1310e05d80f7009e252a4f4c5612fc1252e2c1857d07be38d24a4c2d31cdd09ae00185cd0cce51f4a97855d00a6252413594f72ca6532c11e82450f1e3a62135c0530aba199cb2994cb2c4208f474c802923425b149d0826a9293000ca3e952f00a615742e692532ca61294b1386852c1201c411d933c898b27a428a8b7481b32894036c5151959000e06c806d027e000a065c5e716ed000e036800301b22b5494e84c50196252c4a44ad5859e173cb0f494b8cda61a427785b51355252600190f701962524749894b1ab216d45b28ad518ee310a6accb0d173631fc63bd239101e1dfc402876b2e6642bc1c24c35995614346624949819603640368003027e2522262c0cb01b2000c03684c5234e31dc4a4c8a70b6a5f5a453ca710a2a3562065c0d900da1a8487b80030b5a38bc74991a7253a192c0658069091a152472a8519033e229c4a48c3509ce2e0c96ecaf31b1207dcb008c62986b4914a1c93e89293248448489b303ee58044a448a7a34e192c2d6895d19762d5c3148c34819716b445885bb114e3274681896f16ce032c622529d81b24a6e252979ea34f1a84b1a4e2f8b7616b406c800300da04fc64d4d21891a5f7a64dca370a2a33d2262c4c52e5d01f6477897d00fa241a63bc48d18cb486c5ac8e3c929733642da8c9a8df716b46dc8b95160a31dc6a881f70df520562dd93b4865313b426f898c81b343dc036860101b2252c3268c65199e34847498b930652268494d8d7909ce469c402880f0ed61dfc63a97331c5e0e148d68def0356179c40a529b9ca231d406482330ea636cc949d1a928390ca606c8c651a42252c2da8d1700060d2c03780e7296a488c36a83289a430364a354c659a42319406c880124bb13b498d524d8a22314a632cd210696252c2da80d9249a4974073880109be340429693fb00de3194892525da49a036492e84df2a564b9a92ec8011a41493600183992e5d348606c90f72525252e06c800321ee33646d896a9135641246c183991296348428c84e9278d03662d6800301b235442868d9481b303642d68003249a4956276851112fd493640090f7000616b42888cac919b144469d47b38a265eba06cd24d069601bc1cc85ad0006036436a88cd0f665f02466c34b00de1b542d6800309be144c52a87b381ce52d419492228667334426f8cba81b349340368399000616b445886010666036491c8805101e1dac3bf880118ee23346bd8e2f278e5ccc6f78385235a149c0fb82b31f1d0366325924d069601bc1cc85ad000603644258b9517062cc428f881d0f66039c9118149031a4efa06cc9e501da03641e992dc866743dc92685ad00063344a32806f0696039ca5a92230f1e0ca60a2814907b618dc32284a906520634199524d800616b42dd90f7193a346492696a912dd493600185bb0b5a34642dd85ad00064124b978d02a3f70d1416981c501a547ce4cb850b134143de87b80030bfd43de1be90f6a32b52346c950f7868a01b416986a31f4e187a74fd4ad1a3517063518373037a3a7c30b85c10c3541c60268186a0df09dc0f64fc38d1e5982035c06b07b610fa74cd1a12c4d371e3478fc2854f5e141534dbda8d616ecc394d258c82158c644c4b315d303d457448c38aca19042b188a3ad8a12ca3a6c6410ac64e6c07ec74d0965035e46183868007000c6e3800304760fe49c880d701d7) (q (ReplayFast.packedGroup 6 0x4a72a48c55d043209ac999948d87be0f5c34796172c4a2ba4a06c23920dd380e0858e03000616ec2de810b25ca157432596b327620f7c1eb948b019219d44029325248e5032a45c4b31ca250e2a06d3392de250345bb54398c6e5006c2691a0a5cb4b946e553ff8dca26ba691c1c10216484c08585bd1a4613bc0e091f911eb260c28a88f49d97039ca1c84b69c0716f40018eca9a47042c2dd8d231cb6042c0e08e030b7616f4691940127fd484e352849324255006a008a9596ee2a54a06d215168d50060e5837326724bfc06481ef030e3854a9853ff8b7a042c0e08e0306e6072c001864b18462aa45998bb9249e19d4064880503021daca004e039c06396c08585bd0382000c8fc8ecba64a3b2c99c80c91ca24ffc52c88f51f1628529ffc6510a2a3e6c4c1532597da145450051f98d4a124c97e4ecb96f214544f54e03821616ec69141c183823b1c08585bd1d96138c27784e91afe380c4d351bdac3a09aa72dc26b1cb647e485bc3d705d22ba2765c10b0b7a000c3258101161230446df8c7b04ca5a0c33a4e1f8a222fb2701cd55244a5722495c37301ce071c0c3973d0301070608585bd0b76387c85b410b82163b1c08581c10d42173c70182cf0c3e17547658205042646848de892b235946f6001837f114612c41dd91bd04a246b421784171eb946f61bf911d082e5032765c6a100060dfc16793252f4e19b476591bca64b08bcbfd51bd8dfa0d8ca3d823904ad3b2e16791a71d96009c010808728f53b2e1fe8ecb2a66378c73a4ecba8f65b1470e84b69c071a842e791e5045e07141ea41c182163b1c08581c10422042c0e083750b9e0b3c9e293ff05524a840208258953744c420d8f528dfb0d8c152c04104bd070608581c11d964c9416784910c4107062dd810b0006070416785cf04fa19b425c923d291607bc15284e9237a333c6058a67172631d4aff86fd1c0605743ab42a58cda000c91e948b040a1294332837f291a0d8c73f8eb50ca25a1c33a82a5100601043ae825d044e547418d82df1535523689182432ae65b14728548b85424a8412b825906c604ec72841c18382042a30ec205042609ec04382a4838312449c3410b82160704a3e83df0b9a594c3368d9b1cde187427184ef2902468445189770a2a23a230ed52f0b9a1a84a3e8e6f264a1872a41c9df0a1a278aa3ac00328c714542878be29cdf1a84bd3410b8382042c27484e30cda39bc6cd800328c6427a9eec51327b951b697f89e4a8c70dfca3e855d2a5e1734b298665045e5fac7284f1389de13a4789410b838254bc10c952f03de19b46cd810aa7bb14545f24e6f83820b4c2488e6e9b7b036c98d41c1a7ba07048d38dbd1257138c277892aa8a736741fd95ea9b7b000c2dd8dbd27ba0704a1291a728a603cc91997cf096a518c1bb80f328cf3aa40cf95daa8c7194433a88030f62256c65c92072f2d514e6de85bb27ba07048d38003284a194433a880f0efe200c3ae9453000619b41b185bb0b0a0e1479082b72b8a089ca8e8b40a8a7194433a88050ed630caa12cbe70a1a30020e0d3dd1b7a46f42dd85850006070473f86510cea20143b58c3328c6514a619cac719b64d846194e7f978a302cb548932838346f40e085bb244a50948d585d52f9e556473f84b1042e53e4ad4530b958e336c6678cb918662cc49859360a84b000c5518c1718162fd45d98e7f1662099416b969910350706001837f0b7619b42c294250ca219d440191a928a62cc40e083632819518e7548f21035a251aa29cccf1e4231d29eec5bb104216ec7a4c51528a536f69c28dbd09c613bc7a491bd234e24ae361892aa37b13a427785bb1d9648944d04f499b7a13bc27191bd0b76000c9ee851514a63d2447753dd9a7225f47a4c6651c1636747a486892dd146f627485bb28c536f62dd91bd0ca219d4402876b1b7a4f7454854658a1a2e229eecb7726c22d026decdbd237a19441b9949d01926162926d24d18e946f62dd80031546192c5968c170cea20143b593dd176536f62dd91bd1b7a51841699465264a371aa32c6e5104219447cd9482a37b16ec0018c4193f614545f3493d98822eac8de893ca8731a3ca0fc1c92bb54f1e3a9875d23f9187630f82410c3a5bdc2d24f8fa3563e3c9e3540d86fe448a7c7c5ef2346203c3bf91ab08ee3aa47c78384a7ff08441ab93c52db60c22691c0030cda08742de8d2325cb30645888c83242b468c7d8d21526c11cb6054956e838316ec0898585000648e44028803248e1dac3ae941f038246b4a12872d27fe2a6a396d2ff2a3a0b64a0692e51f621cb48ed9632a84b2ecc5e28b2d18ee2a8a0e0c35b0381507e2de85bb000619b46918c1916224d8464153ff9e422d520e0c2d303814fa65a9851116994eb6a0f8258a69b3aaca1252f78096013c0c352458aba4bdc1dd94ca9d330f7c1eb8d71ac424afc2528e931c690406288850b19de16f46a540e9818614442868af88007000c9df80e90202000c6b891fb16d135c610c8e9896d32da42d894fe96d32da42da8ba084d7086413540e980064efc0744d2f9a7614346b8496f9a76145452a40e992de34bc07485bd0b62000c9a683d72cb249129a6c96f1a5e03a42de85b127d24916681934d09ce4914687c5231a1d25be69780e90b620404001896f07b247ec9d693ff11e2397425880df2853) (ReplayFast.packedGroup 6 0x4b142768bb1981a16b46054b69a8da16ea358c12f28d65f6c2d68d510a26291a337d3e30bce1624a8e8b76828b0b4c84c412f82020514097814530860404358814524fa2da400181012f7214b41bf93ef0cde19b45d883631232526485980e9224a14c4aa984e7024604647758bf2976352d491183db0c6e2dc485991a10472168c2ea827725da4c225b4c10124fa1ac40a2800306e623d4bdc8919155a0324074d0b3296e08cc3ac87530f9a2c5c074936104ca3ce4a75949b0f2a140c5ff4aad896e3854b2446b1828a610c35849e981e60ddcbfe830b13970f6c1e996248d63040493e81450b0a18043588003138216fc4e593e91e42200459549cb800603a4b999239100a1dac0fb8c77186639fa2dfd239100a1dac401864b244612645b894b7235a5a4c16d85bf06cd2706926896d13824fa4a398b3e938348e4401875d0c960b64a1f96d1157221647c78aac92db2ec42888bac8377039c0dd46b1800604040a28ae32f72192c33a88030f62201493e8b712166493c06484b309321ac4a558d792936364c90389a08a4b1294af544d196ee07dc97f930f176d12ae25595ea862f1914af54145820204fc2928101062e51a400185bb028a51ccb5c94730a2a25ec0d1946f1d52146427384d11a6d16ee9ee85ba828b0d5c03780ed0292062c0a2481598564d846574525a70a0c5e080927d0202000c29289e5091a39549f38317033e146440a851513ae51bc4ed4815964a51bc5a645bb93e614444fc45258a4a205408080032dce16eca66946b091a3954bd093e6927b1464a3745bb820224f42468e5527ce067c28c85bb28de270249ed4590546030c28889ca902b0404001831728d65f6c06189f305462922292c1010a26145406194750a4a123472a93e7062e067c28c85bb28de53322ddc1f72aa91496a3582a31aa50c5e3518d20820304042dd83170cda1c3448685bb0a4a04042dd83170cda1c3410c91bd0b7a16ec2da88148b770c5c2dd866d1b3661222ddc3170b761734a4082192cea19042af8c888b7716ec0808c9b0b5a5f5a2ddc101062e24f42dd896d0b9a086406e96750c8603ba4b6c317020224f4c2485ba927b000c451c3750b9e4f1410882cf23320aa412c825706ae01022ddc5b50b76040400188a70b9a228c262851513fa29e44e792151421230e28a947e8a7b193c3288bf6898b35844f48be8862f131418b853d0b62618a29ec101062e619467a4525820214f4c4485150b6233d2262c4c514760c5c29244c5b0fa0c5e08085bb0b6a0c5c5b48b9b2c8a1734b29948126da16d426243178b6a16f4080831712d9205608093e114f50c5e08088c3062e2b542da85bb0cda366c40a4317918619b46cd88c3127a469c2da85bb0202000c60a89ab09de0c5a49ec8c3127a28ee2e696532a4e385a51ac50d0a2236524f4cae5242a315249ec5b50b76040440ad4071029230e08088c30b9a24f4451d5272ca616d427794812342228c478c9e911e124f608088c3127a16d40808a35148e143452f4a358b9a549ca4091a12ca6228c08086511f3627a249ec5b50006235e4fe851517d1230e08085bb0b6a229a29eca370b6228ea18bc5b50b7604045868dc5242a31fa085c26505b2466c14c876d0ed60aec90687610ef208ccb5a831d070e14f461f410182023b1c46141018216000c33686cb11ae040410c8a348203000c49e866d0202042c36588d71cb6348c1b1855d06fe320c31b84a729965794af391b7223e0c5c87a4c839906042c001866d0d9624f472d810111ae348caf182d906c619449d884b307ae032406f82f70ea61d7418d82272636612a72dc93d021619b400188d70d96157433284a51ca21cbc705922506fe037c1eb83631d6a00a4bf58e0da4ae590a641c10b000623665e7850d17a5040608588d9020124f608580030cda1b2c72d893c946b5874a98493d927a236490988d682030404c1f493d8216000c33688d72fe628d45ee8651127a23d423686751f62622a49ed85105b22f749128e5101920bdc3a9875b162e203c49e93612bcd28d646b810b00062364909985e921b03cc85d9817096612a48df48f586b624aa46cc66d1186366c46bc10b30f9230e08585258006069a0e0ce511f5236720d3c66d0439042e2dd85bd0216070447a88c309c613bc763827d0006192c6e58c1911b2235c6c389af247a394491296b327fe0324a028b9d19ba48749ec8da10ea6491c0d391a90ef24f8c292955f0709230e47a8ec711ea070408585bd0b76000c60c8a3514ea0de446189af121a361c8d188030eba5d8c641415d9d520574b4e4e03b09654c2691c55d1d96488cb2993332a4e18dc9b681db2995292e6918a4b0a1a298a691c5150a1e352a554c51527f2260a54accb10a2a28a2486ce512466032499c8b9c9187489446181c92446039c0c384a71c1a50e247acd230382042c2de85bb000619b454a84e309de2aa447a929d2f0e5f6448689b93086099433284a51ca21cbc705836306fe037c1eb90f51d6a07a401448f5821616ec2de8a9509c613bc554941d11ea4ec41eb83df0aba522cb6282390bf657c2554cd87135e489451a9404952b000c69185bd021616ec97294910cda0704701929d06c6192c5548a950cea200c3ae82d925fe07bca98984b044e0c6a554caa917962ccc63b8bb8a53b3b2c91196530952))) (q (ReplayFast.packedGroup 6 0x2b9a72dc01510424ac471cce1f14c214345244e1f8a1e14546a44d0d802a0f1c2dd946b0ca23432703cdb1096212dc32086450952129c07a80292b0650326d8c3db07a658946c28565040e50326c2c3db07a62ba4c4048dda42a4bec7548161138e5d8c46e4d0d9d7252ba64dcfd1222d31fe11c8c7585aa095a606c0e7245d2feeb038e7a970b062cadd40d1b016603c93a82e907b60342151cc0d0a222fa200acc9b002a0a8c00185b72849005664d82a30b6e005457ad4ab292d2706ad095a2935f4e2c6d846a9941e144c63a4101a80e36c200ac101135e0052263d4b503921aa200ac10119360a8c2db84c7002a5ee4a048722898f040464d8651054616dc001866d15ea5ee473f8b851cb619d440191a9098e0d8c4e095bb0ad63612263c6510cea200c3d8875d23520404bdc85b720821464a7189ad098e36125c2c5b73086208257acc9b054600562d885b7002a34324e0d541135915ae2ec91aa888f55045bb42a3802a000c70f862915ea3bfc63f8e1f054600540808e0701ce489425b922327de0f6c24c8637234247d411c85a30baa15ac4e08b8517f6137c2ab8d55088e36622b5d2ff1c7215ac7a6d4ab1b69381e336938b1c0d3bfe08082a3298a31fa765c68b0d1a0a8270fc101054626be72d81c9296a039c354c3db274e064435442a3802a000c151862919360a8c00a810115ea387cbdc8e511c0e49fc4d780c909da4ce270fc01505462bd48fa9273170a387c07d86510cea200c3ae8e529c3f269c288898297f736fc2888d66970b42e46bf4af5820231fc07983772f9e12d41ed83d32c2e081c9b646299c3e3042151cc7f002a0404001864b3086326c15189391a462ccc60c97b917f618a45dc42a38202005464d866d18fe610c1518e512f72032493f91f105b2143417b8753248e46a43ae877915ea3b2cadc8b8501f2394a5c2d1cb0a96067c1c34af5a08214646d594571b4d0a8e00a82a3130614344ce42a3800639fc00a866d18fe610c15183632b764ed2151c01518fe610c64d864b0d4a0dcc0e590411dfe139c6c68d87170a0a8c57a82cd2e093bfe33a88030eba1ec49da84c7a082146407d84c70c5e43fa775c5e7235509ae1ec826a9d9733742d68ce29cff0444ac584a90965362e6c385ad1b1529d67c58d74935f4c344d74a1587ee10fa4e9ca0114fe274c9b08a1493d327a453a4e5b82024efc63f85b710433d244104e178d4a4bf2703cdb50b5a36ea53aca7b0b5a29d2691c003183216b460f4c9ba77e0402521c50b1485320ea328b7292d30dc4166896898ff00545254b9581924ce24f4c5b10b6e229a4e0cdb509be361a335c6372a66468230ec2d91771084e823811f1e9901ae8d0806a81d312c4bdf84b6802b0404074821306ea0054079853d84160f6c1e982112c2d005600180e9002a2704109c0e9002a14f407482cf002a173c08080030cda084c1bc8b0518fe2e52109c10101d20b3c00a85cf000619b4bd489e9042608148d0861d0d1248f42ce84b3241619acb02461d81d219b400181010b9e0054167861d13d32e5477f9199053e08fc00f8ed88d6316942d196f71ce919be1ed804f096d005607482cf0b9e0054a9486b10cde08449e286fb2db6602c1b2466f81d2040400a9529059e1ac42e79387000619b44f48213040a381c2e0c0bd26d916768d0806b01ee00a41e992d080d71674259401581d20b3c2e78101002a01ac1b893d531261a8c2df93ef23721704319950101be112c37d82432afe5e4a2dfc371059e173c2df866f04f500561ba801480d70404074866d059e173c001806b06f22c144f48c7f840a468425980df2f2602f61e9949280d7000c074837f020201a4336806b0426381c10291a10d6248f4259859d039e03dcac580bd0a5a06722ced75d2d8901ae16785cf13d23bfcb0682390b3a51ec043836500d60d8c12f4c3fa7f6465200ac5cf059e08449e286fb254210dc2d280150c2a59e25d8cbb10eb6203c33a864d8ca2193460a4bb1a61e50cc5d94b959dfe2c368cc82a0960b0de404193e493830b3c2e7837513824f124f4d2a31dfd27068cc821127591bee95182588d630b3c2e792908cdf007c102968a8b7f0dc42e794210de514f62ff968c89a31944a25412f8c9a14f2074c1010d6203a42e6968907b2549c320950d1c69042e7d1851d279103a6080813f0d62000c097866d09a219bc1bf810b187e0ccc1b185bf01d2032425b8e511c2a4c2c7e79471223e11646a7433386ee03cc556410b82b6192c089922501ce2704199810b06ee2ab2085d30b28e249345b894b702162c0a199d223244a16b419997cf28e21bea4e0c0031762137c2858bf08cdf1344358812f06e623d45568c3f019203cc2df80e9800649740748b928b7f16b42df890909da2c122dfd2551b720a8c5ca44d18d6204bc30089e90b7e320c91c880510061dac8d4875d308613443378b0c8b7f000c91197cf0b7e27024f4c6b1025e040464d89e9247220143b584d1161a31fc8d685e7161d31fe91c88050ed649349b094b91b652c365868c7f26c23712268c0030b5a134406185111609134691c88050ed6491c268943f26c22d0a64dc00302022ec44f4851101862c945d6973517cd27a61a889e8991317fc3104c83800639fc5d885ad10022f1a5d8c00317611ac6080813f02024efc3584c3f8006) (q (ReplayFast.packedGroup 6 0x356471792cc91af29a45988a5490ff173c1ba8e590fc30dfc11740a58b9e0aa4020860104fa1f840e793fd210642448448f25055a3b5405293488fc3173c72c862d86fe1b82223ca29035a29b2036d4f51c5e01b218ac66d24160d8c18a82151a4a04bc00a867110161f2c316844711ae299c5e589391401111e00a867110061d744029247088e21fc16c96d11846470c3f04c2384fa28a44268f8e90ff09f44408b5b10fe3e3a223c215002a19c440191a910161f2c533844712de3c844784a678ab23acc2eb8eb104c2164c15b829f044e59da316c12f002a19c440587cb16ee299c5ed89ff183a308c49b8bf907d259bc3168fc894cf005499c80c914ce3e649b483c7245a48f44dc8ef514fd48f640587992c16349a916c9811dea2922905c3151887085462150ed86ea49d4b2080f53019310e2e89653234a160c1ef8c429fbb29cc4d691c316ed0c563368015062a392a7ccca79019e26ca533ca57019e263a18ac1a71a4a04bc00a867110161f2c18a8a671832305460b865917e9299e0d3812f002a19c440586c50f9620143e98a67256257845f68f9917d1299e60e8c2317f21554a5f4a4594ce502c9d58cce862b08441ba92750222069c692812f002a19c440287d3148a450482f8fdd0aae4ac41e384b10932129c3688401062a58a412590ec9fbb00541ba92750222417c0d3812f0ce23f7407d89b307d24b0c8be83c723eb5c742004a45802a472c097867110161f2caa58a450cb2229a8e5c01514e626b4a918cda9f33175cba48f98a1eb0a3c65750b9851e26027eec8050fa636241478d3c9bfb026c6fe4e19814638627d9c52b2e2d3eae09c8faa9f3701d47d94f8d8caa3e3274ec0b72c2519761b0814280ab015474e42758cba09d26fec0391bf91b6e20a86da9deb19447cd4e33814a38ca32cc6591de93e8e8778c8087df562c1f74f2185b25d2a767c37930b13aa6286899a94cf288c47781ad14cd396e3368e4b86c6450270fc4812339381e59695e1164936fe33b8805248e1f4c2ab9861256127ae2b589ea9b6356249584d2582d630de3368c3386c600548a04a13819e295cbb18a1295530f1c3a649df93be29d62878b6e902f2de42b58b24854b0d4492c80f5059a205c95082a4843b13bc10e4a5b89de138c4c74a2786ae0dd41089418937f260428a88f2902f084403882548e9b52dc9588af48d87387c524416b82d6205c513816b1d8e26fc361816b1d8e205c52d8ed7137e12c43a68637094e500240bc16b1d8e0844c0b83c7002a205a52dc64505fa12d2152c211054a49aa4dfc16b04220dd44df85cf278a0b3c95080d12759289eaf98e7c937f05ac10889bf06ea49d410580f5270612c431b91a113e708e437649bf878e05ac76383750422005406888178c9619cc40287d31cb505aea4896df2d66205c9c2816a92833614258492f995e1454513421d89c625520b5ca5b102e00543368a750c9604fc10e892f0ce220143e9876b02d60ddc07997cf096a0f1ca88814b12825094634856f176e18b41b44941878e00543258671100a1daca3392fb186631a461b416b925e16140b588159882250428a8815177d25064fa89ff13e60f34a4348158a2a24b4ba78be082d70054325892f0ce220143b5816b299a205428a83cd18d2289a40ac815158105ae00a864b125e19c4407877f06fe3aa4790838501163f740b58a0f137e284c14291b2925f192c00a84ef09c6263c497890112824bd49b04a758cca1294bdc945294b729d400a8aa90c9600547168673302e200c2dd9469235251cc9188f472aa6068c52d4c7badfe15946924a75802a29d2554c37f224d29d61bf84a50cca394425880fd01c257ac76791f4902f5accb6f91cb15523f4440b864b002a36c433888050ed631ec6df80f313a6145462c93250fc2143c53a436d82c20db26dfc3511f46392a63dcfd118f6144c91689d29b6319b4bec84b11b620872554c8170c9600543368673100a1f4c2c291cb1c0e1b2cbec92e5155203ccbe784b5078e4ac46df8c229553192c00a8673100a1dac4e98aa9179624e692d89389b7f482c6464aa995522a5263dcb091b7e30449b08c7a9c5b081c10b830531012f26c0789cb1c59045e08b905e902f5b7c40b4ab585ce199c19f823b066e0434abb9582902f5acc8e58e070b0a205c55a49d1802a42e48ce89d124b6242a40bc66d0d9600543258bc90ce220143b590f506a25d7c9308f8b102e59b27c5ca130a2a315a40bc01525f6205c27e899b1f1635ca87ac0150c9619c4407877f24c243d400a864b0ce2203c3bf920b186e625455c520b802a19c440187b1100a1dac79092fb197a57a4c3c8cc89f4718fcade4bc989c613bc4a0892f1202262c4c782df04ca17642ab85c6956b161470391cb29ee2ad47e884b301e63e8a55ac64b002a19c4407877f100646a49308ab5181e24dcb548bc8956b2ad46698b3119792ad67909473312a2ad287ad0f5154d472e33284a51ca21cbc25880e12bd60fec8e5837f045e47d6a7c9594a3970dbc1a894f92b693bfe2dd856b1dfd46fe10b8051062146f628989d0a35b2ba4ac18310a3570fec255512587f60c5a88bcae91ca143d6c4a8bc8a1730e1430391aa837303ec0dc90fe9fa30d441b7864509523ec625395b49f4700549b794ae9dff3bfc28a89d1312a289a77fccaf312a) (ReplayFast.packedGroup 6 0x544dc925b14fd015646f821102d60154bc288fd11e6205448880150ca219c4407877f100646a4402876b1c160f1c49c85d11e5e24ba49cc0150ca219c4407877f128e200c8d492c31271251e53c894d136524e66e5935d1b8924be646935d190d244600a86510ce2200c8d4805512221a84494d5b92ea5244640a94af11fb015491988de91e7205449788df102a05ac670890d2a0623c6ad88cda91bf005432888150ce22014923805511fa2dda40ac81511be239e2b58a4a902b205461b8055043259d42e694810abe445a471c2631ca5237e40a890d186d23762fa914291af0b7c59b4815986e015400a91a3100a1f4c40a88a79c160f1c95888208f673bac3d94815a46601523a7c2bf045d17ae2428d4e88a3114433845e9881e3d5a228c8050fa658bc9584431b0262b721eec5cd239903be82f81330026062c8108f85024242a206ec0ef01b9015605280550713518cb7342e18bae0f74228860a82cb2cfc2888b3a825714445c940d99f462c3a02ac055014b005433698431c95015600a80a500aa34941ec939b068209448a04055814a3494097801501b20e2402a8129299a19c440287d325620f1c8cf803f0fca389440587cb05c210c4203880d0d8e12dc73f80c902ca04ac287895682cb55c44714129943a14546524055802a349405280d907120fac02a8e7f0bd214544be8e7f01f6068c094902902ca062481145e9aae223ba2c1c8ed0a37144447344c9899214542878978899323ac28688e6898b27842878b7c87d70b8c28a850f1a690b8e7028a4e83432e0452991c3131504ae07d8129025606843a74055825e0152170c5590bd20fac2c840558ce220143e9919f256200fc1e387e51c4a156420384b1096e1264064973926f60b8c17080551286143c47044318ab217acb4f4389a39603642aa8d25025e0054338880525860f1c25884992e723e2a06cc0a51a4a04bc00a867110061d7447980d90712229c33888050fa6467c2ab92b1007e0f1c45884070ce2201425884b70932032436882e305c223c402ac671101a1b1c40187b101f604a4264812b03560ebc02a4389997629549fc898c86db2fd4adb8a9c814b19b4619984301490c565c095e116d909e6018840084ab2d3c5ab865916b506e62e690ae82bb05a49b940a5802a396c692815d014a06e412a8515177d095609780150ce2203c3bf880b0f9659ac28a8bcf125a2f845f48513034619642ac8be507124c94ac286a1056e1734a5841b9814a34944fa89fd13fe27c42ac88d6814b05740528d25025e00540dc8255039e61cc13c831508621734b22808d2ca652048548fe302ce2ba48104315839e005428a90a90352068c4bd42799a4a04bc12a9873002a19c440187b10a3609540e781b902ba08640528d25025e0054338880b102a0c548ea96752152583c8be83e92dae294212ac1b902ba029412a836d30da0864692812f002a10c42e696752902583c28a84c5185609e45608ca504ca0fa48824431802a19c440587cb0a2a2a54656865919490db628a80152a4624fc90a88fe84ab06e40528d25025e005433888050ed609544e19361140906e600a81b9039e0db20dcc4310a5e06e44888c9e886328e452481b90a2229aa12ac1b91a4a04bc12a8a25143a156446f4255814a05740dc82191a4a04bc00a8671102a09542e696452cea160cb07808d078e200c3ae880b0f3220143b588dd140e28241f4843108be3f8212ac0150ce209544054815900a1dac4e79361142106e6692812f002a19c440187b10eba23cc40a8cbd0372257a40acd25025e00543388803102a14bc488cd25025e0054338880f0efe20143b585150a1e60e462b48f39b1226ccbb18c86902b1ec43ae88f314f2295c0dcc3e90371146e5108a1d11c6146c50f46fd948629021b6d3fd215105760ae8815034d05760528d2502ba069c48886fd296604bc00a8671100a1f4caf089530ce220143e992b1078e57842ab876b18565ce424c84b501920b7c5608ca504ca0db40944911802a04bc338880510061d7437e85150ed6237492d893e91bf179ca2846fd825e005433888050dfa069c00a867110061d7440287d311be0a3c49c48df8ab228fc46bc5e72b091bf63e98a3714e25784523425584aa0c5636287cb0bae1964a9d89c684ab005433888050ed6274a0aecd25025e005433888050fa6057464f8ce121ea336a0aec12f002a19c40ae88050fa6095400a952284ab26cc4b890b91359057640287d3147229e4539828f14910296692866d062a173c16780a51d56085415488a30df902960528d25025e005433888050fa619b4365815d04aa235c703851511be24a4499961b1269237e09796711759235e4eb89fd13f6586c4f7425596ee27fc49b9671176d057633683150d9602941b18d25025e005433888030eba235c46f815d03de46cc5d88b4117025d8c48f415d8ce220143b5825526723bd46df894702ba256a12ac6710a2a0b3c40587cb14021564507822704aa010414f8261169a5a5c92d8910941f16541f48b6c94032d5ca91892091bf237c6df893991de294cbb18a0e91bf278446f976313b1235e00a867110061d7440292470fa62ddc7ee93391f32284c85c40a5862a21fc10883751a4a04bc00a8671278a098416782f32332029446b80150ce220143f285592a3d235e40191a911ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e647c8911ad66015247ec5cd29025914b2983e691f3128c00a86b50ca219cc40287230c82129c254931b2ce91c8e92384b30e46032428a921d13b51c8e25980c9243a2d3235ac6b50946015407684b70ca20f1c00a87228293070c0a446b589461ad2478c55715b615ba477ce55026e5b5235ac0150ca21ad406484b7078e1c8e75c94cc8d6b19443398805248e48744ed850f16a10d0e1a182190c8659d210fc21f21da398c85d83df2c49128ea4c805509460b8e17184c98d1a58d2251c0552d66005402a949901ce131c26284a30992138c0d344c98ca2039c33888050fa612dc1e392b1186913160e48379030e020c95c922285c7072491180e7030e060425b819107be05048d091a524f503360f783c7301d015602a80cd05c624dc27384ef17f22f6c70597b91dce0f1c60e92c3182d0b8e06682e31d522602171c4c505c6015427780cd0ca200542648673101e1dfc35a894d14711ad670583c70ca20054339880f0efe5ee477389472586253453944c9819a327cbdc8e0b19c23b9c47844c585c603343288015094a610c2598b7701924cfa171c05509ce033432880150cda32f473f8673100a203c923877f05c6253452b42e3b0860d8c5bb921d02324132066c2e3019a24b4286893085c70b8c02a84ef019a13242628ee72e1513261718055019a00542628e0b078e192c75c8c40898b139cb8942e3802a015406684e709de610c26282e31dce394459180c924922eaa262c0553086005406684c51ca2032470583c710322cb49248bb2898b139c171cbe10a1a2fc2066c2e30992131417180cd0ca2015400a866d121a1ad433988051016491c3628723114e39440648d9b243a249447c89171c3e2452453d72d09c625dc28689868e47243472e80c9243a26b235ac90d0ca2244c16c86b512a2254c10e46b592723972262c2e309920b8c02a9843002a1c8c00d89ac85c7194402a801509de131435a895f0ce6201492382e31ca23b9c064921d30fa3b9cc218b3885c7015406684e709de131435a80150ca219cc407877f100a491c33682e3159e229c470d891145d229ec218b5f1b364874683812326e50b8e02a80cd09ce131435a80150ca219cc407877f100a491c72e83d9019212c490e86412632229c46b82e3034614549b98d3e91af2bb428789c6914f610c4ac46b5898a015427784e7019a194400a86b51dce2afc33988050ed64d8461446b58ca2325472e80c9196a19cc4029247243a2d3cc21850f1439131632880150ce620143e984c53086229c02a84c53086139c1f544c58ca2005433988032352201492387d300aa13bc2628e0b1ca20f1c06492b1243a2d94bdc93e30bce2e6a262c05509ce2552251cb4f1586553465c40cd819a310c25184c50a2a25f42518651002a244416f850f1285131625188d70ca20054477891105be2382251c4a300aa13bc0668651002a13144af8673100646a435a81a102d621fc624935d18891ad63288015098a19cc407877f129a194400a84c50ce620143e9805512be139c46b88a71411131602a84ef019a235c26281a11431131600a865111ae015427384c50ce620143e985150d6a382c1e392b119551ad602a84e70ca2005465c891105be30b2262ca1d11fa288a251c05509da13bc27380cd11ae005425181a12f79128e328909f11fa51aa0d0c21f07b243b2066c8d700aa0684262401b8ca219cc4029247243a39cc01d88030eba0b64b6887e50aae389475c81f313661b4406685150a1e0ecc35a801b09461e2c27183ce898b5e6c32880150ce620143e982d9174a032472884b7078e4ac4a4a8e5d098a1454474c97709c62592262c8e909c623920d0c05509de139c46b8651002a19b43398805248e06842628ee730f913169d9986b238628ba0d0c651002a19cc40292470fa606847058e51078e0324958921d28c106863288673100a491c0d08eb9078e12dc064921d0989235ec2188d7125e25c24d9c03b0ce620143f285571c4a3ae40f986d101660ecc6368ea092e3194400a8673101e1dfc402876b248e1f4c4b889ad9236143448b497186f250cc90e81ef019212dc1e392b10e4617447978961927e14344a1495f8ca219cc401875d05be0c7408e8f46925f01542778651002a235c33988030eba2014923892f12be3d1c091811d243a0c7416f8b3892bf0f6472e84b101e21904a49820d1f2924be02a84ef09ce194400a8673100a491c336892f0d9625c44aa8e512f72032490e91ed235d255600a895512b32db42868b7c92ab194416c8911273d24be27686510ce6201492387d3125e129472884b101920f1c90e92b1172524be27684e70ca219cc40292470fa624646bc921d019236c246bc055002a235c33683630ca224bc4aa936f12c125569c0837f1d6924be4ac84e909be25444aa8ee71c1652244ad48d780aa13b427784e70ca2005446b892f12e219cc328880323524ecc73d8ca091af235c328801512be25c43398911100646a44d648d785b2235a4d6d26719b925c63f0938092bf015427684e70ca200545a98c312fe232dc4a9ce51127303245d2492f996e3b9c64c49118ce620142ab8eb923c61b4247ed4891c1523ce0d1844691bf03c406f8e34814b491c16c954e80ab01540528388902b53aca604055902a244447988fd00aa00543288671101e1dfc40586c513a2) (ReplayFast.packedGroup 6 0x12144c147b3a9ee1eca4aad0df023e40d24a8c1a712e9251e4a385890b1644d24a3d0d90b0e4392488c9111e66161c79b49439a1e340a49bcfd521860a0c87c492f85a6097a494d0a91f0a046c82f4913a2e645b42168f6c922316247bc48fda15a3efc14190d091f3100cb1448e5b11a2392477d353268d23769978f5691af17ec2d2486d8486532a40bcec900e203d418847e98bb23eb23d9c7b309d613744c947b3935213946c046079936464488c8607230d1bf6aab86fc8ac7190c2b185650f032ba418547378caa5122391c47f1ad51bf66bf85231f411ad6a8d88dc8d5357cc8fb467d8a1e36b21aac35523a5177632f83590cf9176e71a9621257d156ec3e864b0ab614f4a2485c39a6a143c51f456b946a351c2858d508ab7143428a8a4f2892297a29ed253148d131ebed86fd098b144c2878d42889315642f39457097616421b6c4ef09c6262a1a1c3430a2a5bf21a1c9c50a1e2b7a136c26d0a2a15aa136cc4f0a1e281a12ac0e70989039628b878108910156b4e96ef0465006e02a801b17d6143460240d983de0a2202ac0d90036015407282e30711036602a96b301b2006ca1240d9802a036470583c710310366072801b00aa005412a80d9100a1f4c95883c7096e039c1c4425591de0e2210fc1ef2369039600d881481b319cc327836d164d006e00d834301b201541718e3881b3244402a81130036131c0728b77002a39cc3288673101e1dfc402876b01b2194400a8673100a1dac401875d05b22e94739803b2da256dc0f9886d1572466cb47945f063a0aac13687db0e6e155474e969281cb006c66d801b195e14f410f801b195e131c02a80e504a914f600d84c715920054adb8b76898f006c71c8343098e0b8c02a44c780aa23bc1a1c01b296d087e2888cd2819b1fa4401401b803603341a1401b8036087c3508651002a19cc40191a912510d0e32880150ce6200c8d495411495095628a850d143d087e00d80552eee194400a8673100a491c066801b094a60144f240cd80aa489400dc0cd043e015400d834301ca09540768e5d30fa138c1f5434384aa033400d805501da24342ee4255819a006c3288055098e0952072c1c901ca0ddc0c383430301131e00a80ed2bee131a12ac651002a03b435a95f71225087e02a801b04aa03b410f425580360dd4328805504aa00540769815098e07bc76042558036194402a801504aa51ac75c80ed2b110c5671295c70f2a0acc98840cd8036015406680150ca203b425b83c71d7212cc24c84c7043e0b8c18a86510ce62014b4b97390b86460a18ac3150a2a143c62743158ad60c52263c82101da07241bb9849030e060429e8343a4f657ba18aca07242a2712066c0550ca20054339801b019a2434076821f101e1dfc1a18eff23a9033600a801b00aa03b40668315144e1aa490a89cd16050c563288673100a155c63483c7096a283424c9738819b0054328801b019a23e412ac05529ca006a066cc69019a46ca00dc255062a006c02a84c705c6239a263c4c72a1e53144f244c789d2138c5bf4255802a015412a801b062a156c391852f0ca219cc4029247243a032473981ef05b2203c3bf81130966131c72e849926f6292cc3e87b309c6235c9b981690bb51ece72e987d09c63b1c4b747238ca219cc4029247243a03242eed7db1cba177427484e31a6d177667684df19e1156e00d805505c600543288673100a491c90e8e7300760b64401875d0ed6488c24c90b326f61b4497d919b2d1e156c05893788bb7194433988030eba0b64b68880f0efe202c36288050e7e39949b9953b233a02ac2ee85db1bbd0c5600d8055062a1c8c17187b3102d239e49b9482902f27ac28a88168f67006c47e80548e472dc418ac01b0ca200543398805248e0154739921d03de032418a82e3098e239a2b5c50d1415131e25986412ce90c5618a84c70ad64752263c315002a006c73981ef2a5e1eca18ac01b002a0154089856902b60c5485943f1989a144462f43159ce619443398805248e487401d82d910061d743b5921525f65a5c18e80b503aa08041f880d4814b38d4b3a401b84aa005402a80a50e4624bc2638821002a015412a80a50e4624bc26386510ce620143e988030226006c47882df062924de28a8a74898f1944339880b0d8a039c26388ef096e069c1e384e31d72361c57885d92a7524be00a8113125e1ad632886b48e471c8c052856b0ca2005433988032352361cab48da091df039c26384c48e4701540528651002a31a41e384b701ce239a18ac9d90a1e2cf2052c0550e46029449b88210ca2005433988050fa6044c75c801b078e12dc47795e309c60c5249bc8210ca2005433988050fa631a46df83c7096e23bcaf195e113bd02963918651002a19cc4028d0d28d627942ab80a4925f244c00d89e492274b9c28a8d4f09be34e2391c6510e4523e69269215242d1c8e02a91a70d6b005433988050fa62aa4a5a425592220952251c5d9243109562518129002a015425186b511f2244c12a892f0aba244c3288113002a19cc4028a190e46138c31b84a72282532c8db82470496090c88591191f0a4334155827f1c6524be02a84a30d6a244c47c80151d8e09563288673100a202c50c87cb04aa04a416c84e3125e14543918cb1195a126499a492f94521964512491387b2397425880db2851)) (q (ReplayFast.packedGroup 6 0x2148db8213121e26c44c283cd0ee90a961a880870d1a177434482ff00a20384b6e98830b050236046835111ee47bc152408d811a0bac043837507a6272c6c2820706a20c3463f8ae885d7021c17588f98d1a1a0a175c2eb138a021c1ba830711f1271e0cc818b0a9923e61a88c7f11cb03d4a4943fb8bea006c1bf83fa811b23dc8f7808c8d531a34347933b0961023604682eb86a20a961bf82a4811b023404383072ccd0236043868f266623dc3548351011a23e40a4c0ed2cf9023600d837f11ca3944186814905d6044404648e591ca03b42c149c59dc212d24a0c35100360ddc34685dd14dd23de043868d0d0623da47cd63b061923de1a8808706ee0562472c2ff0d125bfc07a80e127051e068a0909b023a41320d4c37f03511dd687e90c705063f622f1c9bb129e26c42f1890e8d531a742ee467fa2ca455420d8f6684075b049ae41ff8b12161c873400783fe001c1014087b086021a316c6570d2a5dbc40e44838eea0972206c40d291e120c8b8841122d51036bf4840d22da104c8b44483883a102c8bd43fb8e1a5fd21d2cdcf26ba3722188c23f04b50c2e00d951b27c63082180d1930905021e04380ed3035084e109912285d316ac4de40bda3422502043c08705d2081c10b8301061602f457443018c8a0c0425942e9810e0e941844087902e021a152c5f5003606a6a8d9128810f0d4404381a91cfa084492c86450c7e18e407a88f9096253e418881d705d238741528df30fa90c4634e974085d30d440d492591cfa191431c80f5096253e4af58e7f05960e520d4d81b010e0d441bf80e101ea0ba4258831107c20eec0d4822f07f6160c9f687ed0ba5160e00d837f03ae575c89184e51b1e447a1fdc18b25565e3c3ea81d68353021c07082e909620c441a881a91cfe0b2c1fd87ed07290fee31683950ba64fb21cac01b2bad0c4685b8e2885d319147d841a9810e0d4495581a90596006c4cf41a983325e9c2a586a1092502361ca95d6810f023473e82110c72205cb3f82e924b20d440e780f515d223e40d4867f0d16021cb1b41a9891e0ba44e186a90c724492046c351011a1fb40ac408d902e02320acc01b14dd02361888207042e1e0401291a106a2073c0d4830b096a18e4046815907763fe4af581108353081c10b91a104320d441bf81cf06020fec16588f703521984472852d2aa6123c2c143fb804a0d4408882d5045e3af484c431186a2073c188830924ea191431c82e9235a23dc40b83fb059523e632290b7096123de1bf88e509620eec24783552bd614b44e341a98036075c4dd890f11ee26f44d4896311f217640d48fbc87f7562caf583fb1389271eaa9915c8d530094088846d05961aa44a8458386aa45720acc37f039e056476f8582938b0b547fd49c3847e590a4d9c5ab16310f161fb83c48ddf1bbc37e4983930608ba3d9c12721350eb6526850f1a990dbe04c8d850f650d461a883ad06de606a4c9c9cb0969260e2fa82bf049e1c9a1fac3d307ea10fa4b7c2df0e8f09942f385c6875b0eb4103835101320dbc7e880e12eba46b2377c6ef021616ac9fd46ef821616ac8ca46db8a1e36ba2b1c8a506850f0e27384ed1a6d0eb61a891f701320e964e595f286a752bc8ea95b314dd02661a88098854b5a1c14f4099854a0d4c7648098854b02641b7831100860d4c0384099813248cc1524395a01e411a04cc36f06a20e5431f830904220dbc1a883ad0d4a0e5431f830906161bbc04c4395875a1a941a8836f072a07141d54395875a0e941b783950d4a25ba1d2c35106de0eb435281c507490eb61a886d507590266117878d21e2090404c43ad86a20a947728563075a0b9c15286690786260c1ff43ad8ac60dbc9ad938513061c349c2848f0ac61d1c3ea96b1216a4b4c07085fd054a12e47e283ad12be3f948c0918d0db63e224c1d6b1156a0a922b1c3510ac63b9415245638ac60d44152836f094a260c10382171d4a1e024c1c2a5094a158c1a8836f23ee260c25845638ac64e1424783511326086438687d5034e120c89e4993a3ee096c174823e8ac70d44152836f13260fec2b196ff05d60ba48d6499386de0a941a885632dfe199418b4983a37e53e236dc02d0db525c697083a292df5bec2a84117a042045c7c249138a0e3dea210c913084210bc21184291ed523beb14935326b223ba4b2cf2b1e9609fc7a149138842244c212841d1f01244e7b8842b22e10a96c2182a48843244c4b2841f08423e124b2cf7d084e461a241cd3319f6120c68f42a586a20a924acc97312ca120c4b5492f836a42a246ec645094e1cce574830e8e13099438442a586a60dbc40b82a48e5723748a046a98a5a0d54aa9918486ab25644d3848112f50a961b782a506aa1cac8fb83110c7e393c35490b7125e174a33ec67d15011aa6354872b86aa1cac0e295be8e570dbc3d9805312e20a941aa87b300a6021c2e98e4f0e5608bc0da90f1072a1cca47cc9bd0b7226c2377d3050ddd0d561b783552d6247dc18882e901ea1e0447c83bb216e5d0c36584910fa923e63548355a70a0d523d9cfd109610d561a987b306aa11b410c848f0e1a23e47c2896f2b964cda3d9c16b1dc629ba236c7b308d925c610783d70f010a961a982a492df11b42fa919112bf34ac9e048f992be1ecc47c495f88da3bbc296918e8f0358943c0495988fe) (q (ReplayFast.packedGroup 6 0x19a400182e71c16260c74d42fd894a0b9c1a887050d124afc25883bf05fe159a108c2fd042e081c10896b3000e0374b6791a1096612c41ee830bb0fa13bc45343038cda0db4c3442fd86a2001c06e82fd05ff08dc63a42fd81ba001c726835111ca0f740a482d504bd0ae61948a6919a235ecba789a284d7038407a8029077a2392108c16b01ba001c1358351000607bcb678211104109ae00380dd2d9e0d44382868d04d50a663258671100646a4a57925124c21bf2135c0030cda192c338880b1496286c1a186c5057a46741a984792fbd094e1a18a4b2a76286a108c2110ce246cc402880f0fa61dfc7468dd1162a625467042118c4e37fa0d0c5df2a75056660c85b11829037619f800781ba084400396730342228a06ec351010e0d6400382110432006cb3a86430aa61734b39835701ba05643508253133e09ac14c8a03184a30840d1970285330a6416f82b915021d1c53e429995560ae44ea426b9776285c647971084a7006c5658ce519d22f344b78c3881bb086406e421184220d44003887f3086021c1ac82ff2f460a64129808706b20bfc00382110d4214bcbcc82b91502213c42889d504d629da15cc1a3070e1da4a37877b02a214643b097632ea635da14cc25305fe0844297808706ae0d644a7890f106e24ec41a86570572056c4dd85e326c209942f785ed0ed60a643bc82bb1bbe0e1a15cc08706ae0d6417f899e84a70844003835110fe0d44043835905fe337c5658bcd18720b7c32b835712c60dfc67483c50aae09943b685c70ec217542f397630636339466082272f8e08bc63d421184a60d4404383590036001c1ab82111b8231f460988d11b6e26a4469865705be09ac58593c504c2466c14c93bb0eda1dbc3b9876b0bde17b43b087cd10461de487f879524620e1c27d872c84d70b7c32b936104ca1db43b7877305324eec3b087cd10460aec15c85ed21fe1e5491884fb2add08461a8808706b2006c108425386a2021c1ac801b29e2335a108c5110a1635320fec51117dd07b605a87c683af37346af8dc92506368a068c4b101fa2042003c08706ae0d641a880070432006c0688dd7137a33ac61386571922075ca8d93e326ce206c41181a30ed61dfc541936106ee600458f41d79922309c32b855d1d8e2c7c9b0876d0ee61d8441197632d1e1a545688d9081a3001c1358007121a0d441bf808706b2006c0fe85f52a360d5c06881d726ba208c3bf81ed0b664592068c01b179a328c67286570b6603420fec00704324ccc2ae95311d8e52320ebc01b06164be40eb41ed92ea253451e41d7936e253453e40d19f5a1204659400786a2021c1ac81ed0036546c0038dd71baa309c648855924ee194c768881b2e7213fc6d7400783da0d4400d808706b2546c1bf85f506ae075c0fe8211219609f417982fd000e094c1ba801b2a3626dc610865726ce068c0688a7c800f006ca8d83a51b9a3724a078c851362306c003881b0ab249dc9b3871d0ed65ce40d192fb0dd613fc05c815685fb0d641a88ce519be094e2d5916483fb006c20382f303fa1b6cc218a8283fb0bf41298303061e194c2ef935d0aaa16acb5b881b103a207c7d687d30f9e1b14bfb85930b2254ec01f845b03a660840fe87250f110c3e6108b1905be0af41c293070ef21dac1b484fd1b510c0e6458abd0bbe4d742d591ff2a75094e1d2825316250bf66728cdf179a2b2c61c85df26ba16acb5b82df1036207c3b586c529920d9a129d6e3104507b60eb830304220dd4068808703da191417e84b283db0c5c043835917fa0d4400d830303ae07b44108253061e19f2129c21104a64074935824711ad0c3e13092a12afa4eea0f6c1d7060608441ba830f1dae0c5c043835917fa49d41a8801b06fe0fdc117867d10425e6425584af086a166412c802927060adc0f68261277628ac2ec8299184d12ae25886370c8212ac700926b048e1bb2255c6410c6e4a84376415986a2021c1ac815884a7094cbce431783ae0c0c108837507f21994a9984ab062e1cca1e2c01b19d22f34565936118710c0e0438e2d010e075c181864505fa264a181c08703ae0f141818583047212cc25b83db2341160e25984b70c82129c25483db20de00a21e2c08703ae0c3c1e2823904960f7450a8ae8878b0c3c0eb827701c203d49c181ed00520f7446e83c487f70fec093811d1e210fee791811f204d0c5e31c83f9062d0f761e98ae8872b3d94186c11b20ad075e043835903ae0d441fd41d7810e0d5c1869707010e0c341ca824b1ca2075c25a4395810e0d5cb3e830db086124c1864311aaea368a186c2ff010e0d5c1ac8351072a0c441ee837f0dc20c321eec08706a20bf43ea83bb06fe1b8463d83fc872b25446998a3d19462f7c69885d92e210c4617f808706b21084c37430d9ca212cc3ea86370c8a5c9217fc35100350a962598e5103af18dcacc408d93aa143c5804087acf6599c1a8808706ee075c47c808d027e05620ebc149010e1a3c152830703ae014417f948113850bfe6f1831083af021c183808d2a5a0a941a880f511ee04fc3548e0b03ae01c41888027080223ba175ce0b08d90a96152808d027e250404342a586a2021c1bf82eb054a5c1c728868d0bba0d4473f821307290bae1a88087011a0dfc4e283510d1a17741ee81d71c160dd400d8377060e03d4ac5964300e2) (ReplayFast.packedGroup 6 0x15ce53f988914b2512453d44ffa7e23a7a0dcd7a903711146a0a8d468373001c0159675098e18ec0dc43f79ac235249218d3c878b5cbc1ee434789c60d1a1dfcae518aa2dd463b8cac870726444808e1f12ed0d1e65f8cbb299e3292197c57f0617190446f84b48057052401582cd07060c2c3368d9b242609ac1a394f705d639441ef80df077a38d4343857c86170e0c185832f05fd0ef61ef83d70bb50cbe1c1830b005609ac16991fb077a12947138f9307fd0c2e015838304d6001c27f82d323f60f74185402b870609ac33683c506e6366c01585d105420aa4041835507ae4db43fe832f29ee12943348e511dba05e494c402b870609ac3368347077e53dc1758e5107be0f5c06f85db00e200aa1a3c34712550f16003838307ee09ac185829307b90e0e1e282cd0cda11446cd838304d600548fd8677100a1f94a5b856b2166179c2ac910106ed156e0789648870711441c1826a8a7b0df472244ab83960dcc35b445188a20f14a9782b7002a19b41a9826b08a254bc1a291f90476380a228c26b08a20f1427f82b7002a19b4255835289ff5b8470b44ab85a60f1613584ab078a5afa262c23729e512ae255826b077e0bf600a82fd296d12ae1fb826b08a3001c1ee864b2aca0c1e1838a4a87ef1ff413543dd9ca21cbc2528fa91d2603da1e2c34504d50efe1a292ca877b5f6c19643ad837a5b0a1a0c8e909de609a129c253244a544c48e426b84d60d0440a43a5964a1444595426b802a0d04135801b282209843288673100a1dac8cd90b284d70d04135801b06e60054003865116e20b64339933f100a52dc85980c9248e1dac1bb8f3902965444a98923f26f615aa1bbd55d29850dd69dc964a868309ac00d9823068205242494359859a0afa1abcc710a1a31621a0c26b06820dcc00d43559f2a237c9b443519c2a3ff21a0c5cd1cb218ecb3a43378d4a5b942a6426b803609ac2e893c306ca0b34763941123320962197c2cd1d8e17448f285f50e9d0c96b11854c84d7006cab2800704d6052400a832511ce0e24196865105b2254a192c8e707121454286865105b2254c192432d8b86138cc3e43259462138c527426b84d6475413580152fb64a5440586c5098a2924b5c925f0bb25a6a187c2e1118509ae52581490036001c00a830f0aba4ccca98868724e20f7c196868f252a200c8d483250d86170c13595dd148109ae28786e504d50cb672886652c0a3f8c07b81b5039a42a2192d29510161b14286987d0a2a128c530430f8292001c187431785c228da187c64b060e39441c48b9511cd0c1ec3e83070d8614f4a8c85c2860f14542868fb514be175c53042ff9e2661ca141d7d91a0e139c4b9426b97c62dbc77a897884a7094c274984e84a72dfc2718b6284634dccafc919c843306fc2a542138cd2191c26b8325045d03d607a8af6840f08c4967950a83af4764709416b85be489a087c3cb062903d607a84ed09be240207ac90509ce2bba070d0852066046c79540879afa139c4d24007800e5b7c04340dd8a1a368a05ec193031a060a043d843010d029624085ea810f037405280bd1c16021c25284b301ea03841e9810e82930f641a040bd814a129406e808705ce02f455888930d0a03f495f97011c1502f606e8087014a05ac94d8a6e814b0374043953f06ae03d40528207017a0d440b580a504320d5c07680dd010e42d4aeb86ab060e07bc932814914de075c40b834330fa0c5c27286a10f1e1a44bef86191f95075e0eb83370fa61fc4a8d870d04a502960b580dd010e1c1414180a5061e29ba052c0dd010e0d5c0528213046e2392109c35701da03d406e96428293075cc3e83cd0759029606e80870e0a1a240b5835701c203d414180a51bc60b9c076826b2bae0524b21832f065a084a141c0dd010e0d5c07a80ed02d642d41a8835505060bfc05e4283a4ca546c2fa870d2c86433c7f291b7221a0a0cae94355810e1c14346868f01c205ac9c4835486af0374b334355842e29ba19fc3ad0a2a5f1219bc5731d6e15546e943179a8214346bb42b980524fac05d84d482d705ac85a800685330d544ac416b82d6001c9ad868f239a05ac10c8007067e3934076816b0432001c19f8e4d00a24d6c344868d05ce384407083d91c6a000cb3a92bf042e53dc14c421789265f7a108d0011ffd05ae0b58210821f19a4173810f0051084600382e701ba19b41088669094a5ddc94d82170966038415c83172b6a382c1dd83bd24f20ca60cd822e862f1a241358de305d50ae600380dd0422129417384b30cd2382c1ee810f846e043c19b4217aeee5b3c0018351039e42a452293fd0c961142108c32901ba0844003967b2d9e085c09f830a842f0374194967b29ee0ae4103821701790ae61a880dd000e0ca4b3d96cf057227043258003062e18dc25883c7264652bc94987d0862f001c382868901ba0b9c18b92f086535acc1a8800701ba5b3c001821106520d640f7813f1042192c33888050fa646cc1ab435986a20374003864b2d660ca4001867110161f2c40287d32d9e0844382830f1042156c1abc9bf1a4e0d641ab8cae86b314541478a7886af34f4ba78a488653000cb6794af05fb0bf42f3856a862f001c11b80dd05ce09ac726430f8d421a3c246966885fb192c3368671100646a434c421182d6001c10880dd05fa1294259820701c2)))) (q (q (ReplayFast.packedGroup 6 0x1b9237dc003235d1b961be834522451b861ec830b0af51b6e25883d72d891b0e32093b923411adebc9829e87cf3dcc1f342178b66085a358c66728fa08ec92246a98b665d5a276c4c909d91a9e25294a12f6d1a6632282ed05de03f425985c101ed19f60089001050a401a018cfa90061080e10194a88c572754067890e8c3b26cc58f45efa88e17ae2ff8dc68bc71a2c34783aa8bbb03c490484b48bb75cfcbfb45c381fa17022ccc64525e116465d485ab1745163e8f5953a85f3155417c41c3a5ae5fda082c1050386051a180c3011b861c8c699458383d2509a2c0c04f044915ce8f68b768ab7020c2ad42eb8fba206c175456385da08dc97844eda96a039ca0f43f7a48e1dac0b240e5876203921eac197224d0e960038087802a021a1bbc6a32ee10a2e3cf95c684a718cc348416584665d64b4e408786ee09f41c18569010e059427684e9034e3cf42888917125a0a2c49f416586ee09f40b2825324c2021c2888c5705162faa129c16524c22dda0b2c16506ee09f41298b7917da3164145d23510061d74402876b0c963cb42b942538a22021e91a88050fa6200c325837702ca0a2c1fb856304a6021c47883d528b5021e12983830ad20e9479e808718f25ee4b0d8db8874b069c76784ef0192039c924894484a70e0c1d281131e7a094a1fbc28b02ca48d4401875d100a1dac1bb827d07ee158c2c08be524c215cc628458182ca0a2c1bb83f70ac60f5491a88030eba20143b5827d181e31e42b9d61b313637ba2b1d4e91aa90fde145816506ee09f45cb9261172e2cac91a88030eba20143b5864b167e0b7c1fb43d5a46a202c36288050fca192cb64437785160dda1d2c5691232247425284ef0962069cbdc83c72b210dde5b895b706ed0a2e1c186a503960a2c194c2cd07aa627a145c38303961a940b285690ba646e4194854c82cb0e0c3518ae302ca5dc49c3844b0e4d05961c1856305a6192c91a88030eba0e940b291af05be15cc2ea831b0c42089c9f7828a82cb48d440188050fa6192c0b295b705b223c455c43a58c960e94adb896d1e5a2a9a2b9d1af246a20143b5864b0ae656dc796961b162915ce5bb93612559158e1c18ae30d46072c72a85632ee22c1403887268ac70e0c169989f098b064c2554451a2a6163c87444498aaa56121fbd19b2d961f6c18d4383800e0e0a1e2ce8d2f021f421dfc6511a2a0c921c1c015065a005419281ef246a20143e9919f16ed0dd61c0801a86ab0b6c30e43539bc640ea1a3d1a90eba3e32192c325017a2082192c00706490c5616e8314864b239c1928003065b09b419688191c710cb61e382db0c9624e425b432585c2006a0acc00302b10b8617084c6862f08ec17ec06f04b50bae9e884bb1f910b8605e882105c20d1435282eb06fa3882175c2e12d62000c175429385a60a4a170c2e1017a0bf441085b714950c3e0e6835b0d4a01bc1924307800e239a17ec007017a192c4738673100a200c3e98821071238e416c88f085d748d440283432402239a170c01505a60b842e783710e8601a44b480410df50b86169808b04ee158a15fc01f2ea10a367788e78851757c4358426baf2a51f2118c0571d3908760038b44843314648534087810e137c276898e842f177c90c41ed88ee07b20dcd1cf264102f6135802b2d8e199c2ae9333047654c434392452c2a0ef2015c02b07b20cbc0dc402b842e06e4015826b0cda366c35385f504320de48dd863b0c7e08bc1aa8375057e02f414684c484330864336826b005606e410b8d9b0bea0874a7b82eb1d3208bc16a82be843b085c17e42198cda00ac0dc82171b361a9c00a922501ce192c339880b0f961b1410e8219232e13fc1bb8231302615aa10ec3792376540411742198cda085c00a81b9244a192c339880b0f96366ca5b92610461085e0a4826b03720c1c10b821925360054003864b0ce6202c3e58803235208740dc835507be09ac1eb962105164db411b94f304c239ec5bb8a5b27be18aa145c0150c9619cc40191a910161b140dc83790ba20a2ca7195b30bb20adc15082611c46250c90c84511a750a2e33988030f62202c362828a843b192c187821d0a1a344c6d394491ae908766c694151b5508660dc8307042e00ac297815b000e005410c864b0ce6202c40187cb0d8a46a410e82310c9619cc40187b110161b143e588050fca0a2c92f85d90c1611a417083bf0946250a170c2e10ab24e4c2c883b501cb13ec072428babca0fdc90c850d051508c6187850d1a2635d46d394491b550876325821d050657d4118895f2a75086694d826a842f0724a6280e7096e085c70a82191819085e7e982168433124c0ca8218861f34fc6b38cf92892358a071c0e320e10c1e0dc866d0b9a366c24690f6843b13bc10e84e3070508c61a38c95193e112464e41b9898e00ac0dc80150c9619cc405880f0d8a1dfc11881b9060e001c135830f002a0cb4325867310161b143e588050fca0d4c28a857309460c5a1a9cd270a2a138c52b430f9dce0f12183c02b0cda06e400a867710161b142c0830707b20c3ca5791d528d20d4c92f85d9057a182c299961915c10c3e2c081b9002a19dc40287e510161b14a57830f23a9160601581b9002a19dc407877f10161b14183823187b212c43208f950b021a2c1a18a4b0462286a183c00704d60f1432581b9060d) (q (ReplayFast.packedGroup 6 0x2e6a108cb9d0422618a191c3230b662a2c7478b3886472a4c7478b42857f2e84c3185e70cfd08462dc85af174104ae2c88b9e823714445cc40e1802a192c00380870496089c339880b0f96006c1a58323064e0384a548b7681c3001c5ab8921072a4b8a043c243068a021c1d280bd0255021e1a2835d048e090c113800717462cd432d808701c22a5c108811b16910846003824706ba0d140438b35044e0844070808a8423627c5cc8b4905be20dc28e8b90840719f410841e7803e3c6208dc2df06363edcc4740e1810e0d740038ba3068a2cd432d9199048e090c113829f06e20a8437994110d162ea40958b77074e15542c885d70672164c3ee87d32b124c8a043c35d000e0d148cc8243044e08fc0438a97234a080c095408786b60d140cb839306ba001c49391990702091c1258243010e03844b2811b09a1021e1a2823f0046079c1ae80071746090c04382bf2cea2ea42d983d916d5021e003835d068a2cd45d1865b044e04ac043831b0d92208c0038ba6810f001c0438b3505be2d2208dc89d02362592101cba30de62ddc2c88203175104ae1ae800717362e7c09596cb1739134681f871f208904ae1258015068a0e948cc835d06b60e041238243000e1804268889d07260e945b98325313e04aa268d199044e001c45184d1017a2e7448f8b2d0de62a444b2811b024e19c4401875d113d228e5d48b9f0de654b470a88a5152d227e18f82df16812276793908521261c7c84648938cda000c1d2836290ff3a9c013973090db12e4296485180525884ae647c78162141c3e3484fa43e08ca06bc0fb21fe3fc43b085190ef6035a41bc6570636581c918483585b23a4240bc4a50cc2382c1eb83ff2bd51e7e2ae865f10d91e3e72880848d7b504c59845179d8634b2042c0850f3d14063ca8e72810b145c64a85011a021af43c78a2f2aca07bc0428bd128661d4c58b8c3d25f6054467e40858d7a145c64a82d30a0234043c788172aca086c0428acf068a50f413b8d09000648a240bc78f0d7a1404bd48d008f1f145c64a86bd0a0234046cd87f10a02340435e8517192a366c1a48bd105b21e3c6818acf1a0a15642f3881718791af63c78d031a0e177c35e8acf1a0a156461e82db102f09942e346bd8d7a23843c78d031a0e177c2808d01102e5ffc033c5f500cd205e67e850b19fd1af66838d090f1e5b2c681456f842a02f228bcc3d0f1e54f42808d0105b6145c984869503de206c411876b0efe01541b38385145e098415b827f159e1744c0445178f1e340c2f38d048a0330f428081f72c023412280c78f1a0654f461e88170a02341c41a8ace8a030b6c2aa85ab26ba5f34bab881b104614fc3e992470ed61b4402a856f04665a7405983b308b6140435e8516906b227444f878f1a0654f461e881710323424a1e85cf2e4e2f442ea922127c607bc40d88230ed61dfc02a8f2f06f228ba40cc5ad25c64f7cadb91af2696517c05482b30bbe50aa40bcc3d05b61e3c2b4953d1a0632547408d090d9616b433995fd0f9a20140f78acf0ed6205c68393510de5205e2ef956c8fe30d749ea47dba4025f2a3cfc00716bd1e3e3c785d50f3e342400a91ae8f3f197c3cf8cec8f9b000cadb479f8a22481467f479583de02f23c7c00716be1e3c68480150f2a1e7c68094dd1ce62f423cfcd050aae1e223cac78f1a12005468281ef017a34043258eb91a1202f468087230476199c2d1864125a91e3e682800716be16143c78d010aae1e8c68385d90f2a07eca9f8bd105b2195caa087752776206c96492470fca1b44394921d2b8e0edc05993548f2b001c5af92212a7e2f423c7c65f1a0a001c5af855d1d8e53742d18acf17a2089c16c91fd0eea1d7c6839247286607bc0fb952f1a011e2600a93ae8eeb195c5fd831a8ed3005445b474fa9c218dc90281cf030a19ea385cb2303ee2a62321c4a70c6e1294320828d299612a4322863d0cf612dc345870b266501563bf875b0ee60152110c221041a00a2223c6350c865954b2842ad855a4d920d2c447034a23cc66a4747802a1d0e39186670e671c8c11d93ef0b4617548d7472daef212d2391c3a500351c767aa85071e351bd608e811f1e4d070e0e193d08dcb0d6c744429d83ee0a722cec1f71be9061e07384c90392061a14ec0071669012e0258ed9258e0a742a14563a44618dc340409588ca113c04a447387fe4784a6d43fb9cae4a2c26184732e324dd21d6cfef1f5e0eb4b1681231e0d0eb67d78ef31ded0e5e1fd905286fb5f2482a4331ae4a23ba170d0191fd6049408c8f10848300c420041858d1a3f4c0c48184811b0d1404686e52ebe0904170859901fa03dc05d837d06610b8604686e506fa08dc1a2975f04821a94710858105c20d14baf8349067d090625984b70c6e12a41ed85630b3902361a2808d075a0b4c1668599096609041cb84c70ba646e2120c345059a0cc40c8818b017609041b980f10de909061a48a6f01ee013c170408d8e3a0eb41208237059a1b948db8723059a0d241a2926505c214b45c3893701191c967a0890e8e3b0eb416683450e3a0dcc0de8181030e46c4ae7471d875a09041a4871c8b3318dc2cc43ad868a0eb4263472381e2170238ec32514dd1b961be86e50d4a0d241a2871d01a60b4c2a6819927ea1c34893471d838a1b92382d0d908e64382372c34908da) (ReplayFast.packedGroup 6 0x38047df40ed85b24f1c90e40098192018c1e790dd21be0e3400490d9091240d42e985411e62029c30d83bb07ca25ac07680e7028e2d8c519819f0c4e13cc3db87bb1cae1b4c7fb9631036e483c0b6462789720ff21f2c3cf21ba0f9486f461b8a823cc41e790dd21be435c1f280631fda1b5c3d5809521b515061e790dd21be0e342e991df008601c406d861b21be4374843854121c6189c12790d30c12618c3f68fc31a3e38ec001801a8c4f438c86b90ad2a8615b468b461b879e437486f838d001243642e991df210e1504021807101b63a1c25783bb0c36093c1dd91c707fa1a9c26c8d1f017a1b2a30dce8704ae4784b404489a1be0f3c86e85d321be0f3c86e838d0332438429b90db21c2342c0c896ae8013437c1e790dd0012189c2a084888013186c25284b921be0f3c86e841107c60e3481a84d309ae146433480091e62477c0218071210e03b42a08b6317aa0b6441b400980c6002437091db210e3fdc33e46278c3612e486f83cf21ba10441c6806312d613cc09887bb00123cc230dd0df079e4374208838d0d5602121c6c38d079e486c1c683cf1c7a0e3407383cf21ba387421a8fbf080e3cc403196310dae1eac05090df0c36438423485370c4d186e0c79622871b0e3430d46ab897612fc8708441833240d21c6c3cf0d560f6425790e3080e437c86e8063097238241c6878321b21104003801929fa1e1a3c1ce1d1f7e018c1fc85d70f050e3670483cf0d560f6487190df21ba018c1c695350f06436c2298fbf0672421c2a089a1134616b44d4438d81be382425c83cf0d560f6402890e3080e437c86e8063086a0e3486c87878f06436c03196a708a61e4c7df87bb067213cc2a090868f0725f44c285ad12fd1aae86f90dd00c6435c86d844f12f60f962a085370eca421a174c2e91e8a26c2174c5ad05d10f3e24883e521ae436c1d88063080e437c35580ed01ce38047df803908ae0f3c3c1878b25161b5cb188f31086e006486c97d120691aae1f28e0b0c37018c296955321c10f9624884391e62101cbbe90d921be014486d83e521c2125443680631d0e5a9c08c87971f7e1b5c76c8e850c36434a1f2c3b500c612ec8218119210e0ce47df4125826209c208cc41907ca58c2031c6ab210e018c798818b12a9018e03190dd022609c409290052cfa010c21b800721b20554355908702de419c86b83af00b6437c08c8fbf007201cc2e081d1031e062c8709035245602d4b55415581ee030606084b0824b018c86e811304e24dda08cc6ab210e0464355908706ca0492031c78700c60d940aa478780c61aac843811982f240143c390350232437a0aac0630d56421c092c12506724012031c78700c6255479840638d56421c0c790e10312419c3c3903500c6435c7df8113008e01c486f8407086a12f486c90db08a605523c3c6ab0913062c8434125824a3cc21e8c42b21bd018e0318163883e438a031cfbf02c63cc422e80390d56421c3c3806325be1b3c96c85131bd9058e7df8489008a010c856900521c615b422e803907a21aac84386dd1bda058c33ec18920cd1226355908721c6044c03884890f0e3efc12790ad0ada117401c83d108ba028436e87a70cfa37b23c3c4690ecb063c87043d18f0e0f42244d0e3000e3efc22e83c7014211e486986090e3e12243d292d91bda056cbe1471f88ca436a355c6ab0de7065c86a45998962382c2cc80c4824b049486f46e1897e3862355d0df023a40d233fc7bb09e519f628984868c4f117c24346218976437a2ebc45321b5174e21490e28b23065483345738d564342268c65b0bbe4c021fac2650bb20d9c2e387730c4e208c73d43979036067c1fb4395840a51da1bec7532439082e079820a865f08bc34843238dc2366a18ccda90a1a359215fc6550bb2531a13ac37d2ff108460038b76834b09c40a1816b84e2039c70e411b892203869c0849280270c4c07d84070806044c82c818b0266004c852901f02423dda043c11b042203840438243044e001c13a831906c20d34146816b240a4dac31b80fd01ee008c11f416b857e5dd4329832316662d6c5a381a502d50c8e2d58b552dea5f3218cc007029204aa13ac11b04220384121800704ea04ac1ec832e84eb092c1088319000e046c1b0828d057e021c1a6837f04ea39fc0df839686330ea433084a507ea394434292571c6e593213ac00702360d84108828d057e021c1a6837f2332091c125824304ea0de4150829f07de1a2c33d8637096605e41cb42bf923e24842d5892484eb001c08d8211069a0d84043824b051a17d42b985d30f3a09d433d868d155a03c42e0802724ae12bc95d42758c6e19e425986912b163eac15f411b8422091c125800702360d34a208275091a2dc215fc37f072d09d6310887f0881046e00380e104222dec13a848d023509d61238c8884230384003821116d65424a268ba91b36001c4f642118486001c1b0834d04ea0afc1ca8210857f090c0438361069a09d4125800716ee17d440b823f2332001c01391a508020dfc19182be84eb089c00382752cea158411f42758d360ea413a8b671646245404280fb06321b24411859084eb1a6c1d484d10b5e247c5968b8109ca0fa407d8275103a16460658ed089a31a6c1d48b2f12422e0c27280fb06321d943da920717150e561ca8b670b562d921cac5b90b66))) (q (ReplayFast.packedGroup 6 0x2ac24387a90e2e00cc0d8403d80fe005c86e853b0156436c2378009200a101c02590d7007a0ec422787848097027486c8407002e00e47df807f21ba14ec0049005086a437c798804b00bd0276203801700723efc03f90dd21b6018c1da809d21ae437c25d98110f261c5c0258de4813b436c1da807f002e437429d80ab08de113c24387a701263ab4c0840938c4201fa00bc081016a40d4004900500fe02c4b4292bd0e2a027c031809d012606c42978017080e124204ec07f016a40d40588009200a02bc86d846f033e01e4031814d013a028c7df81a51e6102c625c84c3016102d604f90db00fe11bc004900521be14e405a81910f8e419a05ac4b9097602c6b7b90d8802f437c04f807f001240140318e870a72017c7988439002e06c404e8fbf0143028470e40179d0e1c4c96c80171c3a0024802807f013e14e402f8f310872028608d8e14802f067c004900500fe027c29c805f1e6209c40a18fbf1c36005c0c8817e802f10e400b8a3280bf00bc02f86bb0e0d027e004900502b6059c70e8fbe80ff01fc86a409580125622040c009096d01fe0cd90e0807300248028167007101ee00484b28097056c70e4017a1c6012c798801704b5012e13e803900f6002421c804704e2012c47e825700fe0b540e681b5210d01fe30c81dd00cb378cc40404b84fa093c86982810ae5005e00b8049885e437a01ac285055e181474b40178072005c79880350872002472896f7010a4364310819521c100d600b8f31049e434c04f8009200a00d4024827d009601fa024c039002e0124798404b8012401483380630dba1bc46f54049800e09c421c805306a608241f3401780720024802803500c60174b1887df0d9a1b3c369928b25021c5c97480171bd6419a00bd0d304fa014c004900500c60124872804b253e436423a801701a9012e872857721b6012c86c8433077654548e4404b876a11d2024c0630c2e0b5424a8189070214bc0d990868073002480280390162419c05780808073437422f90dd01420024802803500c62022019c15b06c900b67f686b9012900260048049206a00b40c581990a9500b605a90d90072435c743802d1c1612c431b864523825c94798840700660192016c02d001238047df86d30e2e012481a852f00c6062c843815f0322419a024c04900720302024c03921ae437c024842321c5012605a90d9007200b4743811920ce01240258f310086001c07b8e0b096218dc322806f2e49012e843803921ae437c01680090a5e018c02580e0809300e486b802d00120494870854521ba0e3409a8f310092051a09ac043026e001c07b41258232419c86f80090a5e018c25e8135216104660c4819521c2437c25e80b521b200e486b80090a5e018c843854b02323cc4070867f0da5046621b8e0b01090386019805e816b00e486b90df001214bc031840b016a40d425f96f90f6e395c1fd8ff70b22438205ac03921ae0ebc86f840b00c6062c843904303324382025c6d30e2e057c0a34039a1be00b4031803921b238747df90db00963cc43558118809702d401c90d90096437486f80090872049481a84bf010a14ac26940b58072436486f809b882e438a025c03921b2437c20880090a5e018c35584f30f6e4a2c1f6403980a2437c00483bb00723cc421a80710c4e012c86e85d31f66021201cc03921ba012e21984af23925bdc332805100123a1c94f84930d4209ac8f4403980723efc2eb804980c6437c21596310dae1eac04d80090a5e1c7c24340399c0200b686f8009005a3efc031803921ae012486e8179210e14bc0ad80ab03621c6c3d5841d0e3e121c22790da809300e486b802d1f7e05e4843800902b614bc03180491e62028c0d887150d66498c8714049805a3efc02480091d0e012c21b80e10111012e86c803921ae0ebc86f840b005a3efc0bc908702fa01240ad800900c63a1c044804b0536150c82190e0809709f429780631d0e434c05481b10e2a3ab4390922b21c2012c2a190ad052a00fc86890e303aa377201cc02d1f7e05e4843804902b6002401c8183016a05ac79840b5a1b214bc03180a303621c5438b86b3016a42b40db841921bd02d670a8e87052e0a4402590d321a21c147204039a1ba00e486c8467005a3efc0bc9087001214bc031815b0156437c2a58411079e110201cc02d1f7e012401c81571e6100e60168fbf02f2421c004852f00c6056c86e80ab03621c543598e8b07a24372016c00902b614bc05a8f31005a421c01c90dd07a2026c03183e4807300b484380b51e6200e486b80510012437c04d815b0a5e018c0c190d908320f966f89630830710ccb7b92ab253e366c249402d816a056c004816f20ce00b4098c18b206900b6031802d0a8a438486f90b10dee4a5c781850721b500b679890dd21c600b4031842d0bae0f9205ac009016a04c4004807b033e152c2a8868d032a060a1e7c1b1097e0f3c3884157886a039c03841318072435c07382708073002401c809d016b06fc8434039a1be0f1c0ad8039206a02d479881310b3102d60318dfd21b502060c89034807300e40ad80090a5e018c040816f210e06c438992d908ad020683380b50072056c23080810db21bac0ab850321b5115e040845721b50fb6b5390da87cb58c404d8dfa80cb3cc40318064879f4a2c72b83ed002e03fa1c6c45d028f) (q (ReplayFast.packedGroup 6 0x192c1e38081292d04be11990b2825b144428584df1a690486263866d08da13fc07384b7024213a40e241218c960f1c0408015292e02f448681ef16e20406afe90b281bb001c5b840c580ba031406e91f0818b0c642d595d123e1017608082e9000e012406780c913d2394409080c500ba348c2db815880bb39440bf805d1b1616c46c1405d9ca205fc003804905b20ba40908003025e139c19385b10cea200c406875d0d8e0c7c096822700ba60741b181cb135d0c9e728817f05d2000c5c2836303964e2c6da417f85d2001c2db8893170a362a090c17f0b6e0484691417f82fe056407d8d8282ff16b42d88159024303ec6c540c581920ba400380490006033c4f480c50202048402e957a8243001c8128893000639440978f07024227041fd84b682430ba4096870323cd040617480070092033c38680c9033e048c08a8121080205fc4f48003018a412c211800711260402062ce51018905fe386831908820c9c21140c5832203140bf922f2b9d108e72884b3096e0314211432786321c3419384b708473c54825824b08450c9e0cf83270322446c0bf44419e7629da193c3191ea60c9c79a84b30b16129c25284051ee9100672884b3096e0f6c8d08401000608dc18c84230332152c5ac85fd04e22442211cf15206e10d42c590588803001c73f8f1520960fee81c96d885d30ba44da89ab07f316dc18c421d80a608721f6c69b0b9e505a1f2d30f21650f4655183a515550f3e5bb8015233d0f069e58db8876f0b643fd921c876b467c00381f713590d8e00383628763005c85943af8ca2201c00a8672868f04948cf41578b72055c9ae40d18ad25cb41d788ff287a23ec1f982d912020344ad289090b5e0a3c1f4917d068e1f42068c4b901a21e8c1e08400875f173c34e83af06f2094c90243af8ad20bcc4b386372409050e2ae8142873f1764aa082d90cae206c41192470fca1b443bf921d0b8a0edc059838702d237621cec01526dd02ae18280aa871b0fa48bc432f851a205a18bd4450b390c360d686bc853b0de42ad429b8b6e182a14bc34b062d0a162b291c48503157478440ef822603ba135c5ab2fb908662d9960a83bb4cc4317958e838b137c04241a599e62364a9f9867034a000c8fd895f235d06de3ca930e836b1e54afe41b3834a15bc8fd818310161b1440287e5002a618c4af93b70c1614cc8598d191a365c3456941a5a87a366c00b98728307000c91a416baec602120b3c3610ac5058e8d2827b2699057e33283f92a6604c20abc5550bbe206c40e881f0fa61f3c36297f71f92102430541478cb6177c2c741438cbe49142bf41358b9a0c8a098c4a50b8504ae55e8de118ce253c07d8bba812b0254555412583de0c9208cc1ef179103fe289851a81c3001c4d640d5add25212060c3731559018e33680630cda1c8c060892116ee155c06a89250f1207bc14940d58b6e4dbc5bb406380c6249a060cb77124e1c8c2f386fa809f0f6472e804f02a902d61f48012802f02d400b8bd6816b02d400b8e54816b173435080b51b361fb473587a3049a1d9a05ac5cd0d425ea405a800703360dec19740b58b9a14647408e611b36175419f8015276d02c691a8805248e0bec4734017831e4f9c00b85cd26ae4742057c01b067d005e0e280168157013c07b4017802e08543508549091a02ac003837a8157366c2e686a10f4602ac8f793710ecd02ae35086350cf5005e2e686a11cd6005a050c6532601005e2e680ab002e0e7400382cf2cea18ec050848d23a2366c1bd40a1831e4f9a00bc0a1015654bc2e680bd0afa54b42b091c9031a062c223823f002d028635080a11e0102ae2e686a12d750286a9785fe813f2b9c2f38ae4813b1d1c192409b928e5ab204ac29d1835024e5bb8081802a3ae203fc3d7263501ee2ec8eae80c72ddc00a9235100646a403189210bce3b42031cb77002a48d440287d300361f9440191a900c6247c8cf81ef0cce1ccc192406380c62484a6e85d50df5018e5bb9457285a13ec48d404b87ee2012010c02700420892024d27f025500f67b2830d214500e6bb1906326c100be13282df0b8d00b610c859f2a2d005e18c839f224d00260318009200a436c00b9087005a00e4798802f007a101c04a90d70866437405380610d9e4a0402484531f7e38740ad804d26c6383c833404980c600e4798803d080e0024802802f005a025486b843321ba029c03086d70f56436c23290df002e421c24385370ec900f6024803d0012397a024c02d07fa0f0403d403d805a0eec31380391e623a1c871803d21ba1bcc81a80a11f7e01240049005015e00e479880632c621b3472b80fe807b005c843813100c600e479890e3085a0024802802f014e01843668e572c6500e601c90dd21be438c214802d010210d41dd862700121e3a01cc02d0012020472896f6805b005c843818b206a00b486c40338a8a1242016d0df097e002480290db00c658cc37f879701365a9a00bc06300fe005c86e8039015614ec7df802d21ae38740ad81b10e2a00cc03f801721ba14ec03180ab00723efc01690d71c3a056c0d88715257a0134044803d033e002480283bb07c248bc0c890352d0a12e476395ca8067005c86e90d90066104486f4033a1b60ed4756801721ba024cc08402d802e00e47df807f21ba14ec86d846f00c6113c0168f3102c6) (ReplayFast.packedGroup 6 0x4ac33940a780d61a94bd3406b817e382c1ec809700d6006c188406baf0a03ac0639345017e01ac04b83631c1614bc20384b900361ad4a8d85f5063213c43db879b25161e9c89c96a7226a10cc21a9147227e3d642d580a708ca122a063c0bf2946025c00d40bf81d6025cbc284a51d0219841f983a90d1602fc10281e905420adca4c88150ad652dc32d85e7260102febc28e0b07a60f6c1d48e510cc2129434583d901d64db401480bf019a5812035ce0b244a131c083922500d61294063852b09a9031e1928661067d01ae07584a52ece031c8ec806a818f03f408180db018e06542698189086a050207ec3d32f2503ae04b822f06fe129492085ff06b103a675f82510e4d025e04b8e0b0732025c0748de32f6d025e09380fd1c160f4c2528e371ca2037c0148237094a4abc04b80ea81fb394425280fd021904b613d8eca825720143e9874c824f394439781271c1603a433484a51022135a093c0e9012e19a470580511dfa551a086c00700b903d60f482a681d34ecc3978097094a03a43ff92bf0abe35c2074cee70c764ee404b84a509620f5c76384a52e5e03a403886d481d318ec1ff821280bb017407b40cd8ace075c00f8582812f382c39782ed05de00a41e9863f077a19a4b9d405d80ba12b4bcf405d821a19a425684d505de01740cd833a80bb0c94a9f8a6e803324a437a812680230924351805d00223f0c00c4011802201743518019831a092c1d1401184e2017412280112d620e6c1b9838f09620cd400c84b680bb1a8c122801100ba371c14985fe80bb39a41d5401181d20042021c6652355004600880430492092c122919900ba0a8414f8fa72a020d9202ec0970022010c12582451d0203341d283252ebe03d4095901300ba4502095ce511381033604b91990022010c124824b000e09141138e81070249ec066812b018a03d607a9446825722947eb911521f63b344878a970556033c3f140f58022092c92540cd8632080c1e88a970cb60eda04bc0cd003e09140a480708023010c04b80e906e246dc1b9868f008609241258007048a3a041c0801f03a24fdc03892b50d1a1a3c07a80110406400c8069009202a00dca1b874b0e420054100861d0ada189421c901081eb4ad425b8271064a3f0c06288a50c562a5a074c239019b010c04bc4b7008e6202021c2490496001c021812d02fe025c35183ab0d120dcc07481e7095e09c411f82c91c7d025e124824b02fe034c0cb85e3025a010c00382451d020e04066868d0d120dcc1b880e903ce0d9413984af04e2025c11f82c90aa253f499980f51f763784192812b037204747e38fc121021c2484741b9937a1c949a18fb8819b0924125817f0bc6010c12280cd05520a841b2804103c61702066c1b9048a02f40bf82490496001c12283ab0d4a089c06681b9074a0c9412281bd008617040f1927b002a22920dec041280657020dcc22704960924003817f07561a940648e8103722dc40768c128373001c0dc8e8103f906e606482271d02195c1db959a819b032474080cd155603b454b40cd9d0202f41d286a507a22c0c4838a91019a5cda0bfc2451d0206f4192833e81eb3a0407a8607163e0e94588412d800e079405f82f0824f3c5c093902a82435d8c1fb875e822f06e4a1a410f8a4a3ea41ff40e38faa572c21040ab81f65cb2045c007170500c601883fc810316ac2d7986280fb006c3528063002a038c03e80bd0156022c040821b04a20e6c07487270af1022e107836e810302ac10d808b010203a2055c1cb06e64bdc10481c480fb006c03e90410396030407880891fe501f600380e31cfe1c8c0318015064a4b4c12880ab1fc6045c03e40ab9bb602aa071c35b003502064978fe280cb001c5c64063824205fc00a810f0a1a04b42b4872300c652d40e484c92446039c42583c701c6468496180650102193c75c80931ac246d411e81ef06960bf2040c0811a79018e096810f0a1a05fc00a806309ce34f414183c70103192c0404283896e540c0648b6d24923132031c015130225dc32786731d7220141e39247096e540c064806302b308cc4b0412d821e14340bf8121025a0d04a5a81c9030e132491180e701c6468403280bd041a3852096c10f0a1a05fc00a812d017a2434a628e5d03de03240ac81eb83d60bea0acc29716d904b6087850d024205fc00a8d391ab6139c327897d0ce6469c4018d5d23520afa087c12102fe00543258673100646a4087801b0e4628b4181812d277e0ba2096d0410a3228b4a718158821f0a0c090817f002a192c33988050fa6200c096830311e202048cf82d70f9219cc40287d3233e00fc1e3880311e2155c3f282dd09ce2df469a88bb2b6e043a16ec7d3233e00fc1e385570fca0ed44d6882d12f2043eb4882dd08aa043a181cd7309ce266a096c569002a192c33988050fa652d40c380e7078e013403292c31d7215d40968da4850704840bf8283296a061c91184a709520c0c05e82211c290c0e090817f002a0a0c8d381c90c9619cc40191a910161b146cf8da10bb2538c762860a85070a0c174cd6f09ce265a14bc4e713590a0e05e820904360716b25949282ff05fc00a83eb0c9e19cc40287d3068e38e20bfc3eb09c661f49df882082b30a0c00b8302825b07bc14b4121898e0484096815929ce139c6b6850d07850566a6294b5296e))))) (q (q (q (ReplayFast.packedGroup 6 0x225a039c007100a1dac9cc8b8d002e20143b5939916e1017e02f808f100a036400783a511aa003c2b7807281b31f9403c80770b9101ce0398855100a1dac03b919b10b101ce039800701b101ce402873f00ee01cc14481ef0ed64e6400783a5017a224206cc00f074a201439f807300ee21f406c80bd001d023e02f88050fa6023c081810d8fca38943b5810c824f025c046410d821a2dda081c12f001e000c03a8079067a0b9cb5881ef1d1a15c445885530cce191c8d8906a811f001c402808f02062ddc402876b021b4e6444a41038fca003c03b8eb31c625dcc458408f8ed6001c9ce887c80bf003c047805f100a060a053c00f00f201dc9d4818280bf1dac02f408f811e0bcc441800f075e1db40a2405f800e0512007c141014e017c00740a7814e040c086800710a5043608180a7001e04342898868821b040c00780a7025601d4039810d104a068c067816d0e1e48348e195d910a90436baa812a820704ac0398077021a040c143873d235253849ae88b0820704ac0868103024e4e5c467410d8206003c08681490a2620ba0a4c103000e2dc400781a3020604ac03a8073019e05b4387920d2386144c467943d11090436081800f00e601dc14386f90efa144cc3f882e820704ac039810300ee04340a482872b4a22c49de873c829305cc0ba9755029105d603980772b0d05ce0b98889272e209a0b9d43d1cee20ca086c103001e04ac03a807300ee068c067810d279a05b4387920d238605cca1e8017110d05ceaec88888207001c43d400f801e05cc00780a7020605d442680170fd505d60078073028220fc053883900ee0a1c39e8b17273220f2081c00f0205051643993991115029e053850f0a2a22aa053c00f024e211c05387bf0289029e095869d001e2114097807500f214240538842828b1dc40a241038206211a0b9c0071075056603a807706d6225a0a2c00f00ea01dc1b5883c824f003c081405f8a2a2262007c00f1192049c007c00f00bd046e15e84d0821b01cc03b8144811f001c439405f90920432007c15b011e003c03a807900ee14bc34e811b06f204bcbb493ed02ea0a54834817302e2402c8458159220e1544203812300be06c479f871508721bc4b94910282eb01cc03c8f9b03263f6a08dc07900ee1b040a08007023505660b884932139046e08d815926d6062419c8f9a82b31a742a681952511046e08d869d27da06fc2a68195080e14bc0ad8f9b02fa49ec03a807920fa3fd4832805f1e39046e08d887310ea214c438887900ea05d443e815911021e8c458828f0fa22c5ca1e92fb10dd056603980770b72120414382bd02b105d634e807300ee005c57d88811162120414382bd0b660566736861082370fcc0ac81a727da046c446888b02ee1d043a286f90f721fe43be8175112e535c42f87a311220a3c45841758d3a0af49b9819f0aa211e430885b302e905de03980771c9222441438017112d056634e963502b105d657d88b082b30564728817d02ea3e6a0acc159023605dc44784e51119069e03a807910c221649cc87710f7e1424432417782365694446888f00ea01cc458840307d23f7c0bb90788237046c0bfc0c926d5056603980771056209441493990ede1be47248287029320c400b8832828b0a1cabc937282833a04095412fa7420ee2095c8c9024f143445c411b9c8e4e62086c8bf0a1a22b2081c5130a22210207ec5b700c9034e1c180d30b5a1d1c2b540d3800e56dc5b8409b900214c4928401181360b4c06993d50d46044c07e862504e251f400882572b8a011421b82251cea54ca008c0d302260042069c09b27aa0b4c12f825d0daa08e407e8e610b36165c08180d303163be4b028f9e8207065c0c682ca81fb049c2f1409b85a6026c12e814501fa0cac11b825f27aa17fcb6985811df103f616985ee81370b4c089810307020b4c8e993d504ee043493d80fd048a0b4c351811b01361894093c18d1f4d026e21b85ff0135046e16985eb1c7504360898ec902260b4c081c01104ad03f618c8015222a3f5c87d9229055650dc55b8b150e961d241348ed325b2136c0048245218a11c40ad832481eb05644d640eb825e2dc2057c0bf012e02ba06dc3bb290902fe25284b3094a12c4bc2806b244a02fc2ee807101b6031c04b80eb07ae0eec365811b0fa903ae2529785017e177406f8029096201ac8d28de281b71294319822f032e4e32063c0c70d0a0ea2063ce0b1ca2025c25286612bd60eec06f923300d648dc06a8281065d02fe25281911ca203c406f817302de02fc3308e0b09ae3ff41dd80a7005248dc34580f4817f3944079817301be03c4912806b012e129405f80c70cca4e0c03886d52dfe0bc40ef81e9054e1744b7540c79c1602fc0638e5102de05cc0789225032201ac7fe80db0e1a1e04b96807110225e1426987d5092e3e742a140db9ca2037c2e883d70442252a05fd225012e0d8c16680bf019b064cc4f40bfa44a025c1b18e5102e601ac9e982cd018e037c06686b7053e123c12182512ae6382c1e383bb0faa02fa066d225012e0d8c7288173059a05bcbc28193074e1a2c94740c7859e39442e781732f0a4a4205fccf330c6069c28b83010fe60c62053d78500d64c54bc6406baf7202fc04b806b018e0e9405394a2818f029c05f8e0b07b2527c70583d9012e193400a80a7078e) (q (ReplayFast.packedGroup 6 0x4f8c98083c5103609fc3b5919b1671051e2d5814682e7194c04e824d30c6177cad5809d049a618c0b986c910464d720b9c09d0b0a07440b981d52e5a088440b808484430b6487f41d5813a5d54c2e41d1813a001c01cce811695003e00781730d1e1a1c04e80391ce21744c318cf3000e2d2c59c8b7716ba0a2c1108b2328860b042ec865705be55049dd8775103607543f2826b03a21114ae3428b8072174400780070d1e02743438e7119e6618cb5b8b672b4a614201cc28b001e02740038b3915160ba4a1e8b7716460fccbaa808500725cb2174c173001e001c5a5809d30c60af41c2877723524d74ad28b668517001cc28800f801e0694347809d0d0e003c67994d730c605cc1458c9f0d164c5455f82d907ea30a2145c68f0d0e003c679868b262a579c3478687001e33cc04e94d730c60af40d284d128862f74ad28d2884431a2c133400f82e608846498221013a0a2cc318cf7001e179c3d18cf4801f088404e828b30c6003c56681f7244260a2039c07326b9099e959809c8443003c2b4809d04ce618ca1e8511272e5cb4bc6808504422b4c5ea82e783ee5fba110c09d0ad25e340428173001e4dac90280c90c6e12c41e3835f03ee51e464f8bdb05b20882133c26705171a2c04e92b305150afe2ef87da8517003caf382bd03ee379c6f48baa84cf1444007860102e6027455f8c9903ee569464e80810bbe0f12007c00f04ce33c42858cee84cf003c288983c84ab03ec133400f801e576404e400f8d1e02743438e7130c605cc12a8bcf19ee226c64982d90bb2155caa0922104ce206c41181fb03e6491c3bf9715001d099eaa096071ca509562b4826704aa61f2133c5690a1a2f4c16c809d2f1a0214b968173192e088634580d6836702b413341739d020276c338007036600541738cf30e46060c40287d302e60f3c5bb92b1007e060c40287d325620f1c40191a910161b143f28e0b010a0a2c04e986282e7619c1738cf30e46060c40191a910161b1440287e50ed6491c3e981b3002a46d40fd82e9044202fc1bc8085013a05ccc31828b193e0b5c623428ba5621764a9282bf05150886c3382e719e6192c39180152b6e060c40287d310062b649588557078e5a4411042e9802a0cb2173d86703660b9c2b480150a020692173c00716ee005c1ce986285bb0af43b441b385ba33ccc3381b305ba33ccc3380150036026446c850116e10b76c338007002a61ccc28874327b6586cbf942d7a5c6067c0b242cf8cae0fdcc4c42c99b9e2e3464895af05f10b1e8c1918f0a0e41fa156c8e725fe0e22155d0b32ec635e2153c19310250496092930e853f39441b64289874a51aa0ffc2751a5e07fc875424d8512173434d8e6b049a1a0a144c5cd0d36005c146960881170f945b8402b811600ac96e8d8280570a241558cbb15e6001c5c182a72bb22fdc0158753248e46a43bc829e85573a0404583190512360c1d28183100a000c4668d7b24022bcc1a289690c964cf4631898d00c659c452a42898632001c1448b82854f23346bd429f8d3a0a5e9188295af160e1a015c8cd1af60b6417a82f7286a07bc0648d8300564dac18c429386ba0042144c28905262fda144c79505110a4e0c18805248e0a4c9878c62852707bc0154289802a39ca0ffc1ff08a10a1e32985df0b5615543e287cb27460ab42c942838bbe1bea05ac4b901690a06877943284e7005c263423183062014923823104e602f40f78e2b0aba42ecb2b427b8c8a0b5c78642738306201492380bd03de08c417d80c91cb908c69df823084d30af445b8b76847b005c5b84231800e08c43588b8c846318048fd422184422aba10ed1d9043a160425a4221800e312c67987cd1671003e007839e843f003c40c4213801e480a107c00f1bbd080e007956e83fb003c11841e9801e3a520f2c00f08d5077e007953683af003c76d41d1801e4bca0a6c00f0299071600786ac837b003c23d41b9801e4c720d3c00f254d05f6007926e82ef003c16341759ad22bac1328c5a82e70274c3194bd00060d140ba821f02e505d69b78ad882e74cf4192409d82ea02740019235100646a440287d3000e05cc5bb8b672562515c1e38e0b010a148c5b0417382e605d435081f7064a05dc56b961b155d05debb882cf124608ba0b9c003000e060c0b9880482eb000c00381ef02e6201491a41738fa6491c1e7919f261e311a0b6d12f0bd244ca0acc6c30db612ca0a4cac529a22be20a2c1f723ba50ca0a0d5a5171504be27284eb1ad904ae5c78aff2b6e3682093c0150ce62014923930f021b282c28a8c4e820716dc19640f594ba14546a240d996de14544f140b1833e11e484e40a7824a16a2047c007024d01e632b935e80ef03245564075819203d2039c39726cd017e18281ef01920cfc00a80b0801f003c45a850d1189003e007801500be38943f387b925620f1c40386771c16018a02fc00f00be0e0400d807300ea01dc0c188050ed60dac44a4073801e017c1c0801b00e61f9c403818280e7003c02f83810036029c007805f0702006c03988b100ea01dc0478079030620143b5836b112101e6a97800f002a01e403b928d2211023e007805f0702006c0c188050ed60562039c07900ee15642e5405f801e017c039864b001d01ce00a8673001d017e02f8073100a001c08688c10a1a22ba039c0730762) (ReplayFast.packedGroup 6 0x2ac50f85df2b550176009800f028e0cfcad280ab00d203bc02e8a6314ba287c52f85ab0ca6177c9b380b12ead017600380ab028e004c00780692b4a01745a88b8b171e068cbe640ef8d3a174410a8e6a814f004c00780ab051a331202ec0ab1436051c34e94a72566518a009c013067e017418380cf0c9613bc053405d80262994325800709de19d4402924713c6044c0818e510e5e032402e80ee8207004c5328015021e004c532864b000e13bc33a880513c6101c0aa823114ba48044e481030c960434371410f80262994277810f149e299452f85b502aa0c4c1f481470a5e192c33a880b0f96201492387d3000e278c0e88a5d0aaa4a942248fe7056a076411687ad0e5107460a3801714c619645304155800e278c0aa80f4821f004c532864b000e13bc33a8805248e278c20381131ca20f7406480efa43a27da009c14707e603bc0878a5f080e293c272840307d2004c52e824d14c616cc8be401381de293c2728407021e100c52f83e9226216bc00997b4821f56940a340ef81de051c0d2810f1ca2101cad2827903a1043e0d2814701de101c00381132b4a043c12081d1abb2529c5f88c0309ca0fa48be85b30b5e301c00b8c00821f198408741a58156286a077c0ef2bb2051a077c007034a2df42728113028e2ca407d8e7f01de005c3d18b89171616bc82f40ef800e2e3c00381a516fa2ca407d84e5028e1a7420391ef0cf603bc32f85b3171506961f9814682e75f345c5416b8aae3ca20b2c5151a95040e0818a62824f31c400b8c6a821b07bc09340ab81b23a0419f80ab00060c940f795fd0219058657e87cd1b3d036600380d8828f5ec47e640ab9d020cfc07a8007015600540a3850113c9051e4fb851317fd02ae07a8007028e02ac00741558a0227da0a3ce5d07b202f4337830f02a902ae1c480ab0b7a03d4003850111cd03d61c180f481573a040a380ab1b5e0e0c6d040ab815605840a38383180200541df4161828e02ac7408a651b4605941b885cf05a205844b495d718e6033c4278261284505960b08e81160207dc60482d91b5a399c09f800f079a35320b0ce8114dd051e1398a4a8157001c7408b8f17220e0c5c48007002e279204ecd6f049a35d2042c00716a902063a9924723521de4995869480f302a40be4067883a003a01cc5ab07f1003e003809d1d02003c033809c801f00e464e95e3013a003c34e803900f218dc324866309662f64064921d0ea6491c8d48779052a1a5a03cc00f240a0272033d5a5001f003ca9f809c801f0274033956130ba019c04e985f00f2003c519800716e2529ca70972c801f01e4c2f809d00ce197c007800716e202040638e511c161e8c56980df0a4a01441dd9863005252eca408cf28103617c03c800716e20b64040815b1142019c00780850172491c0559433286233ca05cc75f0ef2206c8fe90ff070a48c49f182b50152149c10740abb0be01e40038b710102067c923876b286a2b4c1bc81652165020603c985f00ce02741c387790ef6491c3b0800716e20b6490e94331ca647f406481ef044e0204728814319e5020604e943515a602fca7080ab010901e6c2f80792e5a06b403383870eee46a4a37808130c6550428e8d1081031e8c04e407980ce538404e406780724f6a01fc4c103ad00e601c8067000e05ac59140398072019c0038b388073019c01c800f013a00fc12698630bbe4d7403c881b1046001c3b5877f151607441c382151e5e05841bc89dc807f0b7c03380390ca60274679803f01020214003939715165cb4b9380fb0baa0c74b038ed0810333cc0a3803f8aaa194cc3180810bbe4d74b5b937d2eae01e440d805904525ce42ed83b3017200fc1094147a8820272033c039013a051c0338173049a1a6c67993972e5a06941d48084834b155416c86532ec60ac43af86c9248e1dacb9c88232866470c6f7849f1da207cc15985e704dd05ce0a3806705b2194c2c2986326ba206c40e92470ec208cc18e80c902e64dac04e41738626027472880851d020dfc13c852d2fc5019e01c8aaf028e30ec0b998630bbe1614bf98379001e027403393ec82e7161404e93970fe25c9cb968c290baa569c56a9316828f02740a39863306600e40a3986302e60274329943d272e1fc4b93972d177a17549b38ed13076067c40d89f106f20fda0b9d8350139051e01c809d02e62a64ba28601034a02040a341738bbe18042c2800f02e607541bc80670d210756133970a82e7027434e9873013a1a7c34e868d2fe66174039c5df0ca601ca0a3c5550bbe3b44be6860d2eae206c40e881f01520a1c29f87d30f9e1cc49918fc90f56116c818403982e6051cc318039034a07dcb5b4173800e051cc3185df0072194c04e8b232b560d245a5416b813a5764c28414780720274003943d1646051c16d8baa828f0274a1e800704fa0934679870b16461554329816b05e900e60a3817319e6001c04e81d530c64c4c01c421388b6084a0eac555000e194c04e93972e5a0a4c5a5943505b205ae3ac87530c621f1424c92d50b39051e0b98cf3000e02740a39863272e5cb40ea93e3103620749238761286a2dc41f9816b167107560ea8007013a05cc679814730c61a6c329800f0baa162430f82b7070a1de43bd92470ec250d4b478b3883ab001c0b98cf30aaa0514065817319e615540a280070ca6))) (q (ReplayFast.packedGroup 6 0x3bc34d85cf04a648ea077c013017e261c0258511132a043c0778996821f266c4ce85d90a22265402585572b4a26642fa85ab04d60bac8c8410d9b322be40b18d92820317646d240abaa7e012a027d5d90097012c02780ab0035031606794348157013c08080ab0f9a043a055c0ab002604d408080c5021a09940278003000e4f7c5c4410d8156180408c41018156180408681010233049c8594101821a004c0808379009e060c402876b248e000c025810f261e07bc05e82d71989043e0868007015608f45c4410d800e03140278183100a1f4c055810d021e2dbcaf0800f027e2dc2087c0c5009e060c40287d300064ac41e385571006192cb48410d818a013c0c188050fa602ac62795e1001e04fc859410180962b14027800325c6060c407877f070a02a443180ab0c021bec15780c50bda05f2062c101018a013c0b08210820302ac09a8012818b03146cf8101009e02ac0098747030620143e98003021a4b8c6a48da5033e0a3c72a800e821b040400980bf009e060c40287d3021a013c00987470c96350c8598d95117a087c147930316e20464007410d8306200c8d48511166234d2080c04b199103162b7804e8157013c055856f018a04040038b888203013c325804b018a006c0c1880b0d8a20143f280150202001c5c796c916dd040610880c5802602ac1bc827d009e012c00d8183100a1f943b592470fa6200c00a864b018a332c4638dab1b4246d42ab92b103f60f1c6a5923f05ae0f2c22a83150c610316062810118dd040e22684628203012c02780c5185e005445b82c118d602ac0278015116e192c025801b0306200c8d4880b0d8a5494a71846904fa20143f291b503e65b24b9188a90e750316027864b0096004c05583790036060c40586c5100a1f943b59247002a0b5c6628cc92d92329a055c04f0096006c06281010156040c57e85d90df5040e027804b297a331416e8d9e8157040c062804f0096006c0c18805248e04049878c6f002a22dc027804b0036060c402924702024c3c17980c515660af405541038f2a013a080c0c5009e012c0038b5116ee0b7454740c5818a001c5c740c5809e0054179812b0f2a012c027801b0306201492380c481b348d4407877f100646a49ef92e324a20e1437d82b3015211dc7cb40c5a61e31c2055c04b16a24c3c617404b8156031457a80ab018a31ac0038b89009e004c1b981cb002a012c91a40c5809e004c1d283450a7a001c5b890b3009e0e94055804f030620143e988030006192ca5b816b0e9902ae062804f002a004c2b78569000e0dcc055801703962e3c57f8dab024e48d4402876b24925d6479c40c5809e0054003936f16ee06d463740ab809e005405e81ef02020372027d4a3000e2e440098c73009e0de40558c09018a575c8d381c91b5e0b3c6d640c5815630246398013009e02fc6bb8379000e2e4416d94a321fe1d7c3b083f70ef6067c0e58387199902ae0558013009e0de4a5180e70696625a055c04f018a003c63981030f7a043c18c8d4d0156368c1e6800717220b6c08681ef01b1043e00980bf1aee02ac6d185af0e6e36b2086c04f018a35340558da3001e0f343718daf0b7212048168dac8207003c0038b911a9a02ac6d187d10ea61fbc147930f063207bc3718daf0b72128c6d640c58026013c05f8d770caa0a740038b9118e60b6ca5180ab1b46170434c8dad0aae040c3a9823301922c7425b84990c6e18f432083c7207a4e0411b86ed0189040e0558da3009e004c14e94a30b8236b42ab80bf1aee19540038b9118e60b6c3e1969309322c7411987590f8a23c40348daf2e4600e41308394809f001c5c88c7305b6353428894a30156368c009815b160207dc27695d705ea1d4c8d4875d162e03d40278c0881eb195c91890ff25f61a540f6831c809f040ca51800f002613b40038b910156368c58081f718e603d41e3813f1c1612c46d7863d011a013a07ac007172202ac07a8da2820735340558da3079a001c5c880f5960207dc63982db01b3399c6d640ab9b5a02ac2e8801301b20c8c6d740d981563b1c18c80131a9a02fc9df8d77001e1964a9c821681572c040558daf18e636b40038b9105b60fd2055c0172945013e5c88ccd057a379a009c04f067e004c0a38e77015627dc28a8be28157051c009869d01b2069405580cf8ea6491c8d48779052d02ae90e80c909660d8431b9764814f03e40cf865c8027004c475851512f1013e1c1804e80bb203c3bf88050ed60e1c1c2971b06cd013e00388e7028e192c0278a5d017a005c0f78a63002a055433988051016491c3cc82fb0192394472e84b7149e08c400783c709c6297c10c8a40809f3d240278325041a1454009815912f1013e0a3801701560c940f7804f0306201440792470efe0bec0b2851506860574653404f802a1404a314013800e044c009800f00ba0c9402780f480bb0cfc08680a7020602ac003810d16a2033c02e8ac50026003c0a3833f2b4a331c0fb9747027e332a086c10f021a051caec833e821f043c08181a3028e0cfcad28007294e05ca087c10303460cfc08781d083ab30041268c0683a3004c0078147000e2e3ca1e848d165224f49f3410f8206051c19f869d294e4acc086d4630207017419f8147000e278c4e4810314c6005ca1e944114ba27dc1738a4e8207051cad28a5f0ca6) (q (ReplayFast.packedGroup 6 0x26600d804f0b9a0b4c35180172c1101ce57295b716e9013e00d8073009e0e94007809909de0a7c49980c9002a4d0204cc04f00e60e9491c80992672032400988030f6239442868d39240e25f204cc3a5284901ce04c88f500e5026604c828901320e94325809d15c6500c009867510061ec40258c0b1342481c05f8d78813b003c04c83a5013a16f47a6409d8132123c1d28f4d001e026416683a504fa029404e940300f6356c03d85111b6502760ad83810226071c1ad9097222202a48d785e5035e0e2c161409980e60054c0c4073809e0e9400a832503de39cc620404f81320e94641404b8a16004a015c72b1536105c2178f4e8027013c009802b2931004e02583f3009e00ac07a8cc700961a74039895701562f04009800f196a100c4e39566809f3a040254013809654fc025804f0026031c025804f1d0200ac5e0809d198a51046658ac52f72331c003931316a10276146804a809f012c146802b0096004c027809d2b4a3a0466380a712ae60c49d295fb08f2146436f8cca814f012c04e91ef00960274740802b196a569434e804f069a2f044e380fb1a4200ac6638ccb0bbe16ac2fa9060813b012c74080ab005632d46618bc100e6255cbb58c2e80e7012c0b38012809f00ac0258e81198900ae003804f0056012cbaa8b70809f012c015804f171209345c78b710d3a01cc007809d16fa26b427280ab165203ec73f8afb20962e2c2d980b4813b012c1f9802b16e101ce015804f277e2e22034c3d707be5882027c0070056013c0558b28809f001c015804f171e012c5b78b772a82206c5b8826b0281013e0278069000e00ac02583f316fa1a6c06b82df167901a601580dc809f00ac0709397009500ae025804f00564844009404f8096013c034865705b200ac009869d014e01cc04e40a7809601a416c802b260e555441b82b703de089c1b08256813b004c912804b29c2042a039c5550b0a15a434e869b244a488ca5a8499078e3ba4377903c80d300ac034804b069e158c0094069809e00ac0258069272e301a034c04b00d25384601406980d22ffc00980730a3e48945f84073b006070a034c04b06c2004cc1893a5272e136423c8519180e1b7c601404f802600ac073804b296a488c91280ab009e2fc403981d5049a0a341718643001e3fa42478bff1806572c26e838c809f00ac0099225009601a4027809d033e0404a3781ef187e5fb437e409d8026012c015809d0d1a484204ec0130096039c0c081910cb901a634e9634809f0b64009802b01ce012c912804f1ade30fc6c996a3014e51ba027c0130056039c0259223051a003c7f486430d5215aa015c09d00d200ac077804f035a012c16c8657106a04049139331019207bc1138e511ade0a340a1409d81565674027406981de013c0d6806903ee040405594ea805701a4077802b009e06b40fb965d013a0404638804b287a2eba04ec0ef009e06b4034802b03ee040402586012a7e0432015c0ef009e06b4034827d0096043c16c8835070e4cc406487771ca246a4015935d0139043e07780ab009e06b4034804b00e6075460185df051a3ef4062c5b3001d013e034804b009e02ac087807317fe0754146869d001e2bec60180c50bbe16cc3f78fbd2352067cb1e93d0821f013c034804b021e046408dc69d019e05fc90e41198096364c6ca824d02363662087c069009e012c07a8d93049a366415e94431b2d03d6ad2804a818b012c0ea8c030b660682027c0f500961a7403481f7018a013ca1e804b0f4648ec60186370aaa12cc25880c9078e552417d404f80d2012c34e80c5009e5694086c56900d2301c2fb82bf180503d603481f701ea366415e8de7216503d603480ef03ee0bcc025801302b642cc04582db0ea646a43ae8b17287a03d45ff407381563002034c073002602fc034410185b21d5a034c04b2a7e01a408088bd1ada004c039837901de2ffc16c80fb21fe1d7c364876107de491c411877b243a4f8c1c28387019207940cf8123096e0eb4138905a820303bc05594df035a147ca3794ea816313ac007407380d20e040258af9029201cc373946f2a7e2a7a039c0690702052472880c9263e2aca034c069009e2a7c16c804b0d3a03bc1d480d715d901a6086804f00961a74077810f075201a460081191add01a602580690d3a0ea409392050c9256940258101016201ca093c04b0d3a03bc60381191ae90406025869d00260de4039819f0a9a146436f812718060b3c6d2407380260de4093801300e604049b3412780961a740778baf18ba046616c80d6821f043c025801306f20e0408c87e11ce104660078119024e301c5f18c0517e216e424086550fd1049e025869d01de0b6409380d71ae9049e16c80ef0096055c34e80d72b4a34ba08cd78d0095043e02580ef1b3e300408785cf1b4209541f98d6e821f012c009837907021f849f6410d8096004c086869d021e46ec31d8f0a821f043407780ab153e0b6454f804b0d3a0a3406b8afb102e2bb2086c0ef0156043454f8af905b220d499880c91ca22bb2086c0ef0ad202ac025824d00260de408782d9017e0a341f7800f091e043499894de821b004c05f812f021a35b47f4976c821f02ac40a40ef81de240c4cd810f03ee58044b0410f933603bc481804b0156265c498824d2b5a2672077c27d12f2240c00983790096) (ReplayFast.packedGroup 6 0x24943406f80120aac605405d801215bc410404f806200ac2b7800912d20d6c03781bb28d500c616687fd0ade025c0318345012e001c75d808c804f1314722402392c24c3c4d6401f9042002605380090ad2013c2db8031074a060c40287d3248e01ccaf680e1003e008c01381ef0aea4e3c1e783c70cce09ec02e4027859a038404781c7025a1b92011c01f00e6002414e91a0803f00c41d28073001215a403d8637004e008c00f80e1011e0d1442881c70322303203dc031001201cc07083a50ad2023c79e885a80e7013c2db832503de46d4003832503de00c41d28183100a1f4c1e7403187061c8c02785b7030601cc003852f100a1f943e9800906f2056c33680af00c600c495885d900f6497cae3846901c901ce40191a9100a1f94004866d015e013c2db806300e6176404f925e80bb1cb4323404f80ba00241c180bf009e1d1c0498015194a32b491a8803235232bc00985230d25024e0708376809f00241c180bf00ba32c406b804e80bb0e0400a9235100646a440287d30cda0024057805d00e6155c958919f078e07bc192820b2166192cb488b7080e734f45988d5280bb0e0400d8015246a203c3bf8803235219b400480af04fa01744598d3d24a20e1c1c286fb0a4e02a4039405d802a48d440191a9100a1dac92387d300124ac48cf83c703de0c94105805d270204fc3a180130c7a003c25a8223019231541198b7480bb316404e8b8c809f34fc8248d548063060c402876b248e000c62b8b7705ae32ba008cc55261e2dd2004c009009e0e94018805d0126001c1a2801112162c1c57191bc8127001c1a28183100a491cb278b77024a2ae202ec0070062013c1d28183100a000c9008b768063013c1d28003030620143e9919f03de5ac40048345002200c4069832515c653bc48240318012013c16983a5068a000c0c188050fa6467c0f792cb06490026027805d074a060c40287d31006000c0038009171a192c018855725620f1cb488aba8063017458d800980ba00c40048ab88063013c1d280030306202c362952501360026049804f074a060c402805d068a1dac18980ad001200c2056c183100a1f942ec958d013f571c27d80128137013c1d2805d030620143f287d300060e0455c919f2e460e843b44009847600241038dee8127013c1d28345000e01741418a93047600245438b77074a060c40586c5100a1f94001831307025494b9181b30ed1017602783a503062014001920100ba024c00385d916ed024e02783a50006060c402920100c9017602783a50006060c402920100ca013c00383a50306202c36293d7053602b4001880524021f943e9838116ee0f3caa88718809f024c069805d0136000cadb804e8137024c02e809b297a07dc1aa82f50ea62c5c8d48357013b5a7492884fd0025026e02e8093009e034a049c093014e2b02049c05d0126013c02e8723000646d40f98183100646a440586c5100a1f943b5924701260e0c04d8abb10ae2ae445b958d2a4a5c8c16084690e75026e97182d724a2067c346963c81271c8c0c1880323522014923800300ba001c049864b2166026c73d8b7110ce0364045409381362c2202ec3830e8e017404e801280bb1c8c001809301a6480402e409d8e46143404f86fa812720140c1872280bb001c2768747135a039c02e813f0c96003c1e6809280bb1804546887716762dd4a0d85ad26064b0c97180ef269646bc0fc81f10356123423b85e70be6003c02e81b907920b940e2404f8706001c027809d1719039e0538b4c813b192c0c18803235239ec5bb404f89da610c5c689ad0c96013c54295211641013e3258b8d009e2a1ca908b36809f03f491a88030eba2e3416f80e721fe2a24027809c80e70abc0be404f802614342b4804f2466382cbdc83c7258601ca077d2e30a9e4d2a073c31306e903660f980d881c30dcc3428013059a03840e383a70756064c0cd818102761f5a070c0e10d0e0dcc16682a1254203bc073825681df0dcc16680ef0d0a0e9c1ac85fb08964e1a077c0e10d0e0dcc16682a125421a141c087550daa1cd439c81d301ce0e9c35785e125b5039e1c9822e81c31a141b980e1049e09444b840e18daa08bc13e838107260a9c1c88243032e0a443aa82351d064b6c357819b0f2217ec300817708de1e3206bc1cb0d4a0ca2063cdf721fd02d67b4843d001d02ae0fb8316814b029c652409d825209f4a5e8333169d0266b9090b281130dfc0ff405f8bea006c1b181a8808b03240754031962a0a0c58d402b813a013c104804f013a00ac02283e7013a3b24015c099011202740f7800700560bfc5b4402b813a013c104821b002a026404480070cda00ac705803100be4b42018c00f006205b2015c09d01320054074801b0d4a013c10d8089000e19b40078577014a3944ba9805f1e0a133401540a5813a022400381ef00c60ab204cc089014a006c00a8099091e02740f78007001e0d6c7ab913d16e210ac97f85ba814b006c027809d014a0f5c6de9328814b003c70584b10c6e18f432283308113013c2b7801b11ea003c0038015014a02245bb89ad09de4982044c04f002a140404e801b002a07bc0f580c9102a0dcc0e592f7011258fa052c099000e027400a81ef171a192c3398805248e4c3c0528bb8814f143400940a58132001c5c680150a02013a04ec0bd009d)))) (q (q (ReplayFast.packedGroup 6 0x9406182d30922033409440c386fe030c91180e904e204441b1902e818706fc04f40b9807201d411d8065000e0214b7487e1045e06340708350810b28ec1f0407580ca00e403a86370c821294acb407594764a7c022c0650072169430a861325de1a448dc803927224fbc15292232c725bfc06f817b01d209c4088804480cb00e421c83db086619ac06985c1244654cc11c82850c66169430b86150c2609748dc8362808b0d8c1654039808a00e404f404580720f1c03280850d364e5402280b901862cc4043881b248e001c062869b242201d425940c5a72e03fa061d23b0c661a6c003939716e2030c4bd8515134623b4a1d97711209030e16c90ff300e1d7a05cc045010a1a6c1d48065007247241e38d2f0d360ea474080a5247618cc05c8007272e2dc44c494a728762944bb88aee81731a6c1d48e81014a0c4c1bf9471229e161c2c5862d05be0fc2022c0851d021a6c9ca83a900ca00e4022408789c2147c0ee4045849a001c9cb91f3021201140528d79163a20d2022c2d9010e333c46594a70172491c02284b2810f03ec16c96a2810b00e424a408187b2123a032c0652a7e020401c8628810350f4740803901024e5c042869b075209340438bc517ea0c344994087807202041e380850d364e5491d86330b76001cbb884b30192144459280ab0185021634d9395049a0f1c605923b17ca18cc0038b710a2a27e4bb884b3154203240554081807254fc15140658072180424a403988f2031421c848d07b60f6401c80811d02033c03280d1010a001c902864923de2dcc5cd85df0c1e021c15b82bd04b22a4410285150b82279a068c5ab000e029c5ba4065891a0192067c48d01024dac0648e810d3a0ea406780d12f4a3372068d36b01923a0434e80d1277a0df208dc52300250346bd28cd8819f4dac064869d019e16ac69797a50b560b649b580c91d025d544ae974d2439033e9b580c91d02046c67180a50aaa48743a9944f002500e606283d9007254fc2468081814e47c201cc48d0102000c01c801e8103123400392050c920204a1285ab014e2fb2040d36b01923a0460f8bc7165e02041198bb4818b0314baa91c9018a47bc9b5916707e6481433181331c860324319869d272a3a04003852f0926005c4b396ed1bc6056cbb48f9f1c2a04b44d6815902ea00540688d2f02fe033ca174175935a0b644c5895b243a491c05c41599266005449a412d802e05640c0812d02ea2cbc60a8aa503ee0dfc8644175802a04ac0ba8be6830334bc00a8bf482b305640528d2f002a5e945c0417f92ba2f1c0acc12d01f641640ac8f14818b03940b980c502ef005c053806e82eb45d422c8fde80c71454031417381ca0054001414984e21b540b691ef01d205247a9815922620eecb7b91e11ca21cbc25281730596133c05d82b9246e495cc25414984e205b48f780e9025e05247a796f702e60b2c26780131ea2064438e41738a8a151cba9416da3de03a40b682711eae45040b087b3226615142a397532ded05b689e97071eae04d48a04061880e018204ec4070139026e203809a801f1024007416b8826003a0b3c411001d0596207800e82c7105400741618832003a0aec42d001d056620d800e82af109400741558852003a0a4c417001d051e20f800e8287109c0074141890a003a09dc40b001d04d6215800e825f10bc007412d89ca003a095c3e9001d00de2dc800e806b00dc01a412981ae12aa05cc77901720e1a093d2d50bb504968b084bf20ad04661e6800e822710ec206800e81c7038c007410f8a2200aa04cc09916e1043603d81f700f9042e23f800e8127024c2df41059d8e0392001c003062103f600182c881eb000cbea40ef800605d2074c0032bad0256001809481cf000ca5240e580060c6206cc0032b5d034e001833e817b000c18040ad8006546a04fc0032945027600184f08137000c27b4097800613d2047c0031b2102360018bee80fb000c575407b80062dea03bc0031a8101ce0018cb280df000c6b540698006355a031c003150501760018b48809f000c59a403180062c7a015c0031615009e0018c128047000c62d401f8006309a00dc003152d00562d7800e80135754001c015003600240c18805248e000c00388e7036e09b2008d07722c6141c8ac4003803e19b40018d9b0011000e0098009004e02f410d8209234207bc2b7801f0056060c40292470006003c003850d004600c4333804f036e00441118c56809f00540038b8d169a09a454640318062191a011c0bd03de15bc00f802b030620149238015000e01a413d8e0b171a2ddc0118b4c806300ac00180e8804f02f42b7800703c20c2a011c02b0306202c36287cb0006003c11880230cb210c2011c183100a491c0038010803f4efc004c013002a006c0c18803235220143b58009000e1434629809d16e500560188015003e008c1b98183100a491c003807701d5008e0098f0f003f007c0078015068a5d7c0c18805248e000c003832503de009c85e8022804f00541a2975f064a0734082824f066d007e00a83452ebe4efc00f4015802a1a94bd3802b002a4efc018800900fa009c41040158056001c02780bd07b20054104821b1dce192c0318671100a4b449238044809f002457a4031801200c4015856f00d6192c027805d01ae270433a880323521d748f9806f1662) (q (ReplayFast.packedGroup 6 0x3040528045009202fc05e8007010217f40c5818f00d601c40c680210c6e056c01a8339096500d601a910e804300849bf8405011100d685f9127225200d47e74081809201dc04f868b00d618d42bd80a5008a02fc9df80430102034c0264025804a26d2069d11d02ce448a068c0d301a204d40b38f5c81a73d7c8a6816122b503467b08163229d019605a84b10c8a0194b92402780365c7a012c0270049031601380c48113009c044406d804e01b2001c24d0005033e8eb8002819b0fb400140cb8006009c3a740c38f3e000a060ce09000502fe3f68002817b009c16a40bbaef6000a05cd727000502c684e8002815f4e5400140ada79e000a055c7a30005029e91d8002814b47bc001409f8d06000a04dc67b0005025634e8002812719e4001408f8cc2000a046c65f0005021634d800280ff009c66d407d804e029203dc027195101de013837e80eb009c66e4073804e333a038c027039d01be0138ce680d71a040014069804e2b1a031c02719a9018628e8d7880bf4dac001405d86c2000a029c00329c2006c632404f80c20c8404d404d800654fc01397d2809354fc001404589b2000a021c01b2b9647d2018d5a5000500be1a68002805700ac0ae81471edd00ae7bf814322dd009e7408002804b338c1868d2e8047413c8a284bd228500262918008802f005c0118f5d02ae453a011c13b02ca3d8200bd14b1eb605848a440098a3a2622001c00701ce006c01182db000600240214003813e05dc00140098caa002400b80031cf6206c3b583690026148c2818062802f00bc01580130a1a01f428680030036027c03b801700de0af401340038026008c018802505b6000c00d80090aae143403b865509363ba2021c0a700ed00c600d80530025008e05380228057029c03940298caa046c34b402782365d82012c00701cd007e16c8657244d006e00f801b018200940b98043005100960608049004a007c00d8e0b000e0d4a012c0070182006c0128027005600c405e402b8182023c06080af1ca258bc03a80c106c6382c00f802701d20094001801b019200ac0b680848057050405880d92181009e060808f008a00c40608007003e011404980250006006c03a80270182024c00f800300ea023403e807b05b249b40044027821600ac013404580ea03041b1801f000e0094001801b06fe42fc02680bf012a39bc086802b8232042c5b8811700550096060809f008a030400d80751c1600c406992250049013600f801b0381012605f80d2808b01340608075227a0d8c017c031013d00a600f801b1b39007e7288e0b005e037c03f80c101a6030400d8d9b008a037c07880bf017a123c91280e9003e129425883d7005201c402480c10472039405685f50172417408f9188809309dca7996f30bf611ca022c03101e2037c70583d70182006c9128d9b005201d4252837f06c6017c3328eb51c19007e0228049000e5e14346801b018206440cc97a70922004c00f8d9b12920dea024c04500ea0304993802e808b03040228e0b07be013c184808f031602ec0c8804901ed013e0c58191000e01246fc40459c160f7c05d83d71c6a0112026d225005d011631c863f031612940cb8191020e0114024c0bf24d1006e77397b9003500be06080d28037030406980c100d6001c00180e50aaa01d42528e0b09660f1c064804900620134004804f00360174065802e809b02ac087804c809312942598e0b018201ac00380c9244a03a403a836306fe449c00e9121009201a470a845f1f9d012609f806b0182129472880c91c163b9c1e380032f7203940038049024e03f2024c0e5000603d405580488183394406086610186149406d8e0a818b48c45e140c38cc2556ca20806b000e03043308e81094a0ea42928685043a382c21a80c30262495c16a825881873a0403a80070cc214941d48e0b086a1294060806b0d0a0874920944103ce0b5411f825881830cbc3308afb0aba010c34586851ca215ecbf5857c817300242f38f82811f48940694075aa7e01d2042c02b269e2dc2034c07b004601a403981ad263d01d694d809e80cb132c05a4063a8ba041200fc48f017a007c89b404d804603bc42740319d02013401840538a46143403b4031806242aa026c1950252034a023cf8712263c7a018c1cb1d02034a00fd13b0a0e41b200ec039003a197c902801f049a020200fc031003e4a7a018c047003e013401c932d003a011c00f804d0072197c01892050b42169c029923b26da0f4c2474053a4ae078c0ed92a91d45013601c801d0cbe12948d096f72a65011e00e80390cbe48142634045ab863c12018d55b04e1007e00e83db0072197c902923b091d007600e801f07b6124a00fc01d003e0f64249402586c6052200fc0250006007c01b80d308660f4c04f843900724db42768285047216940188129032a4102018c36309050096001801f008a00da00fc025003a00e40378433000e19ac5c684b30192011401880630006057c2e19223011e0a14a1780e9003e3c843a94045807210cc3358439013e034c2e1922301ae08e4102828506c6096a012c493003b034c0328039004a0074a2a823b008a1cbcb7b401d80ca0094023803900ea1cbcb7b804d00a6007406186370c82168430b825f06c6061c2484075960a03c4060402580ca00e403a823b0472468405c8665010a) (ReplayFast.packedGroup 6 0x6414c8009250a0192004c0950036004c004918b230a04bc7bf4019803e1a1404a8033010a006c1d6801901b60194009802b0a46018401b8fa480630254042848e8043006c04a80850179007e04a8085003600b40208497006a038a007c68b00364efc9999653001d002e020801b006253b44c440018002179c10840018002002c2c4801f093253541e393230fb21d6cc02401f8aaa0b64329901b207a1d4c1e38eec8017000416c85f3001647f4076801f0ebe1d84923877b28660e140b4800c8017000400580150aaa0b64329801b00fa04ac2ca87dd00721b42005c0010aaa0b64005865306361d7c3b186d10f9612642ca83e3004201f401cc49b002500860568519106d002e000855505b2194c18d875f248e1b4424c82f30b0a12c4259803900a6032405880ea8003179c000807f0002177c2f3800a8003179c2ef8585007e000c0208001243a015c06489b9010e017c010400185b21d4c906875d000247f202bc00300363632000c6530be617c400080590b1a08a402b8e530ef620741c3838524620aec16c853500c648743a98631098213e41014063822a05a4107405785b21d7c3648761248e1b44411877b286648740599231070e0e140fa82bb03be07a43e0849d094214d4294403f80020b642f3803f23fa015c640403f85b217c42f986530b1a018c3b6876b241a1d843bc8e53070e098c01f40638ca617cc2f8800100b21634031804100d225848cd806704fe4c1a034c6530be617c400080590b1a018c2f3805b24623204033c2d921de1de4b15801280c70b6417a81010fee55546f4875305762c5c31880b7098205340d682030a0a4bec00d8c60807f0b643b687730ed6483438088230ef248740599231070e00fc1c240578ebe1d84923876b0ef60a02000c5e70bbe1754000800b00ea02e4034400b800601ba000c2d90bbe17cc329806300ae000400580912da21fdc3b082010ef61c8468e838480c717542ef85e700da01ac04782d90be217cc329806723fa394c2c680f900e6146403187790da2126426a406d85b2179c2f885df0be61754036807080e751bc03c930680db000c02080b9120e21ac0364071808226e446d806d80ce43fa035cd8d000602e457840678ec21dec031c38700f20e1202dc2d91036207441192470ec21dfc17b96951ca5014e00884b30c6e029c016805300b617f400d84b30c6e029c24a818b031e00b40248443008e022202ec51d2ad5016e008805e80a70f4c00d802d080900461e9801b005a101400d818b005a00440238049031e17fc044400f8186003a028d167001d0136099800e808f092c0074045827a003a019c093001d0046009802307a64efc311801d031e06240c680108047014400d8007008a477c016801301c600cc0114045801e04e40b793f2805f063c05d4023803a0b1c0238161004500b6007805d011a026c04a8071005a02ac9f7802f0966032c253808313e64db2017c08d01360254038817927de001c016868d0d0a1a2c05585fb2a0e01141dd802e808b003c04696050b465e4c12382a8805f00bc046809b00921a143fa8112805f023404d809501561252016c00f005e023404d8095008201c401680f3008900b6046809b012a0104038868d0059011604a8013033e03242858b7101d642cc04c8753263e13f48d480c4808301740074035812a01c402091df030900b625b84b32a2205c4065402584560abc316400d8aaa00940f981fb015200b40fb82d90cae00d402c800d00b65b44316875f0ec6177c2f387a10da21f2c1628e970b2a1d243a892b70ada00540a787ab0a6a13e43d786bf020500d6054802505b205f40de935d0e2e14d440d881d0362491c3b088e2805b0b6432b84770a424f8c40d881d248e1b443b0921d1ca604540fe8715036100962aa82d90cae555491888371fe23ba4a3781f303ee07ec40d8059045602a4923921d04c607f438a874b034e06c4162847d0dbd008e8bb917f0a0e41ea010c3c10bbe4b02007c0a5001e013405f8494801f006c23c8021010202fc00780a500a601ac31b8023004a00b4022803500e616ac031403580420124007847900a6001c05f8081014a01ac0118637004a00b40228b71013e1a3401a8c0b1af236d416c8609018d00d605f85ab006a3042022c3d50f0100d60038b71017e02040168021294e049c6bf8a6d024242ca016c9a1024e269a012c04908f2009401080770dd1009623c800f00a6066405f8045014a17f40cd80212246425442e9127208e44a408e8603134d008e007809f0d1a02fc052804908f2014c0108045004a00b4011819b0bfa449c3019128805b0fbc0cb806d2129008e05f8045001e029423c8053004a34bc01685f5004500b623c8053014a008402280bf005a180c3c04025804a36ea016c479136a268c301802c801f011400795cb006a05540b39132806b011400795cb226205ac8a0400f808a00d4896800f080644c201ac04500ce059c201912a804302fc0528495006a0304022802101c6100c069d7070225008602280c1013e063c024818b017e17f4345868d0042110c06980270111034e1228249161900d606080a5008a02fc01a80bd092a014a05ec48f01c500d603586370069008605f80bd01a6062c0038081004201ac31b90f3044a076c01a825c81a70084035863704be00d609b84b28043))) (q (ReplayFast.packedGroup 4 0x14c0134005801e01dc004801b013618dc25984b1009a004400e8439007a458482b8f652146027405187b7009e395c002400f80ee002400d800f005200ac02680188057002404d8637096210cc00e802a8053003c03b80090036026c31b808d096212cc021801d005100ae09291528053454c0268124804f02bc258401780a2005a00fc00900365bdcc2380ce801f003c017800f00ee062c00f4021808a5c1a00fc02d003614b40138274801f02c406e80b1216601dc179800f0026007c010815102a6148c014915f2142457440d9247011603ac01d812322265caa010c52320e9007e0588009029602640648019815e12ca007c01b0a59002600d80490032002400f80128013012400c8009001e014c00d809500ee14b4374401f80ee0254042852d0a1a01746aa8d3700f65d848b1860922b9006604a80850929003e02080070962025425b800f003614b40648645009239fc342803300ee5514016819d02960262007c01b012a12c429686410092010473f80090066021421f80470b4e17e40444009812a0214004848f001d00260208009008e010cb3e82a4801f002402080d28013006c02480411cfe007c0038685006600840078031003202d400480d50759002604a80850532002400c819b01a1006600d80491cfe1a1404a8033010a) (q (ReplayFast.packedGroup 3 0x12dc0c4800900420b840034009a2ae457c2839072800f025c3db8e57000e05848a8905125d6405a003cf631e224bac77d4003805a010c01180168003001403b800b0002002402f801f000d000600180ab0016006c002800f00ee34bc201800100be001e00b8051003a3d948b0816122a50006003807d21662fcc5b897f11af2195c00080a11da24d9c984802510460154006400b80360014003800f01622fcc5b88009000602ac6bc8d2f0aaa00540a280cd15dd002600d800f00fa2fcc32b800716e235fc004800b00b639ec6be40099afe2fcc03e8d2f26ba010402d8988800b006c0078005001202c47c840098012) (ReplayFast.packedGroup 0 0x24804b00ee006c007800500023e44016818b008600bc2a280030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39289 : (runProg 6 (evenMask 217) (s39289,get4 s39289 0) p39289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h63 h64 h79 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7084,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z4963,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1815 u67 67),(R Z5482 u109 109),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2878,Z6052,Z2878,Z2878⟩⟩,⟨⟨Z269,Z4303,(R Z7401 u28 28),Z269⟩,⟨Z1079,(R Z5052 u117 117),Z1079,Z1079⟩,⟨Z2042,(R (R Z5573 u93 93) u117 117),Z2042,Z2042⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6400,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z522,Z4775,(R Z7659 u31 31),Z522⟩,⟨Z1322,(R Z5290 u109 109),Z1322,Z1322⟩,⟨(R u46 Z2302 46),Z5674,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3437,(R Z6744 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4855 u102 102) u117 117),(R Z7832 u116 116),(R Z701 u110 110)⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨(R Z2611 u122 122),Z5800,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3620,(R Z6876 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,(R (R Z7168 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z909,Z4984,Z909,Z909⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨(R Z2927 u116 116),Z6180,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4485,(R Z7458 u31 31),(R u7 Z338 7)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z5595,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3304 126),(R Z6488 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z557,Z4794,(R (R Z7736 u28 28) u31 31),Z557⟩,⟨(R (R Z1366 u28 28) u31 31),Z5314,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 Z2409 63),Z5693,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,(R Z6783 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z769,Z4883,Z769,Z769⟩,⟨Z1653,Z5409,Z1653,Z1653⟩,⟨(R Z2660 u116 116),(R Z5825 u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3672,Z6896,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4079 u102 102),Z7241,(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R Z5004 u102 102) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5525 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2961 121),Z6248,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4627 u109 109),(R (R Z7527 u28 28) u108 108),(R u65 Z422 65)⟩,⟨Z1202,(R Z5236 u102 102),Z1202,Z1202⟩,⟨Z2202,Z5623,Z2202,Z2202⟩,⟨Z3331,(R Z6568 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z594 u108 108),(R Z4817 u93 93),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z594 u108 108)⟩,⟨Z1423,(R Z5334 u93 93),Z1423,Z1423⟩,⟨Z2472,(R Z5723 u102 102),Z2472,Z2472⟩,⟨Z3530,(R Z6825 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z790 79),Z4924,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1700 65),(R Z5435 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z5848 u117 117),Z2735,Z2735⟩,⟨Z3742,(R Z6972 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z163,Z4219,(R Z7292 u116 116),Z163⟩,⟨Z1023,(R (R Z5032 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u46 Z1942 46),(R Z5553 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3047 121),(R Z6316 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4737 u93 93),(R Z7594 u28 28),(R u106 Z476 106)⟩,⟨(R u57 Z1250 57),(R Z5261 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2249,(R Z5643 u117 117),Z2249,Z2249⟩,⟨Z3382,(R Z6656 u101 101),Z3382,Z3382⟩⟩,⟨⟨(R u46 Z656 46),Z4835,(R (R (R Z7792 u31 31) u108 108) u116 116),(R u46 Z656 46)⟩,⟨(R u84 Z1440 84),(R Z5355 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),(R (R Z5743 u102 102) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R (R Z6852 u31 31) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),Z4943,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u102 102),(R Z5455 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2831,Z5976,Z2831,Z2831⟩,⟨Z3789,(R Z7020 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7108 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z4970 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,(R Z5486 u109 109),Z1819,Z1819⟩,⟨Z2897,(R Z6068 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4359,(R Z7419 u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5195,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R Z5578 u93 93),Z2053,Z2053⟩,⟨(R u126 Z3199 126),(R Z6416 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z529,Z4779,(R (R Z7676 u101 101) u116 116),Z529⟩,⟨(R Z1336 u122 122),Z5295,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2321 u61 61),Z5678,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z6750,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4869,(R Z7845 u108 108),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5391 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z5807 u117 117),Z2620,Z2620⟩,⟨Z3639,(R Z6883 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z3995 u93 93),(R Z7198 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z932,Z4988,Z932,Z932⟩,⟨Z1835,(R Z5509 u93 93),Z1835,Z1835⟩,⟨(R u57 Z2941 57),(R Z6196 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4521 u102 102) u109 109),(R (R Z7484 u108 108) u116 116),(R u7 Z342 7)⟩,⟨Z1128,Z5219,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5601 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3317,Z6508,Z3317,Z3317⟩⟩,⟨⟨(R Z569 u28 28),(R Z4799 u93 93),(R (R Z7740 u28 28) u31 31),(R Z569 u28 28)⟩,⟨Z1381,(R Z5319 u109 109),Z1381,Z1381⟩,⟨(R Z2423 u15 15),(R Z5698 u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3500,(R Z6802 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z774,Z4887,Z774,Z774⟩,⟨Z1657,Z5415,Z1657,Z1657⟩,⟨(R Z2664 u116 116),(R Z5830 u109 109),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3692,Z6900,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R (R Z7251 u28 28) u101 101),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R (R Z5008 u102 102) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,(R Z5529 u93 93),Z1893,Z1893⟩,⟨Z3018,Z6268,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4643 u109 109),(R (R Z7535 u31 31) u108 108),Z440⟩,⟨(R Z1207 u20 20),(R Z5243 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,(R (R Z5628 u109 109) u117 117),Z2213,Z2213⟩,⟨Z3339,(R Z6584 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R Z598 u108 108),(R Z4821 u93 93),(R Z7769 u31 31),(R Z598 u108 108)⟩,⟨Z1427,(R Z5338 u93 93),Z1427,Z1427⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3546,(R Z6835 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z797,(R Z4929 u109 109),Z797,Z797⟩,⟨Z1715,(R Z5439 u117 117),Z1715,Z1715⟩,⟨(R (R Z2743 u54 54) u61 61),Z5855,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3753,(R Z6983 u31 31),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4227,(R Z7337 u101 101),(R u84 Z181 84)⟩,⟨Z1041,Z5037,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),(R Z6336 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z480,Z4742,(R (R Z7603 u31 31) u116 116),Z480⟩,⟨(R u121 Z1270 121),(R Z5265 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R Z5648 u117 117),Z2259,Z2259⟩,⟨Z3388,(R Z6684 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u46 Z665 46),(R Z4841 u109 109),(R Z7799 u108 108),(R u46 Z665 46)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5360,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2560,(R (R Z5748 u102 102) u117 117),Z2560,Z2560⟩,⟨Z3589,Z6856,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5459 u102 102),Z1773,Z1773⟩,⟨Z2837,(R Z5992 u28 28),Z2837,Z2837⟩,⟨Z3806,(R Z7043 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7129 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z4974 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,Z5491,Z1823,Z1823⟩,⟨(R (R Z2904 u54 54) u64 64),Z6100,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4399 u93 93),(R Z7440 u108 108),(R u7 Z303 7)⟩,⟨Z1108,Z5202,Z1108,Z1108⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5584 u93 93),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6444 u116 116),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4785 u93 93),(R Z7692 u28 28),(R Z543 u67 67)⟩,⟨(R Z1340 u122 122),Z5300,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5683 u109 109) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3469,(R Z6755 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4873,(R (R Z7851 u108 108) u116 116),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1637,(R Z5395 u109 109),Z1637,Z1637⟩,⟨Z2634,Z5814,Z2634,Z2634⟩,⟨Z3645,Z6887,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R Z7211 u108 108),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4994 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1839,(R Z5514 u93 93),Z1839,Z1839⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6216,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4535 u102 102),Z7507,(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5224 u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5605 u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3321,(R Z6528 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4805 u109 109),(R (R Z7750 u28 28) u108 108),Z574⟩,⟨Z1388,(R Z5323 u117 117),Z1388,Z1388⟩,⟨(R u46 Z2455 46),(R Z5703 u117 117),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3506,(R Z6808 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z780 u15 15),Z4892,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,Z5838,Z2671,Z2671⟩,⟨Z3716,(R Z6923 u31 31),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R Z7258 u31 31),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5022,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u46 Z1926 46),(R (R Z5535 u93 93) u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3022 57),Z6284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z454,Z4665,(R Z7568 u28 28),Z454⟩,⟨Z1223,(R Z5250 u109 109),Z1223,Z1223⟩,⟨(R Z2236 u108 108),Z5633,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R Z6600 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4826,(R Z7779 u31 31),Z609⟩,⟨(R u84 Z1431 84),(R Z5344 u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5733 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3551,(R (R Z6842 u28 28) u101 101),Z3551,Z3551⟩⟩,⟨⟨Z811,(R Z4933 u117 117),Z811,Z811⟩,⟨(R Z1738 u42 42),Z5445,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u126 Z2816 126),(R Z5863 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,(R Z6996 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4259 u93 93),(R Z7359 u28 28),(R (R Z189 u67 67) u72 72)⟩,⟨Z1049,Z5042,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6352,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4746,(R Z7639 u108 108),(R u106 Z484 106)⟩,⟨(R Z1282 u93 93),Z5279,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2263 u42 42),(R Z5656 u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨Z680,(R Z4845 u117 117),(R Z7810 u116 116),Z680⟩,⟨(R u126 Z1541 126),(R Z5366 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5791 u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,(R Z6861 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z871,Z4954,Z871,Z871⟩,⟨Z1790,(R Z5473 u109 109),Z1790,Z1790⟩,⟨(R u63 Z2842 63),(R Z6016 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3827,(R Z7059 u31 31),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R (R Z7141 u31 31) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z4979,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,Z5496,Z1827,Z1827⟩,⟨Z2920,Z6160,Z2920,Z2920⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4427 u102 102),(R (R Z7449 u28 28) u108 108),(R (R u7 Z317 7) u15 15)⟩,⟨Z1115,Z5210,Z1115,Z1115⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6460 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,Z4790,(R (R Z7728 u108 108) u116 116),Z550⟩,⟨(R (R Z1362 u28 28) u31 31),Z5305,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2401,Z5688,Z2401,Z2401⟩,⟨Z3473,Z6768,Z3473,Z3473⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4878 u109 109),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1643,Z5401,Z1643,Z1643⟩,⟨Z2655,(R Z5820 u109 109),Z2655,Z2655⟩,⟨Z3656,(R Z6892 u31 31),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4055,Z7227,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z4998 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,(R Z5519 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2957 121),Z6232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4547 u102 102),Z7517,(R u1 Z405 1)⟩,⟨Z1184,(R (R Z5231 u93 93) u117 117),Z1184,Z1184⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z3325,(R (R Z6548 u28 28) u101 101),Z3325,Z3325⟩⟩,⟨⟨Z584,Z4810,(R (R Z7758 u28 28) u101 101),Z584⟩,⟨Z1392,(R Z5328 u93 93),Z1392,Z1392⟩,⟨Z2461,(R Z5719 u102 102),Z2461,Z2461⟩,⟨Z3522,Z6818,Z3522,Z3522⟩⟩,⟨⟨Z784,(R Z4898 u117 117),Z784,Z784⟩,⟨(R u1 Z1678 1),(R Z5428 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2678,(R Z5843 u117 117),Z2678,Z2678⟩,⟨Z3727,Z6954,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u93 93),(R Z7274 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5026,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1933 46),(R (R Z5539 u93 93) u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3032 57),Z6300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z469,Z4683,(R Z7590 u28 28),Z469⟩,⟨(R u57 Z1239 57),(R Z5254 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u108 108),Z5638,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,Z6636,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4831,(R (R (R Z7785 u31 31) u101 101) u116 116),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u84 Z1435 84),(R Z5348 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R Z5738 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z6847 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4938 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1752 106),Z5449,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2827 63),Z5956,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3783,(R Z7001 u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4271 u102 102),(R Z7379 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5047 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2030,(R (R Z5568 u93 93) u117 117),Z2030,Z2030⟩,⟨Z3104,(R Z6368 u31 31),Z3104,Z3104⟩⟩,⟨⟨Z493,Z4768,(R Z7649 u28 28),Z493⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5285 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2296 46),(R Z5660 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3425,(R Z6738 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z689,(R (R Z4851 u102 102) u109 109),(R Z7823 u108 108),Z689⟩,⟨(R u126 Z1546 126),(R Z5370 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,Z5796,Z2605,Z2605⟩,⟨Z3615,Z6868,Z3615,Z3615⟩⟩,⟨⟨Z883,Z4959,Z883,Z883⟩,⟨Z1799,(R Z5477 u117 117),Z1799,Z1799⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6036,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3832,(R Z7072 u28 28),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7085 u28 28),(R u1 Z4 1)⟩,⟨(R Z890 u20 20),Z4964,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5483 u109 109),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2884,Z6056,Z2884,Z2884⟩⟩,⟨⟨Z290,Z4319,(R Z7407 u108 108),Z290⟩,⟨Z1082,Z5054,Z1082,Z1082⟩,⟨Z2044,(R Z5574 u93 93),Z2044,Z2044⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6404,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z523,(R Z4776 u109 109),(R Z7661 u101 101),Z523⟩,⟨Z1326,Z5292,Z1326,Z1326⟩,⟨(R u46 Z2304 46),Z5675,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3439,Z6745,Z3439,Z3439⟩⟩,⟨⟨(R Z702 u110 110),(R Z4856 u102 102),(R (R (R Z7838 u101 101) u108 108) u116 116),(R Z702 u110 110)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5385,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5802,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3632,Z6877,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R Z7184 u108 108),(R u65 Z31 65)⟩,⟨Z910,Z4985,Z910,Z910⟩,⟨Z1832,(R Z5503 u117 117),Z1832,Z1832⟩,⟨(R Z2929 u116 116),Z6184,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4487,(R (R Z7459 u31 31) u116 116),(R u7 Z339 7)⟩,⟨Z1125,Z5216,Z1125,Z1125⟩,⟨(R Z2105 u42 42),Z5596,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3305 126),Z6492,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z559,(R Z4795 u117 117),(R (R (R Z7737 u28 28) u31 31) u108 108),Z559⟩,⟨Z1372,Z5315,Z1372,Z1372⟩,⟨(R u63 Z2413 63),(R Z5694 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3493,(R Z6784 u31 31),Z3493,Z3493⟩⟩,⟨⟨Z770,Z4884,Z770,Z770⟩,⟨Z1654,Z5410,Z1654,Z1654⟩,⟨(R Z2661 u116 116),(R Z5826 u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,(R Z6897 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,(R Z7244 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z5005 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5526 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4631 u109 109),(R Z7528 u28 28),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5238,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R Z5625 u109 109),Z2207,Z2207⟩,⟨Z3333,(R Z6572 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4818 u93 93) u109 109),(R (R Z7765 u28 28) u108 108),(R Z595 u108 108)⟩,⟨Z1424,(R Z5335 u93 93),Z1424,Z1424⟩,⟨Z2488,(R (R Z5725 u102 102) u109 109),Z2488,Z2488⟩,⟨Z3531,(R Z6827 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z791 79),Z4925,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1701 65),Z5436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z5850,Z2738,Z2738⟩,⟨Z3743,(R Z6978 u108 108),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4221 u109 109),(R Z7298 u31 31),(R Z164 u20 20)⟩,⟨Z1025,(R Z5033 u109 109),Z1025,Z1025⟩,⟨(R Z1947 u54 54),(R Z5554 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3048 121),Z6324,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z477,Z4738,(R (R Z7595 u28 28) u116 116),Z477⟩,⟨(R u57 Z1251 57),(R Z5262 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z5644,Z2250,Z2250⟩,⟨Z3384,(R Z6664 u101 101),Z3384,Z3384⟩⟩,⟨⟨Z657,Z4836,(R (R Z7794 u31 31) u116 116),Z657⟩,⟨Z1443,Z5356,Z1443,Z1443⟩,⟨(R u121 Z2547 121),(R Z5744 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3577,(R Z6853 u31 31),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z4944 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5456 u102 102) u109 109),Z1765,Z1765⟩,⟨(R u63 Z2833 63),Z5980,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3801,(R (R Z7032 u108 108) u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R Z7112 u101 101),(R u1 Z10 1)⟩,⟨Z895,(R (R Z4971 u93 93) u109 109),Z895,Z895⟩,⟨Z1820,Z5488,Z1820,Z1820⟩,⟨(R (R Z2899 u54 54) u64 64),Z6076,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4371 u93 93),(R Z7428 u101 101),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1103,Z5196,Z1103,Z1103⟩,⟨Z2055,(R Z5579 u93 93),Z2055,Z2055⟩,⟨(R u126 Z3201 126),(R Z6428 u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4780 u117 117),(R (R Z7683 u108 108) u116 116),(R u79 Z531 79)⟩,⟨(R Z1337 u122 122),Z5296,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5680 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4870,(R Z7846 u116 116),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1633,(R Z5392 u109 109),Z1633,Z1633⟩,⟨Z2623,Z5808,Z2623,Z2623⟩,⟨Z3641,Z6884,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3999,(R Z7200 u116 116),Z35⟩,⟨Z935,Z4989,Z935,Z935⟩,⟨Z1836,(R (R Z5510 u93 93) u102 102),Z1836,Z1836⟩,⟨(R u57 Z2945 57),(R Z6200 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4523 u102 102) u109 109),(R Z7486 u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5602 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z6512 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R Z570 u28 28),Z4801,(R Z7741 u28 28),(R Z570 u28 28)⟩,⟨Z1384,Z5320,Z1384,Z1384⟩,⟨(R u79 Z2434 79),Z5699,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3501,(R Z6804 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z775,Z4889,Z775,Z775⟩,⟨Z1658,(R Z5419 u93 93),Z1658,Z1658⟩,⟨Z2667,(R (R Z5832 u109 109) u117 117),Z2667,Z2667⟩,⟨Z3696,Z6903,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),(R (R Z7253 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5009 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,(R Z5530 u93 93),Z1895,Z1895⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6272 u101 101),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z443,Z4649,(R Z7538 u31 31),Z443⟩,⟨(R Z1208 u20 20),Z5245,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2226,(R Z5629 u109 109),Z2226,Z2226⟩,⟨Z3341,(R (R Z6588 u31 31) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4822 u93 93) u117 117),(R (R Z7772 u31 31) u108 108),Z599⟩,⟨(R u84 Z1428 84),Z5340,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5729 u102 102) u109 109),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3547,(R Z6837 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z800,Z4930,Z800,Z800⟩,⟨Z1718,Z5440,Z1718,Z1718⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5857 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3754,(R Z6988 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z182,Z4229,(R (R Z7356 u28 28) u101 101),Z182⟩,⟨Z1044,(R Z5038 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R Z5560 u93 93) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),Z6340,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4743 u109 109),(R Z7604 u31 31),(R u106 Z481 106)⟩,⟨(R u121 Z1271 121),(R Z5266 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2260,Z5650,Z2260,Z2260⟩,⟨Z3390,Z6688,Z3390,Z3390⟩⟩,⟨⟨(R u46 Z667 46),Z4842,(R Z7801 u116 116),(R u46 Z667 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5361,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2564,(R Z5750 u102 102),Z2564,Z2564⟩,⟨Z3591,Z6858,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z4949,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R (R Z5460 u102 102) u117 117),Z1782,Z1782⟩,⟨Z2838,(R Z5996 u31 31),Z2838,Z2838⟩,⟨Z3809,(R Z7044 u31 31),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R (R Z7133 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R (R Z4975 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨Z2907,Z6116,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4405 u93 93) u117 117),(R Z7442 u116 116),(R u7 Z305 7)⟩,⟨Z1109,Z5203,Z1109,Z1109⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5587 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6448,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,Z4786,(R (R Z7693 u28 28) u108 108),Z546⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5684 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3470,Z6757,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4874,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1638,Z5397,Z1638,Z1638⟩,⟨Z2635,(R Z5817 u109 109),Z2635,Z2635⟩,⟨Z3647,Z6888,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4039,(R Z7213 u116 116),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),Z4995,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,(R Z5515 u93 93),Z1845,Z1845⟩,⟨(R u121 Z2954 121),(R Z6220 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4537 u102 102) u117 117),(R Z7508 u108 108),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5606 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3322,Z6532,Z3322,Z3322⟩⟩,⟨⟨Z575,Z4807,(R (R Z7752 u28 28) u116 116),Z575⟩,⟨Z1389,Z5324,Z1389,Z1389⟩,⟨(R u46 Z2456 46),Z5705,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3517,Z6811,Z3517,Z3517⟩⟩,⟨⟨(R Z781 u15 15),(R Z4894 u117 117),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R u1 Z1668 1),(R Z5425 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2672,(R Z5839 u117 117),Z2672,Z2672⟩,⟨Z3719,(R Z6926 u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4191,(R (R Z7261 u31 31) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5023,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R (R Z5536 u93 93) u102 102),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6288 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z461,Z4667,(R Z7578 u28 28),Z461⟩,⟨(R u84 Z1226 84),Z5251,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2237 u108 108),(R Z5634 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R Z6608 u101 101),Z3355,Z3355⟩⟩,⟨⟨Z618,(R Z4827 u102 102),(R (R Z7780 u31 31) u116 116),Z618⟩,⟨Z1432,Z5345,Z1432,Z1432⟩,⟨Z2507,(R (R Z5734 u102 102) u117 117),Z2507,Z2507⟩,⟨Z3563,(R (R Z6844 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),(R Z5446 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5864 u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3776,(R (R Z6997 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R (R Z7366 u31 31) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5043 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1995 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6356,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4747 u117 117),(R Z7641 u116 116),(R u106 Z485 106)⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨(R Z2264 u42 42),(R Z5657 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3417,Z6731,Z3417,Z3417⟩⟩,⟨⟨Z683,Z4846,(R (R Z7813 u108 108) u116 116),Z683⟩,⟨(R u126 Z1542 126),(R Z5367 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5792 u109 109) u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z6864,Z3596,Z3596⟩⟩,⟨⟨Z873,(R Z4955 u102 102),Z873,Z873⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨(R u63 Z2843 63),Z6020,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3828,Z7061,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R (R Z7143 u31 31) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z4980 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z5497,Z1828,Z1828⟩,⟨Z2924,Z6168,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z335 7),(R Z4469 u102 102),(R (R Z7451 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1118,(R Z5211 u102 102),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3301 126),Z6468,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z551,(R Z4791 u109 109),(R Z7729 u108 108),Z551⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5307 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2402,(R Z5689 u117 117),Z2402,Z2402⟩,⟨Z3475,(R Z6769 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4879 u109 109) u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1644,Z5403,Z1644,Z1644⟩,⟨Z2657,(R Z5821 u109 109),Z2657,Z2657⟩,⟨Z3661,Z6893,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R Z7228 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),Z4999,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5521 u93 93) u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),Z6236,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4589 u109 109),(R Z7518 u108 108),(R u65 Z415 65)⟩,⟨Z1196,(R Z5232 u93 93),Z1196,Z1196⟩,⟨Z2194,Z5620,Z2194,Z2194⟩,⟨Z3326,(R (R Z6556 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4811,(R Z7760 u28 28),Z586⟩,⟨Z1393,(R (R Z5329 u93 93) u102 102),Z1393,Z1393⟩,⟨Z2463,(R Z5720 u102 102),Z2463,Z2463⟩,⟨Z3524,(R Z6819 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z785 79),(R Z4899 u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1689 65),(R Z5429 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z5844,Z2680,Z2680⟩,⟨Z3729,(R Z6955 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4205,(R Z7283 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5029 u109 109),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1935 46),(R (R Z5540 u93 93) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3033 57),Z6304,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4709 u117 117),(R (R Z7591 u28 28) u101 101),(R u106 Z470 106)⟩,⟨(R u57 Z1242 57),Z5256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R Z5639 u117 117),Z2241,Z2241⟩,⟨Z3373,Z6644,Z3373,Z3373⟩⟩,⟨⟨Z652,Z4832,(R (R Z7787 u31 31) u108 108),Z652⟩,⟨(R u84 Z1437 84),Z5349,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2524 57),(R (R Z5739 u102 102) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,(R Z6848 u31 31),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z4939,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1753 106),(R Z5450 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2828,Z5964,Z2828,Z2828⟩,⟨Z3784,(R (R Z7003 u31 31) u101 101),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,(R Z4283 u109 109),(R Z7381 u116 116),Z247⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5048,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2036,(R Z5569 u93 93),Z2036,Z2036⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6380 u101 101),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z503,Z4769,(R (R Z7650 u28 28) u116 116),Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5286 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5661 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,(R Z6739 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z690,(R Z4852 u102 102),(R Z7825 u116 116),Z690⟩,⟨(R Z1547 u93 93),(R Z5371 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5797,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3616,(R (R Z6872 u101 101) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z884,Z4960,Z884,Z884⟩,⟨Z1805,Z5478,Z1805,Z1805⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6040,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3833,(R Z7073 u31 31),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R Z7097 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z4967 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5484 u109 109) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2885,Z6060,Z2885,Z2885⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4343,(R Z7409 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1088,Z5193,Z1088,Z1088⟩,⟨Z2047,(R Z5575 u93 93),Z2047,Z2047⟩,⟨(R u126 Z3195 126),Z6408,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u79 Z525 79),Z4777,(R Z7671 u116 116),(R u79 Z525 79)⟩,⟨Z1328,Z5293,Z1328,Z1328⟩,⟨Z2308,(R Z5676 u117 117),Z2308,Z2308⟩,⟨Z3441,Z6748,Z3441,Z3441⟩⟩,⟨⟨(R Z703 u110 110),(R Z4857 u102 102),(R Z7843 u108 108),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5387,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2613,(R Z5803 u117 117),Z2613,Z2613⟩,⟨Z3633,(R (R Z6879 u108 108) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3983,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨Z915,Z4986,Z915,Z915⟩,⟨Z1833,(R Z5504 u117 117),Z1833,Z1833⟩,⟨(R Z2930 u116 116),Z6188,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4491,(R Z7472 u116 116),(R u7 Z340 7)⟩,⟨Z1126,Z5217,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5599 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3306 126),(R Z6496 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z561,Z4796,(R (R Z7738 u28 28) u31 31),Z561⟩,⟨Z1373,(R Z5316 u102 102),Z1373,Z1373⟩,⟨(R u63 Z2415 63),Z5695,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3495,(R Z6789 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z771,(R Z4885 u117 117),Z771,Z771⟩,⟨Z1655,(R Z5412 u117 117),Z1655,Z1655⟩,⟨(R Z2662 u116 116),(R (R Z5828 u109 109) u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,Z6898,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4091 u109 109),(R Z7246 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5006 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1874,(R Z5527 u93 93),Z1874,Z1874⟩,⟨(R u121 Z2963 121),(R Z6256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4635 u109 109) u117 117),(R (R Z7529 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R Z5239 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,(R Z5626 u109 109),Z2210,Z2210⟩,⟨Z3335,(R Z6576 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R Z596 u108 108),(R Z4819 u93 93),(R Z7767 u28 28),(R Z596 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2489,(R (R Z5726 u102 102) u109 109),Z2489,Z2489⟩,⟨Z3534,Z6832,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z794 79),(R Z4926 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1706 u101 101),Z5437,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5853 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3747,(R Z6980 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4223 u109 109),(R Z7301 u101 101),(R Z165 u20 20)⟩,⟨Z1032,(R Z5034 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5556 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R Z6328 u101 101),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z478,Z4739,(R Z7596 u28 28),Z478⟩,⟨(R u57 Z1254 57),(R Z5263 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2251,Z5645,Z2251,Z2251⟩,⟨Z3385,(R (R Z6668 u101 101) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z659 46),(R Z4838 u102 102),(R (R Z7796 u31 31) u116 116),(R u46 Z659 46)⟩,⟨Z1464,Z5357,Z1464,Z1464⟩,⟨(R u121 Z2548 121),(R Z5745 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3578,(R (R Z6854 u31 31) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z5457 u102 102),Z1770,Z1770⟩,⟨(R u63 Z2834 63),Z5984,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3803,(R Z7036 u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R Z7118 u28 28),(R u1 Z11 1)⟩,⟨Z897,(R Z4972 u93 93),Z897,Z897⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6080 u101 101),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4375 u93 93),(R Z7432 u116 116),(R (R Z298 u69 69) u102 102)⟩,⟨Z1105,(R Z5197 u102 102),Z1105,Z1105⟩,⟨Z2073,(R (R Z5581 u93 93) u117 117),Z2073,Z2073⟩,⟨(R u126 Z3203 126),(R Z6436 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z535,Z4781,(R Z7687 u116 116),Z535⟩,⟨(R Z1338 u122 122),Z5298,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5681 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3447,Z6753,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4871,(R Z7848 u116 116),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1634,(R (R Z5393 u109 109) u117 117),Z1634,Z1634⟩,⟨Z2626,(R Z5811 u117 117),Z2626,Z2626⟩,⟨Z3642,Z6885,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4017 u109 109),Z7203,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4991 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,(R Z5512 u93 93),Z1837,Z1837⟩,⟨(R u57 Z2946 57),Z6208,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4527 u102 102),(R Z7491 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5222 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5603 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z6516,Z3319,Z3319⟩⟩,⟨⟨(R Z571 u28 28),(R Z4802 u102 102),(R (R Z7744 u28 28) u108 108),(R Z571 u28 28)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5700,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3503,Z6806,Z3503,Z3503⟩⟩,⟨⟨Z777,(R Z4890 u117 117),Z777,Z777⟩,⟨Z1659,(R (R Z5420 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2668,(R (R Z5833 u109 109) u117 117),Z2668,Z2668⟩,⟨Z3697,Z6905,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,(R (R Z7255 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5010 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,(R (R Z5533 u93 93) u102 102),Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z6276,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,Z4653,(R (R Z7562 u108 108) u116 116),Z446⟩,⟨(R u84 Z1219 84),(R Z5247 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2232,(R Z5630 u109 109),Z2232,Z2232⟩,⟨Z3351,(R Z6592 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4823 u93 93),(R Z7777 u31 31),Z605⟩,⟨(R u84 Z1429 84),(R Z5341 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5730 u102 102) u109 109),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3548,(R (R Z6839 u28 28) u31 31),Z3548,Z3548⟩⟩,⟨⟨Z803,Z4931,Z803,Z803⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨(R u126 Z2809 126),(R Z5858 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3756,(R Z6990 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4239 u117 117),(R Z7357 u28 28),(R u84 Z183 84)⟩,⟨Z1046,Z5039,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z6344 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z482 106),Z4744,(R (R Z7628 u108 108) u116 116),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),(R Z5277 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z5654 u102 102),Z2261,Z2261⟩,⟨Z3412,(R Z6704 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z673 u30 30),Z4843,(R Z7808 u108 108),(R Z673 u30 30)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5364 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,(R Z5789 u109 109),Z2576,Z2576⟩,⟨Z3593,(R Z6859 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z859,Z4950,Z859,Z859⟩,⟨Z1787,(R Z5461 u102 102),Z1787,Z1787⟩,⟨(R u63 Z2839 63),(R Z6008 u101 101),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3823,(R Z7047 u101 101),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7135 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R Z4976 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,Z5494,Z1825,Z1825⟩,⟨Z2912,(R Z6136 u31 31),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4407 u93 93) u117 117),(R (R Z7444 u28 28) u31 31),(R u7 Z309 7)⟩,⟨Z1112,Z5205,Z1112,Z1112⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5589,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6452,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4787,(R (R Z7695 u28 28) u116 116),Z547⟩,⟨Z1355,(R Z5303 u117 117),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5685 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3471,(R Z6760 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4876 u109 109),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1640,Z5398,Z1640,Z1640⟩,⟨Z2637,(R Z5818 u109 109),Z2637,Z2637⟩,⟨Z3649,Z6890,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4041,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨Z943,Z4996,Z943,Z943⟩,⟨Z1848,(R Z5516 u93 93),Z1848,Z1848⟩,⟨(R u121 Z2955 121),Z6224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4539 u102 102) u117 117),(R Z7510 u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5228 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5617 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,(R (R Z6536 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨Z580,Z4808,(R Z7753 u28 28),Z580⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨(R u46 Z2458 46),(R (R Z5717 u102 102) u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,(R Z6814 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z782 u15 15),Z4895,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z5840,Z2674,Z2674⟩,⟨Z3722,(R Z6937 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4195,(R Z7262 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z5024,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z1929 46),(R (R Z5537 u93 93) u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6292,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4679 u117 117),(R (R Z7588 u28 28) u31 31),(R Z462 u42 42)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5252,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2238 u108 108),Z5635,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,Z6628,Z3357,Z3357⟩⟩,⟨⟨(R Z620 u15 15),Z4829,(R Z7781 u31 31),(R Z620 u15 15)⟩,⟨Z1433,Z5346,Z1433,Z1433⟩,⟨(R u57 Z2509 57),(R Z5735 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6845 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z5447,Z1741,Z1741⟩,⟨Z2825,Z5866,Z2825,Z2825⟩,⟨Z3778,(R Z6998 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4267,(R Z7367 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5044,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5566 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6360,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4748,(R (R Z7643 u28 28) u31 31),(R u106 Z486 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5282,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2265 u42 42),(R Z5658 u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3422,Z6732,Z3422,Z3422⟩⟩,⟨⟨Z684,Z4847,(R (R Z7819 u101 101) u108 108),Z684⟩,⟨(R u126 Z1544 126),(R Z5368 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5793 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,(R Z6865 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z881,Z4957,Z881,Z881⟩,⟨Z1793,Z5475,Z1793,Z1793⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6024 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3829,(R Z7062 u101 101),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7152 u101 101),(R u65 Z21 65)⟩,⟨Z907,Z4982,Z907,Z907⟩,⟨Z1829,(R Z5499 u117 117),Z1829,Z1829⟩,⟨(R Z2925 u116 116),Z6172,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4477,(R Z7456 u31 31),(R u7 Z336 7)⟩,⟨Z1121,Z5213,Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z5593,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),(R Z6472 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z553,Z4792,(R (R Z7734 u28 28) u31 31),Z553⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5308 u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 Z2404 63),Z5690,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,(R Z6773 u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R Z4880 u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1649,Z5405,Z1649,Z1649⟩,⟨Z2658,(R Z5823 u109 109),Z2658,Z2658⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4067 u93 93),(R Z7234 u108 108),(R u1 Z44 1)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨(R Z1866 u108 108),(R Z5523 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2959 121),Z6240,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4621 u109 109),(R Z7520 u116 116),(R u65 Z418 65)⟩,⟨Z1197,(R Z5233 u93 93),Z1197,Z1197⟩,⟨Z2196,(R Z5621 u117 117),Z2196,Z2196⟩,⟨Z3327,(R Z6560 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z589,(R Z4814 u93 93),(R (R Z7761 u28 28) u116 116),Z589⟩,⟨Z1421,(R (R Z5332 u93 93) u109 109),Z1421,Z1421⟩,⟨(R u46 Z2467 46),(R (R Z5721 u102 102) u117 117),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3527,Z6822,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z787 79),Z4901,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1694 65),Z5431,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2683,Z5845,Z2683,Z2683⟩,⟨Z3732,(R Z6957 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4207,Z7286,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5030 u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,(R (R Z5551 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z6308,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,Z4734,(R Z7592 u28 28),Z472⟩,⟨(R u57 Z1245 57),(R Z5259 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,Z5640,Z2247,Z2247⟩,⟨Z3375,(R Z6648 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z653,Z4833,(R Z7788 u31 31),Z653⟩,⟨(R u84 Z1438 84),(R Z5352 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z5740 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z6849 u31 31),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z4940,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5451,Z1754,Z1754⟩,⟨Z2829,Z5968,Z2829,Z2829⟩,⟨Z3786,(R (R Z7007 u31 31) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z267,Z4291,(R (R Z7384 u101 101) u108 108),Z267⟩,⟨Z1076,Z5049,Z1076,Z1076⟩,⟨Z2038,(R Z5570 u93 93),Z2038,Z2038⟩,⟨(R (R Z3119 u116 116) u122 122),Z6392,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z514 u15 15),Z4772,(R Z7652 u31 31),(R Z514 u15 15)⟩,⟨Z1317,(R (R Z5288 u109 109) u117 117),Z1317,Z1317⟩,⟨(R u46 Z2299 46),(R Z5672 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3428,Z6741,Z3428,Z3428⟩⟩,⟨⟨Z695,(R Z4853 u102 102),(R (R Z7828 u108 108) u116 116),Z695⟩,⟨(R u79 Z1585 79),(R Z5382 u109 109),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5798 u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3617,(R Z6874 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z885 u20 20),Z4961,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5479,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6044,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3835,(R Z7078 u108 108),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7107,(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R Z4968 u93 93) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z5485 u109 109),Z1818,Z1818⟩,⟨Z2888,(R Z6064 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4347,(R Z7413 u28 28),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5194 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R (R Z5577 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u126 Z3197 126),(R Z6412 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4778,(R (R Z7674 u101 101) u108 108),(R u79 Z526 79)⟩,⟨Z1331,(R Z5294 u117 117),Z1331,Z1331⟩,⟨Z2310,Z5677,Z2310,Z2310⟩,⟨Z3443,Z6749,Z3443,Z3443⟩⟩,⟨⟨(R Z704 u110 110),(R Z4868 u109 109),(R (R Z7844 u108 108) u116 116),(R Z704 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5390 u109 109),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2619,Z5804,Z2619,Z2619⟩,⟨Z3635,(R Z6881 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3991,(R Z7193 u31 31),(R u65 Z33 65)⟩,⟨Z917,(R Z4987 u117 117),Z917,Z917⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6192,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4493,(R Z7481 u116 116),(R u7 Z341 7)⟩,⟨Z1127,(R Z5218 u117 117),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5600 u102 102) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3315 u127 127),(R Z6500 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z564,Z4797,(R (R (R Z7739 u28 28) u31 31) u116 116),Z564⟩,⟨Z1375,Z5318,Z1375,Z1375⟩,⟨(R u63 Z2418 63),Z5696,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3498,(R Z6791 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z772,Z4886,Z772,Z772⟩,⟨Z1656,(R Z5413 u117 117),Z1656,Z1656⟩,⟨(R Z2663 u116 116),(R Z5829 u109 109),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,(R Z6899 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R (R Z7248 u28 28) u31 31),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R Z5007 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R (R Z5528 u93 93) u117 117),Z1879,Z1879⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6260 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z436,(R Z4637 u109 109),(R Z7531 u31 31),Z436⟩,⟨Z1206,Z5241,Z1206,Z1206⟩,⟨Z2212,(R Z5627 u109 109),Z2212,Z2212⟩,⟨Z3337,(R (R Z6580 u31 31) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R Z597 u108 108),(R Z4820 u93 93),(R (R Z7768 u28 28) u116 116),(R Z597 u108 108)⟩,⟨Z1426,(R Z5337 u93 93),Z1426,Z1426⟩,⟨Z2500,(R (R Z5727 u102 102) u109 109),Z2500,Z2500⟩,⟨Z3545,(R Z6833 u101 101),Z3545,Z3545⟩⟩,⟨⟨Z796,Z4928,Z796,Z796⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z5854,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3752,(R Z6982 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4225,(R Z7322 u28 28),(R Z166 u20 20)⟩,⟨Z1038,Z5036,Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5557 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6332,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4740 u102 102),(R Z7598 u31 31),(R u106 Z479 106)⟩,⟨(R u121 Z1265 121),(R (R Z5264 u102 102) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z5647 u117 117),Z2252,Z2252⟩,⟨Z3386,(R Z6672 u101 101),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4840,Z7798,Z663⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5358,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2556 u117 117),(R (R Z5747 u102 102) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,(R Z6855 u31 31),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R Z5458 u102 102),Z1771,Z1771⟩,⟨(R u63 Z2836 63),Z5988,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3805,Z7038,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R (R Z7128 u28 28) u31 31),(R u1 Z12 1)⟩,⟨Z899,(R Z4973 u93 93),Z899,Z899⟩,⟨Z1822,(R Z5490 u117 117),Z1822,Z1822⟩,⟨(R (R Z2902 u54 54) u64 64),Z6092,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4387 u93 93),(R Z7434 u28 28),(R u7 Z302 7)⟩,⟨Z1107,(R Z5200 u109 109),Z1107,Z1107⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z5582 u93 93) u117 117),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3208 126),Z6440,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z538 79),Z4782,(R (R Z7688 u28 28) u31 31),(R u79 Z538 79)⟩,⟨(R Z1339 u122 122),(R Z5299 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5682 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3454,(R Z6754 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4872 u117 117),(R (R Z7849 u108 108) u116 116),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1635,(R Z5394 u109 109),Z1635,Z1635⟩,⟨Z2632,(R Z5812 u117 117),Z2632,Z2632⟩,⟨Z3644,Z6886,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,Z7204,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4993,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,(R (R Z5513 u93 93) u109 109),Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R Z6212 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4531 u102 102),(R Z7502 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5223 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),(R (R Z5604 u102 102) u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩,⟨⟨(R Z572 u28 28),Z4804,(R (R Z7746 u28 28) u116 116),(R Z572 u28 28)⟩,⟨Z1387,Z5322,Z1387,Z1387⟩,⟨Z2454,(R Z5702 u117 117),Z2454,Z2454⟩,⟨Z3505,Z6807,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u15 15),Z4891,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z5423 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z5835 u109 109),Z2669,Z2669⟩,⟨Z3703,Z6906,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4113,(R Z7256 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5021 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z6280 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z4663,(R Z7566 u116 116),Z452⟩,⟨(R u84 Z1221 84),Z5249,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2233,Z5632,Z2233,Z2233⟩,⟨Z3352,(R (R Z6596 u31 31) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z606,(R Z4824 u93 93),(R (R Z7778 u31 31) u108 108),Z606⟩,⟨Z1430,Z5343,Z1430,Z1430⟩,⟨(R Z2504 u110 110),(R Z5732 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3550,(R Z6841 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z810 u72 72),Z4932,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R Z1734 u42 42),(R Z5443 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2813 126),Z5860,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3763,(R (R Z6992 u28 28) u31 31),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4255,(R (R Z7358 u28 28) u108 108),(R u84 Z187 84)⟩,⟨Z1047,Z5040,Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3079,Z6348,Z3079,Z3079⟩⟩,⟨⟨Z483,Z4745,(R Z7633 u28 28),Z483⟩,⟨(R u121 Z1277 121),Z5278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R (R Z5655 u102 102) u109 109),Z2262,Z2262⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩,⟨⟨Z679,Z4844,Z7809,Z679⟩,⟨(R u126 Z1539 126),(R (R Z5365 u102 102) u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5790 u109 109),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,Z6860,Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z4952 u93 93),Z864,Z864⟩,⟨Z1788,(R Z5462 u102 102),Z1788,Z1788⟩,⟨(R u63 Z2840 63),Z6012,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3826,(R Z7049 u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7138 u31 31),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z4977 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1826,(R Z5495 u117 117),Z1826,Z1826⟩,⟨Z2914,(R Z6148 u101 101),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z313 7),(R Z4411 u93 93),(R Z7448 u28 28),(R u7 Z313 7)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5590 u109 109),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6456 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R Z4788 u102 102),(R Z7723 u108 108),Z548⟩,⟨Z1361,Z5304,Z1361,Z1361⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5687,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3472,(R Z6762 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4877 u109 109),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1641,Z5400,Z1641,Z1641⟩,⟨Z2652,(R (R Z5819 u109 109) u117 117),Z2652,Z2652⟩,⟨Z3651,(R Z6891 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R Z7223 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z4997,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,(R (R Z5517 u93 93) u117 117),Z1851,Z1851⟩,⟨(R u121 Z2956 121),(R Z6228 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4543 u102 102),(R Z7513 u31 31),(R u1 Z402 1)⟩,⟨Z1182,(R Z5230 u93 93),Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5618,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3324,(R Z6544 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z583,(R Z4809 u117 117),(R (R Z7754 u28 28) u101 101),Z583⟩,⟨Z1391,(R Z5327 u93 93),Z1391,Z1391⟩,⟨Z2459,(R Z5718 u102 102),Z2459,Z2459⟩,⟨Z3521,Z6817,Z3521,Z3521⟩⟩,⟨⟨(R Z783 u15 15),Z4896,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u1 Z1677 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2677,Z5841,Z2677,Z2677⟩,⟨Z3725,(R Z6950 u31 31),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4197 u93 93),(R (R Z7263 u31 31) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5025 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6296,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z467,Z4681,(R Z7589 u28 28),Z467⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨(R Z2239 u108 108),Z5636,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R Z6632 u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z621 u15 15),(R Z4830 u109 109),(R (R (R Z7783 u31 31) u101 101) u108 108),(R Z621 u15 15)⟩,⟨(R u84 Z1434 84),Z5347,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),(R Z5736 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R (R Z6846 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),Z4937,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),Z5448,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2826,(R Z5869 u117 117),Z2826,Z2826⟩,⟨Z3780,(R (R Z6999 u28 28) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4269 u102 102),(R (R Z7368 u31 31) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5045,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5567 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6364 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z487,Z4749,(R (R Z7648 u28 28) u108 108),Z487⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5283,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u42 42),(R (R Z5659 u102 102) u117 117),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3424,Z6733,Z3424,Z3424⟩⟩,⟨⟨Z686,(R Z4850 u102 102),(R (R Z7821 u101 101) u116 116),Z686⟩,⟨(R u126 Z1545 126),(R (R Z5369 u102 102) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,(R Z5794 u109 109),Z2596,Z2596⟩,⟨Z3614,(R Z6867 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z882,(R Z4958 u109 109),Z882,Z882⟩,⟨Z1794,Z5476,Z1794,Z1794⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6028,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3830,(R Z7064 u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7156 u116 116),(R u65 Z22 65)⟩,⟨Z908,(R Z4983 u109 109),Z908,Z908⟩,⟨Z1830,Z5500,Z1830,Z1830⟩,⟨(R Z2926 u116 116),Z6176,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4479,(R (R Z7457 u31 31) u108 108),(R u7 Z337 7)⟩,⟨Z1123,(R Z5214 u109 109),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z5594 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),Z6484,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z555,Z4793,(R (R (R Z7735 u28 28) u31 31) u101 101),Z555⟩,⟨(R Z1365 u28 28),Z5310,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2407 63),Z5691,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,(R Z6777 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z4881 u109 109),Z758,Z758⟩,⟨Z1650,Z5406,Z1650,Z1650⟩,⟨Z2659,(R (R Z5824 u109 109) u117 117),Z2659,Z2659⟩,⟨Z3665,(R Z6895 u101 101),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R Z7236 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5003 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5524 u93 93) u109 109),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6244,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4623 u109 109),(R (R Z7522 u28 28) u31 31),(R u65 Z421 65)⟩,⟨Z1198,Z5235,Z1198,Z1198⟩,⟨Z2198,Z5622,Z2198,Z2198⟩,⟨Z3328,(R (R Z6564 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z593,(R (R Z4815 u93 93) u102 102),(R Z7762 u28 28),Z593⟩,⟨(R u84 Z1422 84),(R Z5333 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2469 46),(R Z5722 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3528,(R Z6823 u101 101),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z788 79),(R Z4923 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1695 65),(R Z5432 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R Z5847 u117 117),Z2732,Z2732⟩,⟨Z3739,(R Z6961 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4211 u102 102),(R (R Z7288 u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5031 u109 109),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z1939 46),(R Z5552 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),(R Z6312 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4735,(R (R Z7593 u28 28) u108 108),(R u106 Z473 106)⟩,⟨(R u57 Z1248 57),(R (R Z5260 u102 102) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5641,Z2248,Z2248⟩,⟨Z3376,Z6652,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4834 u117 117),(R (R Z7791 u31 31) u108 108),Z654⟩,⟨Z1439,Z5354,Z1439,Z1439⟩,⟨(R u121 Z2541 121),(R Z5741 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z6851 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z4941 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),Z5452,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2830 63),Z5972,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3787,(R Z7018 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z268,Z4301,(R (R Z7393 u108 108) u116 116),Z268⟩,⟨Z1077,(R Z5051 u117 117),Z1077,Z1077⟩,⟨Z2041,(R Z5572 u93 93),Z2041,Z2041⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6396 u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4773 u102 102),(R (R Z7654 u31 31) u101 101),(R Z515 u15 15)⟩,⟨Z1320,(R Z5289 u109 109),Z1320,Z1320⟩,⟨(R u46 Z2300 46),Z5673,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3430,(R Z6742 u101 101),Z3430,Z3430⟩⟩,⟨⟨(R Z700 u110 110),(R Z4854 u102 102),(R Z7830 u116 116),(R Z700 u110 110)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5383,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5799,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3619,Z6875,Z3619,Z3619⟩⟩,⟨⟨(R Z886 u20 20),(R Z4962 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5481 u109 109),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6048,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3837,Z7083,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39289 ok39289)
