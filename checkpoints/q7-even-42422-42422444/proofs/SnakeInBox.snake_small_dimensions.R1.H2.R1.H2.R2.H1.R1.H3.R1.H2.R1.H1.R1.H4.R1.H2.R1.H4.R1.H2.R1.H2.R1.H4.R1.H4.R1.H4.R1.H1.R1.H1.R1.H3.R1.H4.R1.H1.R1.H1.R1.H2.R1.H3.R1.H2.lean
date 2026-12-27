import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 118759067680816) (lf 57349)) (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 15034138710) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 1130522264866586662) (lf 7181459523) (lf 7181459523))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 963870386285101110) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 8855473093253559795784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 16846094424) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 136349911933048) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059301) (lf 15033794604) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1103464381473275916) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 963875882433953856) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686353) (lf 8486529193584326639668) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 1130491477735243802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 8191246163922941165590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335429) (lf 3440961) (lf 999906875724660804) (lf 1335429)) (node (lf 1318945) (lf 8633941001194523066392) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 16644833400) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848296484) (lf 16845717546) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1206973497100812292) (lf 3187075) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 30239724199971) (lf 900825489059938368) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489704943750) (lf 126458871365734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 7969660047360073564168) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 819754097288069172) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 8634040091381441675308) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252492816) (lf 16442818572) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 7010438369321756573716) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929289) (lf 15034171531) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 7896071254737473241142) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441666201) (lf 16845586458) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244303) (lf 7231979448788838760480) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 130856380121176) (lf 4630585349)) (node (lf 123708011454621) (lf 1080983767537811480) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 138001460625470) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647175) (lf 774702707851493400) (lf 647175) (lf 647175)) (node (lf 1450151) (lf 15034171548) (lf 1450151) (lf 1450151)) (node (lf 119310502125705) (lf 1117024664016584816) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856716849) (lf 6493992579054663139336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657349) (lf 864791188308672519) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226791) (lf 8486322028001467220020) (lf 12819226791) (lf 12819226791)) (node (lf 680005) (lf 1130512368053829652) (lf 680005) (lf 680005)) (node (lf 2105595) (lf 855765298430066708) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 774704908015599640) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 1035947773277290550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020317460381850) (lf 16442982432) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 96768029491236) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 864785696924631084) (lf 15235063971) (lf 15235063971)) (node (lf 6778560517) (lf 9150611986836148224064) (lf 6778560517) (lf 6778560517)) (node (lf 1630363545428901930) (lf 1130525565549002822) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 98966516588596) (lf 1433759) (lf 1433759)) (node (lf 783720904639398026) (lf 7896017206044386557996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15772377291) (lf 1130493675550572552) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 107761266884616) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 1835015) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124835161333678096) (lf 8486367063997741006900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 1130496975025029142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018081) (lf 7305649325995941199894) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 1008900884731887640) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581237) (lf 14631305280) (lf 1581237) (lf 1581237)) (node (lf 1004422578034032798) (lf 1130525563267301412) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195179) (lf 108862791794726) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548869) (lf 3522869) (lf 108864402407486) (lf 548869)) (node (lf 6375858207) (lf 15033630744) (lf 6375858207) (lf 6375858207)) (node (lf 4228309039) (lf 131955757547606) (lf 4228309039) (lf 4228309039)) (node (lf 15369789635) (lf 16845684774) (lf 15369789635) (lf 15369789635))) (node (node (lf 13490135177) (lf 3359091) (lf 13490135177) (lf 13490135177)) (node (lf 125905692565667) (lf 1053942378832674870) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1080983771698561110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 16846143582) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879587985) (lf 11543085063) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511117) (lf 131952938975276) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1103472078054785036) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 7305658327697637818380) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346057) (lf 123158725189704) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691421747) (lf 9150666023434607001652) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 1130494776270176282) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 999881586957221910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3162439) (lf 7969903275824812474438) (lf 1597575)) (node (lf 1297054836638023696) (lf 1008916277894905880) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953559217) (lf 136354743648356) (lf 12953559217) (lf 12953559217)) (node (lf 1099004218327990436) (lf 1130514568956166192) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 1026926278626541632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1053967671760863332) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 6493929528659879837704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 864790088797028363) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 1053962171115716652) (lf 4228243499) (lf 4228243499)) (node (lf 1513271052884049936) (lf 1130485979774369812) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577781943) (lf 6125039689778361270292) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 131956025982987) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058227) (lf 8633941017687197483062) (lf 12685058227) (lf 12685058227)) (node (lf 136904298930329) (lf 1103473178908606496) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195157) (lf 882793493264105504) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 1117015863091724312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15235326147) (lf 8634040102376557953088) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 16443228222) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 10201653272) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 128657894113386) (lf 1351817) (lf 1351817)) (node (lf 110514207752328) (lf 9150639028225121796196) (lf 110514207752328) (lf 110514207752328)) (node (lf 141303419363505) (lf 7969741112153366380552) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 702645114753925252) (lf 119858982379574) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 5973254165) (lf 1103500665894404116) (lf 5973254165) (lf 5973254165)) (node (lf 2105581) (lf 107762072190996) (lf 2105581) (lf 2105581))) (node (node (lf 1270031589404983306) (lf 900805697582202904) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819292311) (lf 1053965470321688630) (lf 12819292311) (lf 12819292311)) (node (lf 1576312102153994270) (lf 1130494776941264932) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277089) (lf 882795692287361060) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 819754098697355316) (lf 15235113123) (lf 15235113123)) (node (lf 15369576645) (lf 981902379933417544) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234498218) (lf 138002265931850) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187857) (lf 100066028216374) (lf 1187857) (lf 1187857)) (node (lf 1053937981793255562) (lf 100067101294636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906463941) (lf 1130500272620437512) (lf 15906463941) (lf 15906463941)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 15301640203) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 1008916279773954100) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1103490770423824406) (lf 122610110881943) (lf 122610110881943)) (node (lf 1157561459784024256) (lf 91269531746326) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 103914654638221) (lf 9150359763266782461976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581209) (lf 128655746220096) (lf 1581209) (lf 1581209)) (node (lf 140752589668568) (lf 1130534359360454692) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375405) (lf 7969786166841337839658) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 12751339582) (lf 548875)) (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (node (lf 105565935550638) (lf 15436824678) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007331) (lf 1130500274902138922) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 12148056197) (lf 14362574934) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 8486529212276024311894) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856897103) (lf 16846274670) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812111379) (lf 963864887586111532) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1103475376589717516) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 1080973870792310856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 3691405331) (lf 14631223350) (lf 3691405331) (lf 3691405331)) (node (lf 8120901705) (lf 1130507970409906202) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 122055857782806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342663) (lf 118760544075846) (lf 1335443)) (node (lf 123705863954589) (lf 1008923974476415000) (lf 123705863954589) (lf 123705863954589)) (node (lf 17248559281) (lf 131957099724906) (lf 17248559281) (lf 17248559281)) (node (lf 61029808365607) (lf 1130522265537675312) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 12282290339) (lf 119860190478408) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 1117019166055792742) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 82472499068936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941843) (lf 1026919677798285323) (lf 3556941843) (lf 3556941843)) (node (lf 7449600047) (lf 8634112148975479734316) (lf 7449600047) (lf 7449600047)) (node (lf 679955) (lf 1103473178103300116) (lf 679955) (lf 679955)) (node (lf 25233924214) (lf 6272631656766815633428) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876937) (lf 1080989263955099748) (lf 10268876937) (lf 10268876937)) (node (lf 12685058197) (lf 8855337975369133785142) (lf 12685058197) (lf 12685058197)) (node (lf 1117012018962432152) (lf 1103486373048336416) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3277079) (lf 8781541979780278698016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 9150611964845915668504) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1035947773948379200) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 1130522266879852612) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 963853892201398296) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 1053968767111741542) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 9150666053121420951658) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837104) (lf 93467615510536) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 12885426183) (lf 1237015) (lf 1237015)) (node (lf 35737416605713) (lf 126455917625396) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 1103512760522489876) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 118757188632596) (lf 1941693) (lf 1941693))) (node (node (lf 120407194820755) (lf 1053928084913078296) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 9150611981338590085174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1130500274499485732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 11006509092) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 55528894275619) (lf 963869286773473332) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 9150548940839411433544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177963) (lf 1130534361910591562) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 105563585773579) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 981884785868062764) (lf 24741897609229) (lf 24741897609229)) (node (lf 13557596300) (lf 1130514566271811592) (lf 13557596300) (lf 13557596300)) (node (lf 2023651) (lf 9127460872) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 15704342539) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460909) (lf 8855401024664405458996) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 137998776270870) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 7969786155846221561878) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 14631370824) (lf 12953559221) (lf 12953559221)) (node (lf 140752589619360) (lf 1103486373450989606) (lf 140752589619360) (lf 140752589619360)) (node (lf 3522861) (lf 108863060230186) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 130854635290686) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 981890282084106264) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 15302656100) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 138000118448170) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 125905692565637) (lf 15436316774) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076833871) (lf 76974940848136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 1035922479140667399) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 9150485875051465343020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 1103486371706159116) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 111060070252556) (lf 974903) (lf 974903))) (node (node (lf 88520954929301) (lf 123159664312331) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509769) (lf 137999044706330) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3195211) (lf 118760812511306) (lf 1089541)) (node (lf 106113677893785) (lf 8855401009271242670104) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 981894682815037504) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 1130534360165761072) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139271) (lf 117656804573195) (lf 139271) (lf 139271)) (node (lf 15503646887) (lf 1026938373254447190) (lf 15503646887) (lf 15503646887)) (node (lf 12101460469257547055112) (lf 1080990369439416422) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080995317913600174) (lf 720650712538939400) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10182836929063844724740) (lf 1116991671687872523) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040468655) (lf 7084369478396991160372) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 17249018073) (lf 6494019607249497178132) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307817394313) (lf 1117019160485757030) (lf 119307817394313) (lf 119307817394313)) (node (lf 30239992635415) (lf 8486466144289054965814) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1130512368859136032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 130852622024736) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 6644097059) (lf 9150666008041444212760) (lf 6644097059) (lf 6644097059)) (node (lf 4899512387) (lf 1053965470992777280) (lf 4899512387) (lf 4899512387)) (node (lf 61030076801067) (lf 1130514570432561222) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695883) (lf 1053925882802143239) (lf 1695883) (lf 1695883)) (node (lf 96218878664867) (lf 1117024659453182064) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698537163) (lf 1103464381204840456) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 7231979435594699227144) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 13422878792) (lf 47832446984211) (lf 47832446984211)) (node (lf 11215908654132681342992) (lf 7379562419573154644020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1130491477466808342) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 8191075027137100775446) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 981871590588432522) (lf 94568200896536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953510041) (lf 9150639002936354357302) (lf 12953510041) (lf 12953510041)) (node (lf 1008928926708973774) (lf 1130512369127571492) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227943) (lf 104464745218086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 1080962877085319220) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 1117012567778066504) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177957) (lf 2056272) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 126454307012615) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 105564659515436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 16442785800) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 122054918258696) (lf 2056403) (lf 2056403))) (node (node (lf 7896026205551489900678) (lf 16643981319) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607917) (lf 1080983769416859700) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191327264458147414166) (lf 16442900502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 882787995705966614) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 1008906382290108440) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 128656283091016) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 1103492970520854566) (lf 6778806339) (lf 6778806339)) (node (lf 3260721) (lf 104465416306736) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 107764890763326) (lf 90117)) (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 125358687682646) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459491) (lf 1103503965637296166) (lf 7181459491) (lf 7181459491))) (node (node (lf 13490004101) (lf 3441009) (lf 13490004101) (lf 13490004101)) (node (lf 11611185315) (lf 123157517402166) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 8855491107652069310536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 1103512765085892696) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 810742494416699403) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1130485979237498892) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 82472767504396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48929945346069) (lf 963875882702389312) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607889) (lf 8855464075059188760628) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1103472078994309146) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597573) (lf 3473729) (lf 13153992772) (lf 1597573)) (node (lf 35736342749209) (lf 9150449835259330035736) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 126459138850916) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1130534359763107882) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 56628540137507) (lf 963875883843240000) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 128657894621290) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 81372987424776) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 12080021511) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 8855401020266358947884) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 16845471756) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130775) (lf 7305586274501646270484) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 128657491050503) (lf 10805780631) (lf 10805780631)) (node (lf 169328347856916) (lf 981890284097372214) (lf 169328347856916) (lf 169328347856916)) (node (lf 136903762043033) (lf 1130534358689366042) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 855771895499833376) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 123705863905425) (lf 1026943870544150552) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 1008923977160769600) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 1103500668712976446) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 810731504870522904) (lf 385055) (lf 385055)) (node (lf 1368201) (lf 128657491460202) (lf 1368201) (lf 1368201)) (node (lf 119310502109321) (lf 8634112179761805312100) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317723713616) (lf 90169080578056) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339658901) (lf 864791188308672523) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 8855256909476329340980) (lf 16040452263) (lf 16040452263)) (node (lf 679957) (lf 1130514567077117972) (lf 679957) (lf 679957)) (node (lf 2056429) (lf 7969849205141493235732) (lf 2056429) (lf 2056429))) (node (node (lf 1270031589404983306) (lf 819740904289386520) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11437512780695877238806) (lf 1053962171786805302) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 16845635616) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 7969849213937586257956) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 11476983971) (lf 900814493943660588) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 8634112159970596012096) (lf 13490495683) (lf 13490495683)) (node (lf 1630361895557480490) (lf 16443293766) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 98966515908619) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 8412526040109193527340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1103473177297993736) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 891787498379329544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 1835143) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124835161333661712) (lf 8855301945472603127860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441748167) (lf 1130500273559961622) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952545) (lf 90170020102166) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186381) (lf 8412490000317058220056) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953493657) (lf 15033958464) (lf 12953493657) (lf 12953493657)) (node (lf 141302345490649) (lf 16443015204) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244331) (lf 999890383050244134) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 7969903271426765963326) (lf 286727)) (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (node (lf 4228309023) (lf 136353804124246) (lf 4228309023) (lf 4228309023)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603))) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12148121765) (lf 1080963976596946998) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520195) (lf 1026943874704900182) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929871) (lf 1103512765488545886) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 792721505079361672) (lf 11543085067) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577741) (lf 136350985551916) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130493675819008012) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8191102043237306908684) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187619) (lf 105565330604086) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 1130496975293464602) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 10066984982) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3211591) (lf 999907975236288582) (lf 1204363)) (node (lf 10625612834976808763408) (lf 8633977029991542095896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953559201) (lf 128658296356966) (lf 12953559201) (lf 12953559201)) (node (lf 9003074083391570215076) (lf 134701986218032) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10537279629) (lf 3408255) (lf 10537279629) (lf 10537279629)) (node (lf 10847144912192639614982) (lf 1035933477881299008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 1080989269525135460) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058063) (lf 7305586267904576503816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 900818890580885556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1080983768879988780) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1103469879568367636) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877015) (lf 136354475335800) (lf 14563877015) (lf 14563877015)) (node (lf 12148170917) (lf 8855301946572114755638) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454570696) (lf 1130494776672829472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162391) (lf 891800692518862880) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 8486529178191163850776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624729795) (lf 8855401031261475225664) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 16845881406) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187979) (lf 10200743947) (lf 1187979) (lf 1187979)) (node (lf 1450121) (lf 136354475507832) (lf 1450121) (lf 1450121)) (node (lf 972888033719779464) (lf 9150666049822886068324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753663541484) (lf 8191102041038283653128) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 810733705035423890) (lf 123157517230134) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737416622125) (lf 14631206964) (lf 35737416622125) (lf 35737416622125)) (node (lf 565269) (lf 1130525562193559572) (lf 565269) (lf 565269)) (node (lf 2105533) (lf 108861583835156) (lf 2105533) (lf 2105533))) (node (node (lf 87421711769747) (lf 119857237655576) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282290327) (lf 8486529194683838267446) (lf 12282290327) (lf 12282290327)) (node (lf 123710025195735) (lf 1103475378200330276) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 891802891542118436) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 12080873524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 1008923977697640520) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 1130525565817438282) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 1277963) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 1103486371437723656) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 8191264170624869285896) (lf 2007251) (lf 2007251))) (node (node (lf 118208171548823) (lf 15301959780) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460911) (lf 9150485879449511854132) (lf 12953460911) (lf 12953460911)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 98966247473176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2040001) (lf 131954281152576) (lf 2040001) (lf 2040001)) (node (lf 123709958062240) (lf 1103475378334548006) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391789) (lf 96768432144426) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 1071961172301447230) (lf 286739)) (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550622) (lf 15705260138) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772442819) (lf 1130507971483648042) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 15369412773) (lf 1786012) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 8634103164865969160278) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856897071) (lf 6051162634893771505672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570207763) (lf 119858310512647) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 8633941012189639344172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1130496974353940492) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 96766418878476) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 1117002667811340360) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11289650596080848748562) (lf 15033876534) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5973286937) (lf 1130511268944838682) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 130851950936086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3424585) (lf 8781623065464292442182) (lf 1597587)) (node (lf 123705863954585) (lf 8412679151501408124952) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559265) (lf 136355146301546) (lf 17248559265) (lf 17248559265)) (node (lf 56631493189671) (lf 1130525564072607792) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 15503515811) (lf 1053952274437324872) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1080992568060018794) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913796814) (lf 7453178234893030866952) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677893637) (lf 1053941275965161483) (lf 1677893637) (lf 1677893637)) (node (lf 11879702699) (lf 8855473077860397006892) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1130494775867523092) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 6493992585651732906004) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280490633) (lf 1080989262411497483) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148056213) (lf 9150485880549023481910) (lf 12148056213) (lf 12148056213)) (node (lf 1117015867454455960) (lf 1130507970812559392) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293463) (lf 999887084515360800) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 8634112137980363456536) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1080983770222166080) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 1130525565414785092) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 123155503964184) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 1080990364876013670) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1486230763019452426) (lf 1130480481410842632) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140753663541424) (lf 7010555456314998652936) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 47830433718291) (lf 12886007872) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1130534358286712852) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058959936815292) (lf 7305604289999667413014) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 711654513434574986) (lf 1080949682677350424) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1499317) (lf 8634112154473037873206) (lf 1499317) (lf 1499317)) (node (lf 123710025162911) (lf 1103486373316771876) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309861) (lf 118758262374436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 29140078338053) (lf 1026919681556774964) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 123159933681736) (lf 1630279) (lf 1630279)) (node (lf 15906726117) (lf 134704670638160) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 109961632350215) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8486322023603420708908) (lf 26941055082509) (lf 26941055082509)) (node (lf 15839346828) (lf 137997836746760) (lf 15839346828) (lf 15839346828)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635))) (node (node (lf 6715326495144419672198) (lf 16107044871) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686289) (lf 9150548929844295155764) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 1103500666028621846) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 7379517368183718068248) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559213) (lf 15034024008) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1130507971215212582) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 11409162282) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8191246189211708604484) (lf 1106053)) (node (lf 14966579351) (lf 1008911879848329240) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 15436873830) (lf 1581121) (lf 1581121)) (node (lf 195719848542276) (lf 1130522265135022122) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 125906229436549) (lf 15704752234) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 8855491115348650704982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 5534689829625983565832) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 1080958476085460999) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 981902378054369324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998051014) (lf 1130507969470382092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798679) (lf 118756651761676) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 1035945571099918422) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 1130522264061280282) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3244363) (lf 14496235600) (lf 872488965)) (node (lf 123705863938201) (lf 9150548914451132366872) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 1008916280579260480) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 1130511271360757822) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 15033491467) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 1035945572509204566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095304) (lf 1117019166458445926) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1080995317645164718) (lf 7969714090555602108424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 86321931657363) (lf 1116991672963498036) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 7896026217641687826484) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130500273425743892) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284696) (lf 7010555462912068419604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563942553) (lf 1080992560946429959) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 8855401025763917086774) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1130514567882424352) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (node (lf 11208532131) (lf 810742501396086828) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 8486529200181396406336) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 138001997496390) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1053925882802143243) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 6715425585324827770924) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772278987) (lf 1130485978969063432) (lf 15772278987) (lf 15772278987)) (node (lf 974899) (lf 7969849198544423469064) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 13422362635) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333678124) (lf 7896071253637961613364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426780905495) (lf 1130493676490096662) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640521278) (lf 87970996813846) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223397525) (lf 7084324427007554584600) (lf 88521223397525) (lf 88521223397525)) (node (lf 1499289) (lf 9150666024534118629430) (lf 1499289) (lf 1499289)) (node (lf 1008928926708973726) (lf 1103492970386636836) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260711) (lf 891803991053746214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10773132750418740527108) (lf 1116991674104348724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 1117015866312949832) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974509) (lf 138004682096720) (lf 1974509) (lf 1974509))) (node (node (lf 5436088337) (lf 126454307283046) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 109962706092076) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 16845438984) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 81373255860236) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551422750854) (lf 16644104312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 1026943872423198772) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 16845553686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 107762206408726) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8412535036313332006936) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 131954818023496) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 1130514568285077542) (lf 6778806307) (lf 6778806307)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 8781532989073698357310) (lf 155653)) (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (node (lf 4362592311) (lf 126458199326806) (lf 4362592311) (lf 4362592311)) (node (lf 15504023779) (lf 1130525563401519142) (lf 15504023779) (lf 15504023779))) (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 12148056227) (lf 1026920781068402742) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 1026940576170016854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 810742500255236140) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059277) (lf 126455380754476) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1130488178260787212) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7969732107153134878732) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768329) (lf 1035933474257108999) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 8855473082258443518004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401673) (lf 1130493676758532122) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 8781541974282720559126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3522881) (lf 118760409858116) (lf 1204359)) (node (lf 35736342700049) (lf 7896107267041817853976) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575601) (lf 128658162139236) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260036) (lf 1130507971886301232) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 56628540203047) (lf 119859653607488) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 131956429504624) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090855) (lf 5903633718300100444168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 12080701492) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 9150548925446248644652) (lf 7449485359) (lf 7449485359)) (node (lf 1513271052884099088) (lf 1130534357749841932) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 7969669061156398088212) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394327) (lf 128657491320938) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387137825643986964) (lf 8412580088802280210486) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930377) (lf 1103472079396962336) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 104464342564896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1035951069798907928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624713411) (lf 8412679173491640680512) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1130522266477199422) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 819738704125280280) (lf 647199) (lf 647199)) (node (lf 1450149) (lf 136354072854648) (lf 1450149) (lf 1450149)) (node (lf 118760746303684) (lf 8855473108646722584676) (lf 118760746303684) (lf 118760746303684)) (node (lf 202317723713584) (lf 7305658325498614562824) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626117) (lf 900819990092513334) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 9150404814656219037748) (lf 16040583343) (lf 16040583343)) (node (lf 729157) (lf 134700107169812) (lf 729157) (lf 729157)) (node (lf 2056381) (lf 104463537258516) (lf 2056381) (lf 2056381))) (node (node (lf 1270031589404983306) (lf 10470227992) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11437512784544503480342) (lf 1080983769551077430) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376054863) (lf 1130534359092019232) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 104464611000356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 963864888726962220) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 8855473088855513284672) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411765419) (lf 16845946950) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 98966516621364) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438154) (lf 8855247897879028072492) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314768067) (lf 1130494775062216712) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669))) (node (node (lf 87421443301523) (lf 1835019) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 7896107282434980642868) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 1103486372377247766) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952513) (lf 7305658333195195957270) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 8486276976612030644248) (lf 88521223348365) (lf 88521223348365)) (node (lf 1482905) (lf 125357211287616) (lf 1482905) (lf 1482905)) (node (lf 123710025179297) (lf 16845668388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 11140726822) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 111063425695806) (lf 548871)) (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 1835226) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 12886179904) (lf 11611185285) (lf 11611185285)) (node (lf 118211393167559) (lf 1053965472469172310) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856929839) (lf 1130534363252768862) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 7896071249239915102252) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1103473177566429196) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 7969759128750899150860) (lf 991351) (lf 991351))) (node (node (lf 48929945329673) (lf 1035937874518523976) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (node (lf 48934106505241) (lf 1130500273828397082) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 118757322850326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3227975) (lf 13288210502) (lf 1335435)) (node (lf 88521357631641) (lf 9150485864056349065240) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557105825) (lf 131956831289446) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820014244) (lf 138000521101360) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11611021453) (lf 3441023) (lf 11611021453) (lf 11611021453)) (node (lf 10847144912193109417990) (lf 1053947876390813760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1053968771272491110) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 7969669054559328321544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 963869285364187188) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 1117015864433901612) (lf 4228243495) (lf 4228243495)) (node (lf 712787) (lf 1130491477332590612) (lf 712787) (lf 712787)) (node (lf 2039929) (lf 8191075026037589147668) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1035953265466703879) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170901) (lf 981894682143948854) (lf 12148170901) (lf 12148170901)) (node (lf 1008925627905540248) (lf 1130496975696117792) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 8191246169420499304480) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 8634103130781108699160) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14161600707) (lf 9150548936441364922432) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 1103512763341062206) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 10201686040) (lf 1187975) (lf 1187975)) (node (lf 96768164659336) (lf 1035953269090599012) (lf 96768164659336) (lf 96768164659336)) (node (lf 118760746303624) (lf 9150639029324633423974) (lf 118760746303624) (lf 118760746303624)) (node (lf 1153054011731837104) (lf 91268592222216) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 810731505810817156) (lf 1035927978913873974) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62125695688749) (lf 15033860148) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531272257321074708) (lf 16442884116) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2007277) (lf 8781541973183208931348) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 1026906487148806168) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577388695) (lf 8634103147273783115830) (lf 16577388695) (lf 16577388695)) (node (lf 123710025195727) (lf 1130496975964553252) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 8191246171619522560036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 864790094971142196) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8412679177889687191624) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 16443326538) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731789) (lf 1278091) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906414733) (lf 1130507969201946632) (lf 15906414733) (lf 15906414733)) (node (lf 2007219) (lf 111059801817096) (lf 2007219) (lf 2007219))) (node (node (lf 118208171532435) (lf 15436144742) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686383) (lf 1008923976355463220) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 1103492969447112726) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 7305676347593705472022) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 7379508360984463310872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2039961) (lf 136352327729216) (lf 2039961) (lf 2039961)) (node (lf 1153045214564909216) (lf 1130496976098770982) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440941) (lf 7969849217236121141290) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 118760007204926) (lf 548883)) (node (lf 12819095707) (lf 7379562404179991855128) (lf 12819095707) (lf 12819095707)) (node (lf 105565935485086) (lf 16107913328) (lf 105565935485086) (lf 105565935485086)) (node (lf 15772442787) (lf 1130512369530224682) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 15369281669) (lf 1835164) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 8855464093750886432854) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211023) (lf 6272523563778688778248) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 1026915279751708679) (lf 1812127763) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 8855301941074556616748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 1103478675124649996) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 104463000387596) (lf 974951) (lf 974951))) (node (node (lf 10330573015638421454856) (lf 119861129830486) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12148170915) (lf 125356540198966) (lf 12148170915) (lf 12148170915)) (node (lf 8120901657) (lf 1130512368456482842) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 10335420442) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3457353) (lf 122059079008326) (lf 1597603)) (node (lf 123708011454623) (lf 8486466127796380549144) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 136355548954736) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 16443113520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611119757) (lf 83571943604235) (lf 11611119757) (lf 11611119757)) (node (lf 12282355879) (lf 1080973872201597000) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1117024663613931632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796782) (lf 84671522357256) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3556974613) (lf 1080962874132037643) (lf 3556974613) (lf 3556974613)) (node (lf 11879702695) (lf 8855491092258906521644) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1103475377126588436) (lf 14698602707) (lf 14698602707)) (node (lf 25233924184) (lf 7305658332095684329492) (lf 25233924184) (lf 25233924184))) (node (node (lf 14563877013) (lf 1117018060974129252) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 1008923976489680950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 1103489671583268896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 10738073632) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 9150620972045170425880) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1026943873228505152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 16443277380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 1026904284635267079) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 1117019161895043174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1486246156383641610) (lf 1103463281693196296) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 140753663525040) (lf 7969786148149640167432) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 30238650343447) (lf 12885426187) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672337) (lf 131953475846196) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 7305631311597431685142) (lf 7449862207) (lf 7449862207))) (node (node (lf 981871590655615114) (lf 1116978479696379928) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12282405017) (lf 8855473083357955145782) (lf 12282405017) (lf 12282405017)) (node (lf 122610245099727) (lf 1130507971080994852) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 93469628776486) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 1035926880811532340) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 1035947774485250120) (lf 47833655337027) (lf 47833655337027)) (node (lf 1941739) (lf 138003608223824) (lf 1941739) (lf 1941739))) (node (node (lf 3288473609) (lf 109961632866376) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 8633895976193365557292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129755929673868) (lf 1130522262853320712) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 118756383326216) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 16107044875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686381) (lf 123159933517876) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1130522263792844822) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 104463671476246) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 125357748158536) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 118758665027626) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 108864805060676) (lf 1138821)) (node (lf 14966841503) (lf 8412580072309605793816) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 15705309290) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542244) (lf 1130525563669954602) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 16107405424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 9150639020528540401750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 5903624711100845686792) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 1116987274648551468) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 1008923975818592300) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1130512367516958732) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 1035945568885194763) (lf 10268893333) (lf 10268893333)) (node (lf 819754100241744018) (lf 136351656640566) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509721) (lf 1130525562596212762) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 747685504442744864) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 14898937936) (lf 1409359877)) (node (lf 106113677893777) (lf 123159933288472) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 8486403099391829803072) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1130512370872401982) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 85772108619800) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 1053959971018719318) (lf 11879637157) (lf 11879637157)) (node (lf 119310502125765) (lf 1080992568462671978) (lf 119310502125765) (lf 119310502125765)) (node (lf 1076488969238724782) (lf 87970057289736) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 981884786404933684) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 96766955749396) (lf 2056427) (lf 2056427))) (node (node (lf 14563877001) (lf 1080992560946429963) (lf 14563877001) (lf 14563877001)) (node (lf 11437260579116744491030) (lf 9150548930943806783542) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1126021967331868826) (lf 137999447359520) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195163) (lf 93469494558756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 11476967587) (lf 819749700650844204) (lf 11476967587) (lf 11476967587)) (node (lf 6778560579) (lf 8634103152771341254720) (lf 6778560579) (lf 6778560579)) (node (lf 1630363545429098570) (lf 1103500669249847366) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 1080947482513244184) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 98967589650476) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698504387) (lf 1130488177992351752) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 104462731952136) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 981890283963154484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1103473178237517846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014103650366) (lf 6272631657866327261206) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521223397517) (lf 7379472332187444281368) (lf 88521223397517) (lf 88521223397517)) (node (lf 2039991) (lf 109964048269376) (lf 2039991) (lf 2039991)) (node (lf 1008928926708908190) (lf 1130514568150859812) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773348927599370608674) (lf 12215091254) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687883331) (lf 9150611991234194735176) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177901) (lf 1103503968992739416) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 128653330300935) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1130534357481406472) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 6051207673089068548108) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 16643981323) (lf 1253401) (lf 1253401)) (node (lf 12953460881) (lf 1035951071677956148) (lf 12953460881) (lf 12953460881)) (node (lf 9076770979996205891734) (lf 1103512760656707606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 8633895965198249279512) (lf 6375612447) (lf 6375612447)) (node (lf 864795044384964764) (lf 136352864600136) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7181492323) (lf 134701315129382) (lf 7181492323) (lf 7181492323)) (node (lf 3195187) (lf 107763951239216) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 891817185193279550) (lf 286725)) (node (lf 6375596055) (lf 14630977560) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 128657222615126) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 16443031590) (lf 15772459235) (lf 15772459235))) (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 15369281699) (lf 1035927980323160118) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 1053962173934288982) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929895) (lf 16443490398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 128654404042796) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1130491476795719692) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 90169349013516) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233367) (lf 963880280480464968) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466419) (lf 9150620987438333214772) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1103473178505953306) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 7969903249436533407766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3547567) (lf 8781623064364780814404) (lf 1335431)) (node (lf 10625612834976808763408) (lf 981894680130682904) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575585) (lf 131956697071716) (lf 12953575585) (lf 12953575585)) (node (lf 1099008066820260004) (lf 1130512369932877872) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9731940485) (lf 3359103) (lf 9731940485) (lf 9731940485)) (node (lf 10846928735012479320070) (lf 123158188490816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 136354476015736) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090831) (lf 6124994647185017716744) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 12080021515) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 123159933452332) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540187664) (lf 1103464382010146836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893321) (lf 131956025982983) (lf 10268893321) (lf 10268893321)) (node (lf 169328347742228) (lf 8486367065097252634678) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622395033) (lf 1130493677161185312) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326223) (lf 7305793446681575456800) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 1080987066072694808) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 8486466149786613104704) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1130525565012131902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 10200743943) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 126458870857830) (lf 11879620745) (lf 11879620745)) (node (lf 972888033719779464) (lf 8855491123045232099428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 202317723467824) (lf 747672310303211528) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6641530511650192507012) (lf 963870384875814966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 729109) (lf 137998642053140) (lf 729109) (lf 729109)) (node (lf 2105589) (lf 8781505944386189901844) (lf 2105589) (lf 2105589))) (node (node (lf 155033153003530) (lf 864776900563173400) (lf 155033153003530) (lf 155033153003530)) (node (lf 12819292327) (lf 1026943872557416502) (lf 12819292327) (lf 12819292327)) (node (lf 6376054815) (lf 1103473179177041956) (lf 6376054815) (lf 6376054815)) (node (lf 3244321) (lf 7305793448880598712356) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 1053936881274535980) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 8855491103254022799424) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498250) (lf 1130534361642156102) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7600842271574581133446) (lf 100066027552775) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1053936882281627786) (lf 9150395803058917769260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478159274122) (lf 1130496974085505032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056437) (lf 108860778528776) (lf 2056437) (lf 2056437))) (node (node (lf 100615582834835) (lf 1835147) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783085) (lf 981894682009731124) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1130507970141470742) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248821441) (lf 7969741119849947774998) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 8855211858086892765208) (lf 103914654638229) (lf 103914654638229)) (node (lf 2039989) (lf 126456722931776) (lf 2039989) (lf 2039989)) (node (lf 141302345441441) (lf 1103512761596231716) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309867) (lf 118758396592166) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 972881979022901310) (lf 286731)) (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 15302606948) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1103478677137915946) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 15369347237) (lf 13423050824) (lf 15369347237) (lf 15369347237)) (node (lf 127007486189767) (lf 1117015867252473942) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 16443621486) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 900814492534374444) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 981890283426283564) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 93467883945996) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 1053952273028038728) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691405347) (lf 117659958689846) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 1103486372645683226) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 8781623039076013375510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8191327255104513048646) (lf 1597579)) (node (lf 106113677910173) (lf 981902376712192024) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953460897) (lf 136354877866086) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 1080969474155085888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1080990369036763238) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994831) (lf 8191029983444245594120) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1677893651) (lf 123157382332427) (lf 1677893651) (lf 1677893651)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 680003) (lf 1103472078591655956) (lf 680003) (lf 680003)) (node (lf 206716307161176) (lf 87970862596116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805780629) (lf 1080989262411497479) (lf 10805780629) (lf 10805780629)) (node (lf 12685058213) (lf 8486403093894271664182) (lf 12685058213) (lf 12685058213)) (node (lf 1117015867454570648) (lf 1130500274231050272) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227927) (lf 108862389141536) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 8855464059666025971736) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 123159933616192) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 1130534361105285182) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302673) (lf 900803497418096664) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 1080989265364385892) (lf 1400875) (lf 1400875)) (node (lf 118760746287240) (lf 9150666050922397696102) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507124990128) (lf 6494019600652427411464) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 810733705035423876) (lf 1116992772206690358) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446959) (lf 125356405981236) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 9932767252) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 1035913686403563544) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 8855464076158700388406) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 1103478676735262756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 108862657576996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 55528357404707) (lf 900818891990171700) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543813) (lf 8634040106774604464200) (lf 15369543813) (lf 15369543813)) (node (lf 9224444022773874507946) (lf 16845979722) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288473613) (lf 105563585773575) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 15839346884) (lf 1130512367248523272) (lf 15839346884) (lf 15839346884)) (node (lf 2056439) (lf 999873890375827464) (lf 2056439) (lf 2056439))) (node (node (lf 118209782145171) (lf 15435874315) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 8412679166894570913844) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 1130514567211335702) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 7305703369191469744150) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 7896017195049270280216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1116998272919437464) (lf 117661166649416) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 140752589668512) (lf 1130500274633703462) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457325) (lf 104465013653546) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 8781623061066245931070) (lf 548899)) (node (lf 14966579355) (lf 7896071238244798824472) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 16644784248) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8634112179769926238370) (lf 1130514568553513002) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 125906229502117) (lf 15302099044) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 8634112172065223917654) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960551) (lf 6493884492663606050824) (lf 7449960551) (lf 7449960551))) (node (node (lf 5570224147) (lf 1026915282369413164) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486540) (lf 1008916279237083180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1130500272888872972) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 108861046964236) (lf 974935) (lf 974935))) (node (node (lf 10330573015638421438472) (lf 123159664713814) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12148170899) (lf 126456051843126) (lf 12148170899) (lf 12148170899)) (node (lf 66526426767385) (lf 1130514567479771162) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 118757591285786) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 13556645962) (lf 7158066364012550996100)) (node (lf 88521223381137) (lf 8634040080386325397528) (lf 88521223381137) (lf 88521223381137)) (node (lf 9445602264933595480224) (lf 7896107289032050409536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219142) (lf 16845766704) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6346382602072256233604) (lf 10470088715) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 1117002669220626504) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 1053968771675144294) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855513644349823500462) (lf 6125039683181291503624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3556941829) (lf 1116991672695062580) (lf 3556941829) (lf 3556941829)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1130496974890811412) (lf 14430134467) (lf 14430134467)) (node (lf 16712130777) (lf 8191102047635353419796) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805780617) (lf 1117018061242564708) (lf 10805780617) (lf 10805780617)) (node (lf 1499191) (lf 8412679167994082541622) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1130511269347491872) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 118757993938976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 3422871587) (lf 8855491081263790243864) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 1035951072483262528) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 1026904286984699928) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 1080992563899269226) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175328513094792527882) (lf 1130484879457419272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 96766150443016) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 13422362631) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446929) (lf 136351522422836) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 1103469879702585366) (lf 52232641470487) (lf 52232641470487)) (node (lf 210014640652382) (lf 7969714098252183502870) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 981870491076804746) (lf 6715389545532692463640) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581239) (lf 8855491097756464660534) (lf 1581239) (lf 1581239)) (node (lf 122610245099679) (lf 1130511269615927332) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 7969849215037097885734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3441003) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528357404677) (lf 1053941279321047092) (lf 55528357404677) (lf 55528357404677)) (node (lf 47834058006599) (lf 1053962172994764872) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726061) (lf 2007120) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 117658214260822) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 9150404810258172526636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15839297676) (lf 1130525561388253192) (lf 15839297676) (lf 15839297676)) (node (lf 2056419) (lf 8781623031379431981064) (lf 2056419) (lf 2056419))) (node (node (lf 7896026202252887867526) (lf 16107266160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751766673) (lf 1026940573888315444) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571270) (lf 1130525562327777302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 981884784525885464) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 126457259802696) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 1130512369261789222) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7969849220534656024624) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 972885277557784644) (lf 1204357)) (node (lf 8191210140627843104918) (lf 8486367048604578218008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 16107962480) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 16443064362) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368103) (lf 16644276344) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9150666042126304673878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449960495) (lf 7010429355525432049672) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 8412679162496524402732) (lf 3288719403) (lf 3288719403)) (node (lf 62127843385361) (lf 1130514566540247052) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 6493929535256949604372) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 1117010364392734806) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 16442933274) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 91270202834976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 122060286967896) (lf 2483101701)) (node (lf 123705863938193) (lf 1035947771264024600) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570601027) (lf 8633977051981774651456) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526567) (lf 1130514569895690302) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 85772108652568) (lf 385035) (lf 385035)) (node (lf 1368229) (lf 1080981568782991446) (lf 1368229) (lf 1368229)) (node (lf 110514274869385) (lf 1117021365481701482) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 12214951990) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 8412535051706494795828) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 1130507970007253012) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056411) (lf 7231979442191768993812) (lf 2056411) (lf 2056411))) (node (node (lf 7969714099905612644488) (lf 1117021359777448042) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 1026940574022533174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331803290) (lf 1130525562998865952) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 12013838499) (lf 11544002604) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 8855464081656258527296) (lf 6778593349) (lf 6778593349)) (node (lf 1630363545429098538) (lf 1130522267014070342) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 1116976279532273688) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 7084360466799689891884) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 1130491476527284232) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 8781505937789120135176) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 1785867) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 8412580087702768582708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018097) (lf 6493992586751244533782) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638235) (lf 7895981166252251250712) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711606425) (lf 117660629778496) (lf 16711606425) (lf 16711606425)) (node (lf 1008928926440472734) (lf 1103503965503078436) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162411) (lf 8191246172719034187814) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143287027277830) (lf 3375473) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 864791194482769974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 8634112164368642523208) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 16443441240) (lf 1941733) (lf 1941733))) (node (node (lf 9731940489) (lf 128653330571370) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 14631141420) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 16644137080) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174817457) (lf 1117015864970772532) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061472918) (lf 1130534358420930582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 7969885235038023893014) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 9150404799263056248856) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 14631485526) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 137999850012710) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 108863462883376) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p36243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459604a804d016d458e39e8689185545863a2915f809a013c0f8515d80761dec03e82a90f12005c3b6882909052cce3448b32a23f141c2858e58906320c43bec0c90efa1e9a3bdc7d50fba1db43bd8789105e447a8adc7a10191455e10c9156a23f447c03e5159912220b28abc33d079210628aac7dd10be20ba8a9c06900d637da8a8c2a9229f093c174514d84aa0aa28a5c65b09a9452622085590911451e39f913ca28b00c4174514380d21cf415390d1049e384419e82e8a283442c6d7513d8aea1782867ce292106389a1a0c097219d00361a0800d03ea447620a911787ae106259ac6c11cf1030639e8b330d2e2cd2006ce91227a00341a090fd0656024488390d706820afc1e382c30822106420d821d0432030488e91171a0e340c68590f919a544766d78dd119d243e46b1511781220bbc077911c81831cfc39e80c10a0e14342859117227f420c730513d801a441c89dd0d71c4144e63d7815ca26f36548418d96a26b01e4002815c86bf0d7c0645133813e0d64898c797225f228c3fa400d857e0032896d1290191449689280c8a25722443d74c658e7a319c34b8c64a2531ebc893c8910f4144963d19123a0f205721afc7a506be1fee3bd87faa24307fc1018d76a23f0024241511d864a1cfc39e8359219a1fcc005806700d61db46b08d6b0fbe420c16a865b1add446e04780911b15446607e80f519e500361a0800d222b0f1c20c50c5812a07948624ce191421eaa006c341012a445474881f5043a08641078e2101220cac0068dd11ab6369c6f080f90a1a44640c282c319c100367488341012a4454710832b0122083c10c821d03ea00346d78d631c66143487c82c319d1446603390faa1f3019c01f80f3030a432603c80c91bcb43243c4400d9d220d0404a9115001a3884129832b0122083c10c821d03ea01c439f873d0dee1bbc1768b29078e104415d841b06b2192c3f990830eda1f7c16a865b1ade019c88b4b2981f203f46de400d806243cc01a87450e860d0404a911506263a443a0873f0e7a0ac415984110832106c07181f5043a086410784e705861b340068de51ac6356c6b782ed0cb62ca26f2c73d00ce445c32d8de5166a1a3c5984de58a0e43e41768de4a1f336bc674818501e643e2006c00d1ac1375e6eb8ce10952376288bc32b012238a46ee8dbb1cd60bb407c850d219900366d68e111b16387470b80f9064a023c08a850d0019445639e826305d1444e3178488a2230c8403480c9219a1e8420d877508221f641db82a6a21f434420d83b70821439e87387d4a21b07fc0ae510b83ba440a840c35921020a9a884c8a10fa9441e3a287430e7a0c5c18d8099067a20f2882c31b107b097417447c1914220a23bbc8a30f3d00360e287bd0f821dc43bb879f107a032400684d2a1f3019c048873f0e7a43e406482d11825438687087a4a2071cfc880c09703a943fe3b6878900f143f61078427082943ee06490f98f3a43de3b690f58f8608a2879c215217943c608c8172a1ab03e486a8069044e1f0c3e387c90eda1dd43bb879d0f1a1fe4064807f06c2147473d50ef8f6243b643e87daa1d7057403c90e98f56439e4508788a1cb22a444450d78e7a026486b5075813641d2871c7b304aa438615390df8ef61f7286ec2410bdd436e4558875914a21d286cc7dd01921dec3d250cf8e7e433a86bc33d05c943560fa873f03ee07e46d18d7f21a7025c86750d184aa0a9a867c12103b143361ac90cb81921fcc864c8a10f39431e39f873d01fa0d643f9876d0f3a032427d84fd2181431602a80b6a1871cfc39e85090a0a430673390831ce1221606780d108311e063c08884a17f1c343c38758a17b1cfc827c09703b1204e386904e88271be4377849b093a14542bd44118826038420847858f0a204a3c1c78311391e1e3c388a6a17702ac27b50b98e1e1cba85bc70d0eb542d639990b3874642c644a8801914a20023bfc8970efe208420f485390a61e1e3c388930e6542be1fc8752a15b1c6c23d855ca157087420a80e50bbd42a6382875f0e75429e3868732a14b1c643ad50a3903a202e454880a9007200c210877f1041428645388a90ffd427e1c483a2a13b0224266509b82ae0f02446c88d0dc51ee63c187b8a1331c1439d5097848217c284ac77f101e0f02849c8a910a50e0e44c880286df0e0c1b780e6a12302ac11f81eea11f1bdc374905ca11b0cf4170508b86ae0894211508986760b8a843c67509c213ba842c719080a0efa180c25d06020b82841c09b0a1e112c27350818faa22843f9507f87e61d4a83ec4ab1dcd41ee039849b0e4e12620d6c06d020a06b4045507990fa1ec2130c0d901be00da12fc25f04c21c0a2bcc7270af201cc287849aa0ef01cc2878498a0eb144427350738e461762838c6cb0daa0ce4837c51901cd14fe08f853ea0db1bc437e857a849b041403681b90986022a124c24d019e0922835c109070941a6414906791422102832c3390d7515fe2bf86f30af1176e38482930c5917662ed80e30bb1418e34186f90dd641861fd8752a0bf1be4375905d87ea1d4a82dc33f05c9416613182e0a0af1cc430e9055912a21964528864a0a71be437586830ea5414608f812903d9413e39887591126413645488a6a0971c442c78732a0931c4c399504786a61b1a822c26306760aea821c35305e9) (ReplayFast.packedGroup 6 0x22843c491b91a5200f40c58078a43302440468d61241a340a909c73f0e7a14142848d6f210635aa05fc20b042a038403283bb237636cc079818500f21e243c588a111461e743d58797242602fc19083271c4a384c8e1920d242f0bac04f8d1aa42708541058db3030a03cc10b8e4703ea019439f873d242634fc087815f0ab238f48418e3f0126485628280c8a42708541058db301e6085c72381f500ca46e468d808d238a0322908ce250776358a87bc1f90e7e025c0ec810d02ba43dc3d547bf838647fc89587be8eef006406487770edd1f9e42f87e6907b1cf46e88e11013220f2907c3390d79481e12e9206a41b025439e82ff05c9482e8b380c8a4131e7c06447a986721b2a09cc03d00ca03cc03d87a9027146fe07980eb1b5646fc68751eb813247aa903c73d01320bf417351f1830247c2902d193044d480e03280eb013e01ec900d1910f3147fe08a815ca3fb0cdc20a51fb81220b4a8fcc18d031234a28fbc33305d147ae39e91eaa3eb019407981f9044e05748f9d12b0f8d07563a280970e7e075485e811b03e602741a08cff1a5247c60c58d58a3df1f9c42f879a860f0254081830722d147b644b88208efb1df442351eb84c60cec1744a7794ee47a609a89d0a3cf217c3bc51e586821cf407182170d72478e6bb87551afd47862568de58192379403d47838f06213a8efc425082147763868730912f226444b47a58f4a0322458cd910682359a42cc85910c222c2425c8a51095476e0bf83a2a3b338943a2873f0e821cf420d84370416076488580310236346c69f808d01de010c04f879711461fd41ac831d063e475e1748e12a3ab1cfc39e8c12a3a31cf48e851d38e7a2fa28e8c405173142c685883a0a39f090421b51cd86c21afc35951cb8d7e1ad28e4c68f198d471e15f82c11baa0bb471251c58a0a142427f87758eea38fa8e1c0970e7a0b9c172803101c242f28e0c24f05cd46fe105910aa37b17d482b434184260d028dcc0970e7e46e28ddc0970e7e00ec01e8d1b1a7e46e608d81e103ad43161a283370ed942de08090c499ff06140c08d2d221633fa453c8a9114e42da3d4c7a911461e2a8dbcd8b0cb6365a8dac6f70dde1cf48d9c6510d7946c618f83211bd946be28c85dca35b038c8d5c6d50d7146a628485052319469e07f916487b310641ec8414a32b01bc10c83c902e5448e0db8427020a0912157d12300d21e8c3ed80c90d420aba3efc8a10fbd342e8ca8d0b1a2546960c28078a3471cfc39e8e1721063852888c099067a1cf417282e905d6093c88851a188360d828cfd12721a1467644887d8a337358469b8ce7233306040ae519781ea03bc669519585e60bbc6e651938f8e4646448878ca2af01a48ab518f8cb637ea8c6cdfb210637da8c5c067019244a40b1516f8e7e153c2ac85e11c091db63b6916ea31303f4064476d8eda3a4400687430e821bdc37786cd0c9a39bc39e873f2106461e8bf9173a2c630b272dc44509ed2ca604682f30145268e07184188eeb1cfc39e90831cb51dc607c80f519bd1db671b876d01f21dc42138dc28ee31db48b78b2904aa3a4432d8069012638dc19287430e821cf420883b721a21f5c3b887e105aa0d441aa86cd18cd1db67488b290cb6268c8b78507012638dc192877503ea07e40ff876d05de370c691910b1b41443e39e8c630d1e31923b6c25500d20b543ef87e10eda1dc43f987d7221e0d6289dc3db08211dd6034832501921e743d0876d0eea1fcc3ec914d22e64342883d0b10e612ca689d8e21220e025417589a322de3a4428380931c6e1cf419e82e921fa00c412790f3230e2ca4888518783f207fc6c049a3934635ea8c2c7e1225e0d72685c2ed1a1506b602781aca2af00f403c50b3a1661cc24d1d1571345460e6fd86351cb1268e4d1916ea303228c3cb50cba1960d728b7c00d1c11268e4d1916f0e7e1cf48c090831cdd4606748917f8c6a39928bec3b721a145ee39f873d1b12365c31a90831b2945d607e8dfea2df3a448b7865b13461d0c3a0873f0e7a45d28bcd04d10c545de72d91471ce9439637190e510c545d634786cd196545be10c83412236268c7488e37064a003439f873d1bda362c03486351c2a420c8a391751c2e3874283820301921e743cf87a10eda1dc43ba87f310721f648b782a722e70edc208841b0d1e0d828b7c73d0e7e18d470a90831c2e141c8b7516980ae02da4d1c21906823a4471b8325001a1cfc39e91692106451c4d191571bda38746c58e170a1a08648a38e1d0406024c0349173019245d607e8e18a2e7024c034879f0f421dc43ba88390fb20aa48b7c01709a545b6048806904aa453416a916b8fae228c3f049a39d22003471b91690432268c8b5865b0e7e1cf437b86ef0c9a32b28b5c0910432451c39e873f21060d046cb8dfb1cd6080c12a850d22d644424d1c091228e1cf439f908306820c948b686c106aa268c6cb8dfb1cd6080c034914d0a1a4362893d1270fb1268e39f873d0cb6268c2838e75012245bc3ba87d9229a38228b7c7a10192080c6cc516da2da196c8b7517180d245328b7c7430e821b3439f873d196545b604891470e7a1cfc8418341064a365c6fd8e6b00d2453428682030fb21dd43d080c922d703f473451478a2a451a8b4ce91001a1d0c3a086f70dde19548b186cd1859459e3ce88a10f29)) (q (ReplayFast.packedGroup 6 0xe605f83bb1b22023c8eb80f302a207d406780d500ca46e472091e5007200ec01f80411a36375471d80b7060e0bac27592111c7e0c8427d90cc890b106c24291bf0f7d479605f8d91022a023c1108151043e061407981f501c6036c06a80650e7e1d0439e807b0f1222843b587ab0032057c21c854f09ce176471f85f1087a110471d8e3d097a12628ebc0e101aa1cf4127825523ad46e61108151017e087c72084ad096e46e471e85671c8946fe05f83b708220eec6c88115030a03cc0fa806504521f1c448878d0f5e44e40af854f1c8246e625180e301b612b42598e3d1c76110c24c5139830a43fe07990f980ca01fa683c7bd11461f1411447bf883612141db8411080a37ca242c18501e6054405f81f500ca1efc1558d89011e47fc3d587b1114221f43c487a3090a03246838dc91b9b00fc03c4d0781e6033c06a806500f200e401d8d0f060e02dc6f7830323611f6e01d809e890b1bec3778dd91c0a087491042ab830a03cc05f81f51b4e12146c682ab1b0a481c6838d8a8557061407980bf03ea038c07080650e7a09448759135065e217c6d187dd055512160fa8da7090a0614079806523fe1eac45087890fb6345c01d80789b4f0614079832121d51f6e032818503ea47fc3d8887d0fb61eac450878901e6038c070873d1b4e43ac03c832f000e00fc6e682ab855618bc35e4dcd9c46481c6f44da7830a07d40798d07864e43aa3dfc1590e8a088405f81ef090b01940c281f5090a47fc3d588a10f121ec443e87db030a03cc0fa80e301c2019439e90eb00f20c84193832f000e00fc41e82ab241a18bc35e8e22890b061407980bf03ea03848758321064e36349068d8a82b302fc0c281f500ca362404781150f7d02fe37d86ef0682085405f92212452082c10b834101c6038439e91eb02b226646d3848493331cfc37787410e7a1be404880931c2e468c84185590b0217bc4cc448582b247ac05f92290416085c10a834103ea01942428e131b5a03cc0c28dcd01921e846838891000a44e26e6d1eb01c6038437787410e7a1be41988e230d7a191c2f7858121f23852683d229041647ac6d6818501e634b2242d229041608541a081f500ca121487f91f1030a36cc6838329007603243ce88a10f2a027c1778dcca1ff121405f9229042a07d403290ff000a46ec0ae8329225946a603290c8a34b0ca418f8e24a1ff0564914820b042e08541a081f501c6038403286ef0e821cf437c84851a5a0324194832b1c9e1af432385ef0b0238f487cc559180134b603290fe9a0f341c8dc8d2c890b082c15dc0f304b703dc6de4159a3d648a41058217042a07d40328e471b7e3874079809106520564064879d11421f0c8f2841d058238ca0acc2170e7e1cf48d28e6b2106398427e8e74817f48a405f820b042e08540fa80e301c2036c06a80650e7e1cf41db825b1c0a391c6df91eb01e6061470e809106520afc6f0803f04a643e403c8789114220a43b591a51cd6420c2738e61006a10e422282bb0032394c3178159095212128d2c0e301c21cf428185071cc23a348a4c6470d79100632d8e6a84b748a405f820b042a07d407180e101aa019439f873d04b646fc6f98dab030a376473291491bda470c17482eb006a139c6fd80930802228c3cb809f1a1e48346f7841d06464332200c79f0f8a03242008226a29302fc7328dd92452082c6d58185042a37cc8df81f500ca024419490c89ccb00ec01e8d0f237234ca6ecc73f0e7a46a212dc0e301c21cf412d8da78a1a142486186bd0c8e399212dd22904160854032825b105222843c48da7007e37648a48db29bb3369c01f825b105222843c491eb2452082c0328dd91b5a452607991a49c430cc47114dd984b620b444887a1041607d4032807501220ca406480f30ee237361608dae9b4f096c41688910f42082c10a81f500ca0afc6e68dd51b4e024419480f30191375e20e836084b748a412d8e21057e038c06a806500ea1cfc39e8ddd2106139c6ec8439088a15646eb84809b9b47ac15f8dcc9c4348a40328215076e096c88991eb22923882889c0e301c2036c06a873f0e7a38fc84184e71c7a00d421c855922260aea8a4c0912452082c0fa832921f2370a12dd1eb24524754105821503ea024c12d865b1c2636b419882bf21f2373212dc3b724520194916825b0c5e45249178647057e3762917c2bf1bd1096e07180e101b61cf415d86bd04b637a2916c09323d648a4105821503ea038c070873d245e1af404991eb00ca18bc8a486471c7a36e49168e14a45f393c6e28e23245b0ca487c522b8952120a914c3411af5489e07080d50e7a4344153914fa29e36b2875c065226a217c3ee82a70026001c8755225a29e387289ac0650f221ecc89a52238a1a430a893d127055902fe05f8341042a1bec377829f24430f4490d521f8f1a224490ec7c70451486e39f8b90a43336ec8418db8a42721f440b51e583ea061411340bf817e082c10a834100ca1d143a08d591ace03cc1969219086e484420e89550682082c6ac82151ace107410b8d77242607d407080c90f3a22843f983610d7e479290cc341042e35dc90982151ace0cb41058d5901e607d40708065243203243ce88a10f2a486c681803b014143fe87f879ca4370d0410b8d77242608546b3832d0416356407981f500ca038490c80c90f3a) (ReplayFast.packedGroup 6 0xaac01c80e30e7a038435c800d0e821d1411084370eea43b48f5825b017e446c0fa8065223e431c73d511f817e00e48f5911b03ea019434a90cca1db0d4c39e8be901c61cf407086b9007247ac3448e2305da48ba3bac7410e8a088401c80e30e7a038415586b9001a10dc3ba8beb23d610748e38e128eeb00e48f580e30e7a038415586b9001a096c3a08745044210dc5f5841d1c9e43b428085070a161dd2876c0bf007247ac88d81f500ca432a71dd11f1cce140c7384dbf8f3a0322155c7410e861b5212dd1a50646384a01cce0921da038c070873d05561af43178039041a38ec05f806504b636746df808f01e6475c071873d01c21af439f86f70dde194473a908309f639aa8ebc1f501921e8444887d901c2035439e90d9229a489212dd0ed01c6038439e82ab0d7a18bc01c820d017e07d406a80650e7e096c6c080f3226e46fc1748035049e139c86c80931b2d46fe88d8d8b227f095486c51378e7e1cf42828509226d096e87680e301c21cf415586bd0c5e00e410681f500ca1cfc047913f237e096c86c85050a1248628dfc0e101aa1cf41278255237d44fe04790ed01c6038439e82ab0d7a18bc0fa80d500ca1cfc37b86ef01e619442399083227e093c009825505d2468c282916981921e7c45187bd039144fe86c84ff0a0a39a2876c0e30e7a038415586b90072086406a90ed065a0c841938e131a1e3892876c0e30e7a038415586b90072086406a8df306520c8c6f68def1a1f0dd417242ab8072086415582bb85760cbc1988df2857738341968e4e85573a4415d8e3b0e7e1cf41558e051a1e141c2858e53a27e39aa687cd0f1c3a095405f8d9d011e07d407180d500ca1cfc39e80c90f3e1e8445188910fc220b416b865b1cd6420c2738e610872111431a8de1a456394a687c0bf1b3a023c0fa80e301c2036c06a80650e7e1cf41748035049e09742738de11cd600fc28390d9019218bc31a879d1cc2228487642ab857600e410c91e51a1e45a415591f104321d548eb51f18a1a07d4032808f01921e7445087f3043243643aa80e101aa1cf47098e2505ca0bac347835ca2d300e410c80bf0eaa3642687c7410e8a00e410c820d23ca10dc28680bf03ea02448b48d891b2236046c68255083a343a8f2c50d057602fc0fa80e301aa019439f873d23ca47546c491f12236362c8db80c90cb6420c27387a122f6365421c84451122364c416922aa3e302fc0fa80e301c2036c06a80650e7a0ba49068035049e3414046803b019243643ce862f0c6a22846ca90ed8f1243b28f2c50d057607d4032808f019245a43ce88a10f2a00e410c8755011e038406a873d1c260b9490682eb0fb6346a8b4c2bb00721cf439f82190a1a07d4032808f01921e7c45187bd107245a4841879d114221043aa8e411c7a477e2568520a2d3023c28681f50eaa38fc887c65b221d0aee01c820d0575453e32d8c12807300e46bd50d9a1b20aa2887c4d721ab00540e24e3b8072086c6bd4dcd8eaa388a1afc73f0e7a141c285921880730d7c6e680391c95343e197806501ea03243ce87a1114222443f987d906c20aa435f86870c5e443a01cc0e1007246e486a8e3b06be02fc071873d21fa3604687914f06420c9c1978daf1b5a371486b83790d71453e07180e101aa019439e84251b5e03d48b48dc50d7a1ae431786bf06c21fdc44887d9055245348a751bf85d236b28b4c6850ed938ee01c80bf01c238ec8dc91691b2243f46c051b9842208746d9516981c200e471d90d50836343c72550ed8936128c03e488b914a222c3714d0f86be00e407180e10e7a43f420883b71a1e0c84193832f1b5e36b46e290d706ea1ae2687c065022a43b46dd8505011e07d468750ed83ea038c07080d50e7e1cf484184e71b7200d42ac82e902c636b43d8832721da434286ace4721fa36fa71dc35f1b9b054437d86ef07fe0eec9104d0f9b7a03dc06487a111221f6491347f99b3a08446c0435f8072054407086fb0dde36ac87e83d11be612141af4691880a2e3a242c40524350d7e01c8dab042238146ec80e121fa37cc05f8d89011e07d407180d500ca1cf42428e0d0d721afc3488ded05ca0bac3df83791bde03d4191835e8f7f1cfc5f046918e7e2f8407080391b5643f46f9832901c61cf42428e0d0d721afc1088e051bb208bc348842f1bdd1a4605f8d89011e07d406780d500ca03d41af82eb05de0bb468791691b91121601c8dab0422381407090fd05571d546f9403980721214704821d030a03cc03282ab0f7e37343e387c9112221f43c687af0fb21e8c3fc8079030a07d4032800502be153c0c280f301c6038406d806500fe128c348883d1c660c9c8a685590c5e127c7134691800e000c07981f501c60384032873d06420d8406482a90d7e1a4435c90d49b9b061407981f504551efe0c280f303ea48140ac42ab85560edc8ef415980ca373201cc485030a02fc01c81590f7e36420acc1f5007205640c280f3065a43aa0acc03902b11efe08a91f48073121401c87be9a0f46443fb47bf817e36240c280f303ea04540478d07038500e611080bf030a03cc0fa80e301c2036c03287450e820eec6c891d7011e045401c81ef237e089c21b87c70f924834448887d1c261dcc3c687af0f460c9c0af80c90a9e1efc03d8019094611dc21c84991c791efe01f82c51ba9))) (q (q (ReplayFast.packedGroup 6 0x38246dc8e4a9c131cfc39e84ff09f6394a6dccdb91c120aec047820100ca03243cf88a30f7a080404781c69c131cfc39e91b306721af4841862f21aa3824100808f00ca0cb4064879f114620e42698e6ea38f0194064879d11421e2403e800721b1435686a8e08a2971cf404c82e506f70dec07350d5802e08040478065065a43626dcc1c1011e019439f873d01b2039427c8db91c8e38f410190830a2e38fc15d8e9101921e743cf88a111461e5441c84d3001243548a58e12a1ab1cf4906921705c936e627c81c1011e019439f873d04024a5c15d80c90f3e228c41c929921064a6c86a92851b72471a942c74309a64a148d150d58382019494b84f9011e080415d80c90f3e228c3de90d4a5371e7c45187bd0402023c86a929aa53f381494ec7551c194a6e3cf88a3107213e404784d321814a6673087551ccd4a5e10084f9011e144c28b8e591bee0cb494ac0c90f3e228c941c7bd1072475e86a84d29a3b385490682e51a3a0bac05141c1811e019439f86f70dde1cf423984fd095a4a0c8d982bb0caa07047238df31d22080c31a80c9195a1e748a4c6890ee90706239928323660aec25684fd011e070401c80650e7e1cf410080c90f3e1e8445188910f7a20b4243854f252604248eb809b09ce00a401980e7066645240d18174a3af1e84448882d0f3e228c41c847309fa023c8eb922b252a134c8c1529589fa475c3cf88a31072023c2698e70a3af11048eb52938e824a462f7928f8e7e3032243c4730902121c21c844124ce460c7385283a506392a946c82b2517228c41c84d2a50712b427e808f00ca080494182bb251303243ce88a124c54a1e032879f0f42228c44887bd105a49f424052838a26080427e808f00ca1d0c94180c906520cb46f69285a41a13ca941c4ad09fa11cc01c806500ea1cfc3cf87a1114622443de882d24fa12042a7928124fe13345f852819d1215646bd527f81be49fc0d58174a4ff0804047810d039149f6100808f21a949ee01c9232a4f30d1401c911ca4670cdc91952779c7a451c2b38d671c8a04540ff818924eb0324894815ea4e71d043a1873d23570d148d552718e7e00e4937c7430e7a46cc19c80732106490c936c09509e5495e3a087430e7a495a935c47323694926064879d0f4222844488789105a49242405269895a13f40329269063a0d1419f8e131be609549358481087211049338e3ea4d71cf4414882f1142217c42087dd0a4e0aa435f862f0d650f3e1e78418a4d313f439e86b90d7a1afc834c62f20d1499e39f873d24cb026c2735069890e41a4293526390821482930c7a1112220b43ce88a1108212b49148635249a37ba92fc325065e37ba421c03b01421e5c451884323bd49761dd865b1731496e038833501cd46ce37b86ef0e7a46ca92cc7410e861cf428090c124af0d0c8d54e51895e12a47284e5f9cbe12dc290435f86860d7a92ac7410e861cf48d552538e7e00e492885e10a9e019473392530ace04540af81891d0945de8bb8d70a3eb01948fa52539cce451c6bf52378402023c91b52518a2a1464733524f895a39a2926c6c10a45492e0329249801201f289fd183227d46ce19c91b2a48f146473d4e018072019439f8df7228e14546af85e1022a153c2b3815f03123802922c4410132019406487a1112220b401c873f0e7a18d4244854f0bc20394174824f21b1490e39f87410a2a17842ee80e70ace04242f852418662023c100806501921e84448882d00721cfc70b8ded248638548a3851524823582921c63524523862920c5e1022a0eec2a7918aa47f062491ec3bb21d548ee191832d1bdd48e63a087430e7a0cfc8d5515180ca1cf46fb8e1501320cfc8a85237822a0eec8c552358c6a30aa906c333241948ce2128414a463111408184f6a45f0194868522da3221f8a914c4fb00ca1104914522b80ca48a625684828fab43443ea877b2433228431787f324321ad2913c0f501d6345a912c48100f648862a7817d02e9486635f8360a1c3438406451ff81321cf419f82e9006a1cfc28984e6a3eb18bc86c50c3819200fc86151f19d1a15646bf51e59c2637366e68e1ca3c739ec3aa8e74a3af39c48e3c7551cd52ffe2ac8bfe807300e48e2c0f71cf1443e8878d6e88031d5420051b98f4e0322727cdb71c9d430639f873d2181393e709832b1c9d452688d81c9022a478a88fc0e3019e035439f87430e7a02dc011805909ce13ba889c0c921871e74450878900f93886256818100f502fe0c0815e807300e416080be9bc347548db8da29b73196c26b4db7865238823bac8a11082148a1afc73d229102fe71b80e301c21d043a1873d235600e48f5800d04b61dd405f911b03ea01941af8da31b8a08341088d7f1d1a0454861916886bf019405f80390eea00348f5825b2226446c0fa91d52372196c1af80c90f422244416835f01c60354032873f0e7a1d5434b8de1042236ec84184e71b7210e42228483095236da6f0c0e301aa019439f873d1cd6420c2738e61087211146f0435f8e7e1cf41af850d223d46e66d682110eaa387288fc50b0422394a889d1eb223607d48dc8db31b22393c7098e47041a47146b380c9022a1e7c4518839229607d48e280c90f422244416873f0e7a38fc8899083076e38f4876c55923151dd601c80e301c21cf415586b9001a1dd420e8e4a8eeb) (ReplayFast.packedGroup 6 0x49cc01c834508320edc04780650a32145c6fb8e610642080c88880c9233e385203fce270a2e49ca00ac0050382023c032807f002a47ac92b825b0a32144c28b910f252a396200ac00500fe00e439f80c3002a08040ff910f1c7a121e89e8d66802b001403f808f00ca00546f983210192071e3cf88a30f7a071a00ac1c10e821d0c36a808f00ca001403f832301921e7c45188390f7a030c39f873d0d66072400a801323ea134c8c640c3811e019439e80d901ca146428b910f1bee38f419680c90f3a1e8445088910fe61f64061862f0d6a1afc865836105d6121417283b721a23852061cdf700ca45348a8407f8382023c3a087430e7a389471382010a2e48e41af8e111bde48ec12a91f5001b1b54359400583821cfc37b86ef0e821d0c39e8473000a1b4403f800d1d22195470d883d1bde18d43448cac80ff07043a08743000a1b4406184ad0072019439f83cf00fe443c74885e10d82386c2a7906880ff001403f91eb1c9e07043a087430da21f541e7407f83821d043a180050da2030c239808f00ca1bdc37782bb0caa01fc06482011d22386c712407f88e61bbc37b865505761d043a186d1095a00e439f879d0f4222844488789105a1f64243854f0bc2372470d91f100de01fa70dc6c1107901fe2a7803900ca38348f8807d00fe001c0be82a7076e05e26e4ce25033f38e43aa8e32800b030c0e087410e861cf48d581c10186495c01c873f000a080488785e10a9e49a2002c4ad0382023c032819f234a00120cfc1c1033e372491d83211be53726256808f00ca0016064879f11461ef43ce88a10f1200120cfc1c11c4a38448ff833f1cbd030e0e0873f0e821d0c39e80c323d6067c00686d1079e3724100910f1d22384c28886c11bab38fc32d8cb29b93070406191eb033e00343a087430da20f3c72787d5895a023c03280c90f3a2284420924d1d210f3e39f873d1c72304c3448c14833f030c07280390a32067c88783cf2241067e06180e5007244540cf478d9c6615646b1419f8a26039425681c1011e019439e92330a26030c8f581c1011e01947098e111c2e0c8c2209216818712b423981c10dee1bbc3a0874301861b4432a819f0f1a0804748883d0d821f54712483d8e7e1cf46598697195d1f560328def218618d43bd478d8382030c3b681c10186067c0478065019211cc37786f70caa1d043a186d1095a1f543c68e051c1a1444930918322e51f560e0819f0f1a4a746f9478d811e471c31a8e90833f497c74840c381ca12b40e0803900ca1cf428c819f0186080c8878e051c66105420c841b076e1e343ea8e1c8f1b039406c873d05d20b9412782eb2101067e28c80e50382023c01c80651baa10641db819f1c0a38cc19080c9233e450a0cfc1c1033e0b3c3c691b1064e37ba3c6c19f007203946ea8419076e144c047806501921e8444887d90f1a48bc6fd478d811e154603280c90f422244416879d11422104256873d245218bc915419f81ca00e46ea84150836144c06c84ad0382023c032873d1c360ba41728031049e09741759143033e0c846fd8dc9007e01f43c4878d1142224441487f724520d8c31791ca833f039406f81c1011e00e40328e29107a110401f807d0f122284414876b090200642a785590aa204446b18e311a76067c0ba51438e7a039406c84ad0072105420d8e1b05ca0bac03280c90f4222443ec90cd218700e40728419076e03648a18dee9c37019439e8e111bda0c8406491c724321e726eac5191d12144c07280d9095a070404780650e7a490470d82e904ba397c6f98e251baa0c848614e5f8382023c03287410e861cf491d80c91cbe18bc925c6d50d69490628980e5095a070404780650e7a48ce8d280c90f3a397c450862f108248ae35a86bf0a45386e0e0808f007201947088e13064603243cf92871146153c2ac85510f7a358493f8e1aa443146473a521781924a2c3cf51f38e7e1cf47308e1d1d1a420c8a78e6aa3bf025404d84f2a293118c2645127a3e608aa002c1c9000a01f2887c2010406391a0e0c2c10381397e3d08891105a1e7c45187bd245248ac93e8e3e838300e491981c09c03449c0644d1d864e43420e0ce790382347427c84fd0a0213ec93890c09a3b34746f981c1011e00e4032873f1c021784938854f05763a4493b873f0dee1bbc39e8473095a121c31a8655105245246564e01811e145428c85111c7a3a4471f863508824a349144db9914620e268ec1c10072347427c84fd0a0213ec6dc90c09a3b08040e0808f0072019439f87410e7a34742f085dd0a9e36e415d80c90f3e1e8445188910f7a20e441687af090e397c9298e0100e6420c8a38567246e443c2f892410212435604c833301cd397e39f80390bc2153c6dc808f0402019406487a1112220b4243879d114221046fb92371ad615a472f448780ca12b42434db98e7e49ba68ec2010382023c03285150a320aec064879d1142210468e91df1bed3476047820100ca03243cf88a310721e7445087950a22145407280d90e7a36e425692511cb21354269865b001234726dcc08f04020194064879f114620e43ce88a10f121bbc28c86f70a2a195428880df1b72396492584d29b73023c100806501921e84448882d0f3e228c3de879d11421e2401c873f039230440868015000a045431a848100f648846bf41c18382)) (q (ReplayFast.packedGroup 6 0x371450184ad249e196c70c4dc5807207541a080651afe38346e283bb21ed394e2398e3b000a01946d18d891b2e445431a8441240e12246c2882f04a2217c3ee82a888032ffc70a800500721cfc39e84010136139c01990bd1ca510065ff8473057638548ea80391c76395c83483331b9a024420091438e7e025c01c81d9021a0d040028dd51afe47c470683bb231644f607980eb222141a63a2873f20d144560028de09c2b385488a912581ca036400291d500721cfc39e92470a22366473481d90cb600c41748e18a22b2ffc8f18e158582385272fc65b1cdd38560028e5f1c2a37545ff82bb2229385607280df01b2475401c92512486144470a865b1cb1445607b84f901ca036401c80650e7e1cf488a834103b200c4086811b05d2389c2689083234637dc6b58d4101220eec0c091249c4f13e48ea80651c4e024406487a111221ebc894865b1bf635bc8908d42a25301946bf8d5322423832713c4f901ca036403280751c4e37b46b0809307760324894919aa22b03dc27c80e501b200148ea80650e7e1cf46ca8da3210646dc6cb9207241a0b940498d851a0a0bac064803f22ce028a418c4ad01ee13e407280d900ca20c47138d6f1a86024401e81811bc9397e5ff8e5f05820abe072873d01b21cfc01c81d900620ba408d810d0682475488a8511055e42061028d7f1ade0f3e32d8d60855f36dc07b84f923aa01941579081012203243d088910f5e0f3c03286351afe354c890c3bb23310abe07b84f901ca036403288311ce237ec7138d6f055e350a88ac0e50e7a036439f803903b200c41748db7095a03dc27c800500ca37548f28091251144466e2910b1a490abe04882550776060415750819c4618d46f64e5f800a47546d18e5f23d6420272fc0051b460cc425680f709f247546c486351cbe42068db85111c11397e0028065241a45746824e57800a394e6d18e098eaa36725ffc00500721d1439f8339238a2ffc6c88e41012e440c0ec80250236395c00288b11b221cfc04b803903b2046c69f81812376019427c85130a32145c71f8e471c7a11047294bff8672001401c87450e7e2ffc8408bff067200e474291111cbe46cc88a80732486382272fc73d0672397c35c51158e7a0ce45ff86b90d7a18bc8e280050072019437d86ef236601cc921914b06de375424283d10682362419691bea2231cf419c86b908e6397c8d94e858e86477a72fc0390702496a5ffc0050e7e1bbc37c85190a2e3a1472f8d9924420d046b8858117fd3a1600285191baa145c27c80d9238a0ce40328e1501220ca4064879d11421e247424e5f8582397a867c559017d397e00285191baa144c27c80d9238a0ce401c873f219e37ec7138d971cd60cb40488e5ea19f001428c8dd509f2036419c80390e7e1cf4861834103b200c417490cf065243b61968deca19f110404984ad238a019406487a1112220b49408480a18700146d050819b3241a604b910303b2009408d8e579cae039a3bac0c90eea1e72744c559017e351a742c0050072019439f8d95068207646b5811b1a82399e01e8e61830201e272fc34103b235bc08683bb21d9395e081810903e5394e256855900f638ce2408e318f821e2270dc00500721cfc39e8d911c26025c70d4e15800a00e439f873d1b2a386c70a4e27800a00e439f873d1b2e385c70dd14503b1375610282091aee0d046ce455181261542418c065012620c49144dc98eaa3a22002d1c5000932b63288c108f7f10745f04485890a1efa41cc41d0f7d1f5639f873d1ca5121e27c9238879f463c70641c185ce0bac865407f80ca03243d088910fb21e7445087f30e7a43448fa84052399001673c81c10e821d0c00284f909fa140427d90c124b249cc36a84fd09f6382401c873f0df61bbc39e807f2106451c71f8dfb07a235bc061c3bb172101fe27d84fd0a02430439e84f90d661bdc3778650802b1cfc39e90ce800b070400a876d03821d043a180150da21cfc03f8dc9002a030c8f58e4f011e019400281c10e821d0c368807f1baa0804064879f114620e43de83ce81871f5403f81c10e821d0c00a86d1000a00e439f80c3195a08040ff8487221d32b600a82bb00fe07043a087430da2001404780650e7a32b47488df31baa1b0470d80990c5e432c86c82eb238132b600a807f03821d043a186d10e7e372400a82bb011e0194064879d11421e2400281c10e821d0c368807f018601cc3ea90c11c1a32b403e84a3096e12cc7428e57088612642a7856d246e35fa656c08f00ca03243cf88a31072002426947d580fe07043a08743002a1b440028cad23d6393c6ea82010fa9375639f873d1d2238f470986c1210637523eac08f00ca03243cf88a310721ef48f581c10e821d0c00a86d1000a389c28a87d49c4f1cfc7338dc98d823052656c07f03821d043a180150da200140618515221e1cf439f8005002a07043a087430da201fc06190830576039406c808f00ca32b47488e3f0d8232cc865865b05d60b947094cad800a00540e087410e861b44061851501ca036439e8cad05d20b9412782eb253e023c03280c90f4222443ec90cd054e0edc2424cad811e0194064879f114620e43de8015000a1f568f98755079f475c86040c38dee1bbc73386551c3501fe0e087410e86005436883ce802b001401c8015068a10641e381c100fe) (q (ReplayFast.packedGroup 6 0x7068e180930e7e025c01c81d902360434418834100ca03243ce87a1114222443c487af225207040ea8e651abe398469941d58126019406487a111221f643ce88a10fe61e5417591d506ba1a1c86c82ad000e09441dd80a31ab60c0c68141c180ca358c69d91211bdd058e39f80970072076408d810d068236b472940bf800a00e46d191151b1a365c6ca8d890126141c05f82051baa451c6aa40bf81ea026400291d500ca1cf406487a111221f6405f8d55077638041538687049e070205fc0050072451c704407f801a10048ea807f23d644541a08831017a420488a873f012e00e40ec811b068236dc2398e3b00ca02fc0b18e171ade350c048803d030203243ce88a10f12493c03d41638e7e025c01c81d9021a0d046db847323aa019437786f901260f3c06487a111221ebc0b185e10bba153c2be85e503aa057a0b1cdb700ca024c064879d11421f0c3c491d506820f3c39f80970072076408d91251a8e210c32d8cff2222107411340bfa22a1cfc04b803903b2046c086834108e638ec8ea806502c6024c06487a111221ebc1e784890cb647c405f8d528913019469b90cf1c390f3e1e78d7e82c7019470b8d6f1a8639ac04881810ab249d205ece291c22196c71c407f88e6003400290c3068201fc6ea8e15055e449203fc401001a0aec861873f012e00e40ec811b021a00c43778341106211cc71d86f900fe02f42f085dd0afa17942cc859d03aa280c256924f1cf637fc04992451b5902f600682bb0802430c04b834110621cfc01c81d90062043408d807f08e638ec032855101921e8444887af1bca003420082bb21860d042a8873f012e00e40ec810d106211cc71d80bd02c6470c17584888aa31be437784730b021bdc32a80931ce235bc73591830ab22672244c4730dde1bdc32a80652286432c31a916282c738a49088d630f1a024c8c540bda186025c1a088310e7e00e40ec8031021a046c03f84731c7601942a88dcd1b8a024489f407f8e7a03941748e26801b100424492571cb21224200800500721cfc03f80970682076408d9255067e003405e8205041207ec6ea8e151ac634a46b08d590bc2159c01e910b1aea340c8bb91f905de12dc901400d8802122472c807f012e0d0401c88310e7e076408d9255067e043491d80651a9617842a7800d1bda357c6998dfb012206040af87ab0f62228443e87890f462ffc064400d891210043a087430e7a0034244873f0072352c2f0854f0802396403f8097068220c40ec811b24aa0cfc086923b00ca18bc2ba914d012209543ee91f510be1e443d98bff1ade0eec0b14bff89f62ffa6a5c4010912396403f8097068200e4418873f03b2046c92a833f247601946a58ded1cca357c6998e05012206046ec90c89a9710042448e5900fe025c1a0803910621cfc0ec811b24aa0cfc91d85751ad6352c7104d6b8e7a0aac3594d4b84aa0244032862f23ea453428287dd1aee352c42f83bb030244d26a0cd6b1c3235022bacd371c32358203fd23b000a00e439f8d8d1b2e36546c480f500fe17842ba85671aaa366c102923e80ff001491c8d8b04aa024c6c680f51baa367489b807e9cb312242009257091211cc86183411c2a1004418873f012e00e40ec811b247649ac19f85511c8337ec710cd6f1a8638661dd818121d5385600280390e7e1bbc37c820503f637546ac85e10bba17942be4831807203cc07a9141244d15462208503012648ec39f80970072076408d810d06820194064879d0f3e1e8445088a311221e243b787af0fb215444188de59abe34cc8b780be90631cfc04b803903b2046c086834100ca095400c803d1a520eec86845518e7e025c01c81d902360d0469b8d610aa237b2244c401000a00e4032873f0e7a036407284f90a32145c8e28dd509120d040ec803102360ba412d88311cb235ac6a08093007a060486448318802039439e80d90e7e00e424481d900620ba412d811b0682001428c8dd51bca18bc418425ba34a096c7084831906239e26f2c7410e861cf49254d47a38a019469b8d611c3200f47104bffa38a37fc6b88d470aa306048ab4489800a14646ea91c50a2e13e40728d8d1b2e36646ca83230aa1100600291d50072019439f873d17fe10046c888b11d22025c0ec91bb0066046c69f818109120244195865b1c7e420c2738e3d09f214448e28e411c8e12b41038de48913100470d83331c2510065ff80390e7e1d0c39e8e15080247ac19a9069222a026c273923124b5100670a800500721cfc39e84010912026c84184e71b2a00cc0ec448988022ffc15d8e1523aa00e439f8489012e0d040ec9069021a046c1998e531cbe0d0470b8d61040a36b2729c0651afe388c70682050776438c8944dad8e7e025c01c81d9023604341a091d500ca024c283865b1bda34dc6b08181077605743d8887d0f46032407980eb1b5a442c6894dc5800a375439f80970072076408d810d068201947118e8d2252024491187b110fa1e8c89e80c88913001401c873d1b2a4454039809906660b941b980e688032ffc15d8e15000a00e4032873f0e7a10042f0854f1b8a134404d84e7006a00cc21c90bd1b4636248bd850b091220bc42f87dd23ee0014032914d1b15371670a873f007210042f0854f0bba11cc5ff82bb23aa1bbc37c8e53068241a42be83330b3a16642f291c503aa) (ReplayFast.packedGroup 6 0x10dc39f8be1083a370a05fc0150e8a1cfc3a180bf034a070c28c85dd0146071e0e381d4834b069400a8def0e8a1cfc3a084370f7e36aa0d2c015017e1cfc0d281c30a32177405181c903a9096e27d918883ab0134082806d0dee1bbc3a087430e7a459411d84ef011612fc36a86510d6507263a28743038f0b2418941c3814601343a0874309de09342f4928e834b005405f806d24761cfc3a080a301fe01340d285190bba17842f8859d0b32022a0d2c0690402023c0e381a51c5a36f473a80f92429069627d80c901fa03ec6d740bfa4760804047800519ca33cc6738ce900d203f427d825501921e7c3d188a310fa1ef43f0881705a60bac1778cd3017e42dc66b80c58222070a05fc201000a1cfc3a08cdf2526107428c85dd0bc210342f883bb0ad2336a00ac73d002a035407081f5017e36446cb8d89012601a419680c51bc2368c903920d05ca141c6c28d0505d6011403f80ed0eaa1fe2062cd89065a01a46cb809303ea038c07080d50e7a1af46cc862f09f6069490682e91a0a093c06241a59b2e366427d80e101c61cf435e862f236636240028cdd03ea033c06d80d50df61bdc37c81d501e203ec6828d81009a069410681c883ab0cb403491be817f02fc00641c9845a079404582c70256122c1358036834b038c39e80e106521ae2062c0f121b102fe0d280c50392075437d86ef07a20b2c05f41c9802a086c0e481d59cde0054071873d01c21ae406a8d0f0df61bbc0ea83d1002a023c0fa80bb04b6084415d8d5f1bfe36ac033811509f603ec8b4432986ea447a15dc00524360eec1658cda855f169c2f8425b8df61bbc0ea83d1002a087c051848501c61cf407086b9045e0de488f41d5802a086c1069292817f001405f8ce683930b2c0028cfd0eaa33da00ac015018b4834051c74309e501fe90580a2802b1bdc377873d00fe00546f0820103fe443c71f8df31c263a446b391470cb6195491a8e3c802b03146c882051baa00546aa40c5840207fc8878d67002b451c00a40c394fa101454640bf800a1cf46728cdb24ba33f203fc07f05961bec37783d1000a1cfc6728cdb018633b203fc0bf00fe03120cfc36b01cd058e1b680e6818b0b2c002873f0e7a33c48a78cfc80ff01bc19c80c50212058c002807f0a3200140d2819f059633da0d2c005059633c20cfc0c5017e02ec88d819f11461f5c42d82cb0349070632886b4834b145c8a9851909f201bc002873f0e82339460685c90bd2153c0d2917d02f1067e27c928282c73a1407340c5818a46cc3a091472521031628c9292817f00141658ce6817702ec19483271be502ee8768e1280ff0b2c66e403985a6004c0e4400d800a0b2c6764005801a00143b692790009005628c91b2801b49ec002c0050072019439f873d080200346c88e251162025c1a081d9106200c4019810d0236005471f908309ce38f407284f90a26144470d82e91c9e3a447238091040e0abc0644015800a00344588d910e7e025c01c81d9023634fc0c08401106246ec8ea8093002a37cc8f58e1304b6196c748807f2352081c723851924ad01fe27c850306be38f200ac093000a00344588d910e7e025c01c81d9023634fc0c08401106246ec8ab878b11461e5c00a81f91b66442c0508d1a802b10040068e25000a22c46c8873f012e00e40ec811b1a7e060441891570f1222843d5879d0642024c08680650192057c27c85050a9e1784723400d8802001401c80650e7e1cf40069083002a01c48f5825b00fe02fc05d80c51baa14442f092671c2a153c21c8445068215a46c68d951b4639442408d991052419c0ea40bf8e7a1cfc841809b09a2001401c80bf218236540ec803309ce14443aa87d4817f1cf439f809b007201940b180bf03b220c4019810d0236139c27c8511033e070415780c9012202346b08e1d1a26442c4cc42af80ca1e743d088a1112221043d781d51ae23a2473a41d5895a49320e0c0651c4635fc6a98e7b012200f40c091e0817f001401c80650e7e36346aa911b1b4603d428580c90f42224441680bf24ce10e42228d93095212042a785590bc236720b1c005007201941a08d8d2236368c07a850b01921e743d088a111221e2441680bf24ce00cc21c84451b260104254922480ff144c92b40158e7a1cfc0069083000a00e40328015017603146ea85110bc2499c70a854f087211141a085691b26365472880411c6601f200ac40124761cf439f800d2106026c2688005007201fc00a8d951bee03d41a081d90236350203fc401001a01fc39e873f013600e40b181d90066139c157851123c5058e91d807f09a200140328da31b1a36248bd850b01ea02fc93384451b2612a48e3877b001e0aa205fc5111cad01fe00280390a26499c01990bd1b4100368ea800d017e47ac88a83412102003405f91eb222a1cfc04b803903b2046c2008831068247546db807f00ca058c8608d6f1a86385c01e8181012234b434e80c882c7003405f91eb222a1cfc04b803903b2046c2008831068236dc032809302c607540644163a3aa47ac1e780650f3a22843c481630cb6399c69b41638f3a22843c480651cce354a05fc07f001a100401c8743057602fc1a08163040a07ec6ac910b09e5058e200800d00fe0aec05f873f012e00e40ec811b10620d04720800d0576100403f80bf02c607040eac5071d21))))) (q (q (q (ReplayFast.packedGroup 6 0x23405242d581220b520e2c08f0389120e0358482813f023404f448180d61202156c0690559057e033815e82c3019c0b0415d80ce0572269c09309a5135604984d48143023405042d781220b5a26bc09309ad0ca63828328905322644464827913221ba412c89910ad206e44c8832901f226440747b791321eda40cc89910cd1fae45287ea8ee722443b947d191221f4240bc8a11b7d1dae450876a902b228441b4809904e20923fec82710111fc641387f08ff3218442747f3910e21e23f7c88710e11f8644388348fbb221c434477991521de23ecc8a910e51f56454886c8fa7206c42347cf90be1f4a3e4c87d10b91efe43e87c88727228c1c9476f91461dba3dec8a30f9d1b8e44786e28ef3222437143938ffa0e4a00cc77900311dce3b980188edf1dbc00c476b8ed60062250c0f300ca12823ddc0691a391ece08a806722191ec68e891d28f5f083c89147aba18a44723d3c09921111e8e04c908c8603026418046278e0e189a1dac709076919a639e866885d3026417442e181320b82171c09905c50b9604c82e48f43026482c42e781320b9a2dec73f0b7919b639e866c8b7f1cfc2df45c18e7e17022ddc73f0b75126e039849a82e701bc0b9417980de05e20bdc06f02f5022e036808a816f025405b417780de05da0bac06f02e9189638386248c5b1c1c31646298e0e18a2315c7070c5519ae39e866a8cdf1cf433746678e7a199a0e9c09703a5075e04b81d6893b01cc24e449f80e6127a24cc0730931070604c81c08f3f1c84854479d889641da126c05304991e6e03890448f2f001467b478d800a33d23b6c00519e11d060028cee8e77001467446e7800a33922bac00519b515460028cdc8a0f001467644e78cfe1d4a244c06f041a1222250d20500f112260d1817283330834037819921e1121e309803688732014200c8870fdd0f3e07a915686bf1d8c36a41a180de08340d0817286830fdc34183128653167c391873a85a744bc3f042bb8d0613ba155c07309410aa62ee85df0a6a170212dc85f103107663ec88911029032640d883e817722843dd4015834a00541a08005017633c471f8e291ade0b0c164923b00ce37ec6ee83bb04a20a9c3ee885f0f360324105910b1a3e072604680ef05e6011404f40c9802a069405d800519e20b0c6fd8e3f068235bc1dd86fb0dde0f4471487450e8210dc6dd841d171502ee1a080970e8a1b9c39f86fb0dde1d0c0e4806d05860b241e880c904b6082c8858105036e440c0ec831b03b6007c8e183b5011602ec6bd82a91a160aac20d824123b2024c39f82050576433427c85050bba38141dd8af0857703bc69142ab8dce1bbc3a0824b07de169439d42a9817603240498def1a76345c6e88e112422011c1788251054e1f7442f879b0149096e72587410e8a10dc1a086fb0dde0f4424241d58032479c3ee41c9800a1d143a08ced19d2072421b883919bd0726049820b2206076c8858341000a33a466d919719a6335c1918067040a010c0e4809f0f2e228c3cf825b19e5072600282eb05de470c67341c18e7a47da0d2c2cb0145032603380691abd030610680e6817f110c2384015802a0b0c05140bd892215f2051c00519f500e604c905a802b3684725808f002a0014100923b007206940ea8211014633c46fd8e291ce239a4034850101fa1b04064879d11421fcc42080bd036e0414036824522c20aaa05ed1a11c51028e00a8039034a075410881c11d2238dc28387410e861b4491d8201011e00140518ce522ea37fc0368105036e1b0412291610116128c293884710361e9c4b9825a8147023c1008015247600e40d281d50e821d0c36881c104223a4428380bd1c6e0aa43a286e70df61bdc37780a3020a06dc16482450496193459a85e50e7602fc0f283b507de0f448a39186817f01a404c8201011e1d1439f87430e7a02fc18d80e505ce03042f0824f06a2153c86c9237039245fa051c0690a0e001437d86ef223233cc06486c10f42224441680a302020aec1e88cdb07762e6a15dc00519e601a42838211228e068c677824b088218d424185e5095633d2154c6f70dde193459a8c64817b005401c80bd0e821d0c3688e910dee1bbc15442ab8116128c29341c18e821d0c368923b0402023c37b86ef038238dc154c64d166a20f20e4d1471af5071e28a86548383106c39f8211000a33f471c8e0d1cf6041416484fb01fa37a40e481c71a4a0bac17691651c4609040e085dc83ab00e46e48e90839337a407782f3038f383403490cc838301a404c873d01ca491c17282eb218d031603482a8817f02643a287430e7a441417240bd8e7e1cf405e8c12807300543a287430e7a00e404c833f05ca0ba4013825d063602fc08080c50e86005439e8039067e1d048d640c581ce145c37b86ef0e821d0c39e86d5038102fe00a873d00720cfc05f80e305561ae205fc7430e8a1cf404c833f05ca0ba412e831b004e0bac91d8201011e001424392930a32039c07f8ce9000a339466f877100d2107486640398e7a00e407180e10d7200541554039802a00143a2873f0e8602fc6788e170392028c01c8519038e177201ccdfb00d238a491d8201011e39ac01c88a30f3e39a407e84ff019100e604787bd0fc200e417590b7018a350a0e4ce290e8a1d0421b88391b75070e3d180c8834b005471b87410e8a) (ReplayFast.packedGroup 6 0x37fc2c051258ea21d248e751238cba436c3ab43018c0e2cd41808666a243138427a511f8c0a189288ec72b0aed44661c188191bb337641d151158e92444626d84f2a21f1a246fdc5f71bf61972886c6870bfa1972885c3fb0d0602d418b446588ca11b401b5105880a108266ec09b01323372881c5f70c3a37966f2886aa1ef025404c8681052e0c62424c8492126157a458c09b012a00bc00e88b109e143c606c80d701360264378872121a143b604d80970b7d43ae1938816a1c7026c04a90e18cea13ca86cc37f0da94346336866f0ce21aea867c2930c4d43362d0857aa18f165409a90b4a18b19ec8ef50c38c3a43063ee8804a13722543985095812a025c0f848e587ea025404b88e4817b1c9c05e4e3d81b2035404d809720d2177c2df48ed9c7a23b2846cf1505e23f12844c5f70c39239612081ee917f22fc09a88e4a1031c7c84d4e3d87ea0254015801d012e0fa41f08e3ca0fb1ff4428507787ee0a2c18c506fa12a22b21f8c70907e141a604d809720cf14d42e0505b8e1242ba82cc095012e08ec0f75045812a025c0d1819d03d53a4604a809703dd259e01580d502e6067401580d502e623b404a809703d608ec4b34e8d905222b236bc6d70dba1572133c26704d21c0a744c091063e1e92742c06904a21daa73dce0524c914160498505102d39e6196820922b539d6128827a9ce31c543ac4e6f821239ae10780e689d313a43a94e69821208440734e678a2e127a732c33305fa398612e82e080a3014404548a7914e224a72fd0411fce18d48184e5b8c42396682a87309caf14dc2b9844f0e050f1603783c49ca717dc30f4e519ace197a727c6c51c8f1e0444d4e419aea4122712c7231c4938fe2fa85fd17990f16039857e877b0ef436d83c490f31b0432d88789c7b05340f84e258b36389270ec0451c3938ee01d80a09c73480404f4e378cfe1892719c6750cd1103e19b840e9c5b049c8274e298ede1e2a713c06724e938963b090989c47034c06886b885a70c7c1ac82d323f5388618f825305da0b5270ec2f3013e44c41ae4e1b842604840bd4e198ace385e28a849e9bff143c6ff4e1583f244b40b04e13816a07ca708c3370831383628c90649c1317d430e48638faa218a702c5350b79053e08d81d28297053c00f814a9c031a243ac4301867e0c026ffc44b093537ee30d881910ed37de3af87529be70e946f7c6df0c3d37b633c86d49bd3426437886269bcb1ff41d04de189c234ca6eec89523b9376636f861a9baf115c8434dd5811a02446b74dd1852e0ed26ddc70d0c0e13842dd8dbb0ccd373639585809b931d941bf86cc9b8b1d9c2f44dc3821217a410890709b7f1d8c3a94dbd8ec617c26ddc6850b861d5a6dbc389080a0f021f8c3f10ea536ce27085c09b5f08ec2f546618d1219826d6c0ad09e536ae30386669b4f13842dd4da18c1600da6cec7510e961b2a6cdc089099d366623484f69b270cf420a44e78e0e139a6c8c7650ea5363614583b49b0b115c30d4d818c16182401b437b81260244330436986d20dea6bfcd710bdd35de38887331aeb47b42104d71847e08c40734d6f86a60bda6b5c0930122358a6b3c89710ed358e2fb8662905f01a4417915921be456c00780c49ac3025408080e69abf1d442774d5b888612f424c4d599cb649926aac4831c6201f26a9c60d0ccd352e3d2825b0819351e2ea85350b75350e109812103a5350634184f49a7f183435c4d3b8b4e17aa69bc20507760572699c5350b9616ea0edc11b0416076c0e94b358ce62cd2696c1d3220204a42dd487985da094c43c4d298f1201f2692c84f0fad08060478069065a080487042818fa20a043b94d23816a07ba68ec03f00f9267635d899d0d71121e30a84869a3718f432187029a170c2c6854d17866e0e12687c20f0489342e33d83849a0b113c2268702886b1f3c00c442d886a10b43a94d038232066c0a44cff8982022a67ec515055533ee3c484ff102d10a6214875299ef1e4c67ac7d30a4d33c61068cf099e7086c0b94cf1885e068c12246c98cf61b243a94cef8cea19b2676d0a3083d33a63038624818301bc0604ce78bea187a672c20103892ffe10e8bfe99bf1aec35c8cdd8c1a19b266dc43b0901335e35380e68f8b08a405091810f89334e433847098cb14644434bff868a41ba59ac6070cd90a0622e8280933b183432849998ce219b2437c2f110dd22c6238867f09e522a61d08801103e107a187c0d1019e1052186c30f061a1d4a452c0310539228e33686070c2a0a72450c443055522661db918a84bf097c14e4891a1ce1eea447d19100f9223628b844309352226384870507dd221e1a286ba90fb19dc1894315823205ca188c3150ea20c4243cc31f230a0b52439c345082921c633a875290df0114129809f23de0b52436d22d00f921a6404842090cf1124223870290c3080c40b47b380f243a43d9485f877e217640587fe907f03bc02282f3107d216e1d9885780b60532427d1810141211e0778321008a094417982a70fae460404f4843a2aa120a41fc08d226501fe046807e907b01a486c483980d238023bdc06b0ef515e62bc857a906f0c8c6eb4835865a48da09cc1110271104e0398412906707e46d347db811a1f6a418c32722d920b625b907c80fb019403e407980ca01e203dc06500f50a9e03482a6814b)) (q (ReplayFast.packedGroup 6 0x3e0a8ccc0712331465e021918b81da02828c4c67b0c4d3e9e39583d0800b3e9c002918780e601b4773806d1dc212948d14995894a3b8237cc5c300e601bc03686f90dde1cfc2ba85810ab226528bfce470d8545f6038806d1d9945c61dd8832a037061490f80789f4f406c2598fa7230d40f633c911ea03700147d3807320393e9e25684a92046001625780050b86128c0148025003640f47d481b508e205341d98627036a1bdc80d8fa70e7216c281ed03d1e9d10a62188428a07b40f403684ad1d451df63be8524a07b01cc81e8f4aa2cf0944153503d80e601b43a084af000a170c2518029004a006c7d481b508e23e9c0a68739076616c480d8626a0571a3c31b50218f061cd280dc07300de1bf437885809f9b1a3c2028e7090a321443fe83a69f971c443994fab80e601b47734ee381be0374014926721fa0052257c07300da3eac41684af1f123b8a257c4af1de13eae8d4917f1f113be63418384800b00147d58ef89f9309d41d38fc7a18218827d9c32722e13eb68c68fe09f573de47c4c07312953de6256918a9eef081491e4ef9800a01cc0368ee700da3bd403684ab1de11fd645391dc8e771ef43fa44798cfa1d4a03fc32104a20bcc03f809f08f21e648ce80c4834b01b40d2873a90931c4c883909e8ca700a400d870708e10016002806d1df2194c42480051eee128c2f18f79094a06d47c44fa79f52465a7c4c06d1f123ea47704f8980da028c8cb4f79800a468a36bc6d70c6d3dde036800500e63b9a002c8490ca6001425484b300e601bc012801b20563df40da85e5029a3eac1d980f3030a07e48578fca800b194c0da865310923eb42f285e31f4e3e240798005094601cc0378025003645740a6870907661d4c7d48f79095a3ddc7d98fc69ef303cc0378f791f923ece0fc90ae9f5300a400d867f08e13e9e00284a300e600a400d91671f4e12b47d44fad800a128c039802900363f347d684ad1f66459c8104fb38bce3eca7d6c0730052006c80d8fad08e206d42f3867f232d3f367c4807300de009400d80f3207a3e040da81f9029a0ecc8578fcca07b12b481e516788e219fc0da9196a15f487c0ac4f89800a128c039806f0052009400d817d22ce11c40a681490e0e19fc85785e70bc63ecc0c28f81095a3e227d9cfb3095a3eb28b3c07300de459c256901b1eee17948be5167a0423de42f281851f51212642491890ca5212642489ab00da164477a8849135616448b3917f895a40ea8b3c8491356194c251859122ce45fa8d9c8952363200484f494ba05a12dc81846538ca6252c2568f4e84b3096412b8778a35b1cbc8d5c779112546a60368ef4a34b3cb43a951a380da3bc28d0c6050c4d467e37e86f10af9466e038826d233301b41665197804a006c0a6905b0291463e6dc87d6a31b0cb491e518b895e40ea8c4c4a31092459a8c3c0732059461640083a68ca701cc7a5464f8ca61bc4327515781b603348ab5183909216aa8bfc073206145f60c28fa6a2f71c343ab517789c2199a70ac3bb065a38528b9c683016a13da8b4c25122a1459e0da85b2a2af06ec1254f598882134a777c80107413abe2fa861a91a709d4310484987d6234c77791671092167c4c480db019a05f41258025003645cc8b7917502fe45a44a5c06d1d4521268bb8eaf22ae036c1f580cd22ce05f412588d30b0601cc036894b1eb226240c584c908ae265c38f852d109215327acc0df01b601bc7ac4d55802e001c6aa4f598bbe3d62757c0db01be01bc03691770bbe3aba8bbd1671296055c4cb494b87ba252a8abc0db1dde037c2ef9156a2eb01bc0368eb0a2e701cc03784ad1f0606147d7516f80da3af28b6c6790c49455e039806d206a40be2568ef89de71a043a948d391a63bbc8ab916d00e601b477984ad205d455e7c8898891a70fb44698f9180e601b426648a9871222a277bcde51c113b96039806d1dee18d47724eef9dde45bc7c8915691a745cc469515781be036c039806f0bbe455c2ee51738b2626228b7c0df01b61c8c2ef4d3f8ca234fc329516d81be036c039806f0bbe177439191578a6a15f27c8d16702fa3bbc7c88f2d00de45b48ab818b03023d6a8abd1671dde3e440be8f2d22ba45b48ab8f2ea2db05f48ae806d1d4605f4796806d1d7a01bc036817f1d614576012801b076205327c8c0df01b6177439f87050e720fac3a980dd0cf60334341838500e201b41f3915d05993cb606d80cd04960fd41234eefa2ce01b48b68eef02fa009400d8f9122d23cb27c8c06f1f213cb60c081851e5945b60be80db019a0fac125516987ce05328b3c3ed11a5459620290a522c7107c8b0c8091165457600d80270cfe1a0c14e4e1387f6384a8acc8010745455e0379155830a062c7935135a26a22f24a6c1571299454e3028650a2a30c8441e477b8ef60312447c251108b0cbc06240ff8a42223c422404d809a03fc045514f8a2e126a8a6c60d0cdd452e357860d0c95451e06980d10d7916de2db904ea28b04040ee80b6a287114c38146d3819a032c222805d006d1b3e36787490da5450626c8d46a27f02ac279513d89a2197289bca73026a273289ac13511c144ce44a88650c3537ce3958702909b1d9c83f46dd88be21342a686dd0dc2187c86083a2909b213442887dd0ffa37ca898c6df074944be22f912d8bee186a894c5350b76) (q (ReplayFast.packedGroup 6 0x1c146fb4ed78ec617ba761c6e50ea53ae609a8a0e9d67038412548a7914e1cca74cc47b0c6d320e1b8831a908b21146414e798b4a17a2737c689217d38e623584f69c4f46cc8244e1588de0a643154dbb88d213226d5c89723b9368e3478e708f4f0de43d3492b800a24aa6cbcd6721713656147862c9b170a3c31348f5800a23d26c4cd670cc10cee04481be84c7098c19d82e899e30fb42d6493386e60c6a48ec6971835226619f86b881ff03dc07f48378cea36ea3edc71520551e5e0348e788ee31c4448e43018ea20c0219bc3371cdd1db633d86d48e8303e441b4139831604e221ec4fb08791ace10b86b28df3101485246e7821233c22bac0eb0fb51546047873d0e7e024c6cb90831b2a02446c591eb1b1247fc6d186f70dde24ca0d2c73f03ae00cc39e910101c6499410a80148053009c39e80dd05d2009406d90bd223601bc03685750aa20454039874100521cfc06f92650eda140c0d280710dce0c8437c87970bc2153c0ff801521fa1dc444c84189a1719cc6d545b7842e16da681c3f721ed1e8619d87a092730b2c367477b8c6a1dea49ac519067e039a499c6350caa25ba497c5150ace356a494c27505f1238e44b873090f724bc3a4887b0cf624d4341890306a624a41f589390692238c12091250bde0ffc498c5c30fe921ee04680911a0624d433e86710cf2240c49989311ad621ec3f882f69a07024c04886751266198443d87f1011a024417b8683120533ee00f803308e131fe6b3873293931bfc32849ab8c0e19cc313499f83f206148c649978a260cfc33286b68ef735543bd494b8a3208742ee491d8b0e14b42b048bb939216444ea48b9821217aa45ac4ad1f9d2116347868918fd20b64228ef1105a3bd2422cf7912951ad601d86b48b6f04a42db4161a1de05823e5c251065a0a9a3e3c04f1a051f0e10b814e8f5b184401b43d98e1a0f623d3c7650da110f621e84d28f0f098c3d346b581d638e403c46b38a2216e42ee4653824246522adc6750c26137c333447987f61d8c23c45258d66039435a44af8f7a1f5a23bc059016d0a060248280848f091c426824488eb1c3c2fa91330e610f3e8d58730845718d44224005800a45d41e7800500de12b47c54005879e08ac25484ad000a408a150c6eb0dca1602115d187000b0a84002822b0302468a219c5bd24c908ae11588c887b31e1c3ab42a1800a0a840bf822b116a03ec0fc83cf095a01c403683d91d323b342758eed08ea3b5c2198047058a3b0a23ac17f06421492219c3cf088201b425680711d9a00140bf81f901f608ac45a810f1dae0b147618e8521e90f6602187c485430f3c25684a3045612bc150843322de3cb41ec8ee30ca601b43a984ed1d3110ce15083cf095a128c329822b095e01b42198ee31d3233ec2768241239510ce256916e85430f3c11584af054200121ecc43322ad0a8602184a30ca612b47d4802901be02741ec9267054203c404684fd01ba036c066807100da018c013916f1d9a179c2f284e9205e10ac103824507f60284170879521d63b42150c4a30b661ce48d2916e84570a847bb822b013a0f662518fa909e508ae685807100da3b342578d0b037645bc2518f77095e11d400283cf1a160a848d18fa909e616a42ce84fd07b2194c0be8583021e01b4115855908ee1494049808f1dd63acc2f191b70ea5149607d81f9021e018c3e1822888ef0f3c002810f095e160c0be8d0b234613f423a859d0b5208ac2ad80fb03f206ec190832f064e11dc3e5822888ef0f3c07d84fd000a1f4c2928477025a1b1444087eb05ee2404709891c88ef393c397422b81f607e403188b9133e08ac0af4475879e00142578d0b234613f40dd817d0b06043c03184750a9e168c8b781f901f6057c45d89ab045744ac70a8e270f8e0c84115877f0e6911d61e784af09463eac4cb42a1895e3ddc68581bb02fa001408783cf00e201b403184eb1f121eb47f08ec71d7207e407691970f324604895847702be031c23a82a09fc300140218d0b095e06ec0be80f122de07e43e247ad9a161eb27d5c55923050f6606e80db07b200527c4c08d0f5b01b474c44778f5a11dc9044e89a3f61f9c74447c38f8e1f0c895881708ef11dc0af4f77a30e342e1e78005095e06ec256901b1f690a86021808d021e07e48c580ed0f321e548958773102e0a840ae4b29a3da1cd21e7c3cf1f123eaa1e7c0051f560f3c8df483f85e60944190883f1652106c3cc87d1233a39d4153839f076e0fba67dc0db019a006c1228247016e13b442643cf8376342c8d48181116a3ddc21391570bca0604039807100c63f848168fff206a0c8407b83cf040e33ea7bbd1a900e601c47f0902d1ffe402419080f71eed3be61a984229a173be48e18d0a9df310bc77c4fcfa03a12cc8164ef981ba033433d8ef89e2f0b143134d0b80e6252c685842f00e601b43a080dd01b6033401381bb22ae09142f3875307f60b84162807300de3e0c7e78ff11e2e060417888c09a1710bc039806d0e82342c8e191cb1295342e06e80cd1a15472e06d80cd0376455c12285e7238f07a43a951c380e6398a8dfd1bf23854716102918ca38701cc7d751bf9f560014079803d237e46a28e0c1f90941406e0fc80f3007a406a8dfc1f92035214e38888530ab946ee0fc80f3203546de06d802503c6074a8d4c06f00e6) (ReplayFast.packedGroup 6 0x170c2f44a2f8b0e16545175331844217c2911c2752445327e28a84cc98e3161c2ca8a368b0b16142c9858918e1313652c8589193d288e6268589144535666ac84f2a65f1c34995532d880a204a995c545241927762c8859513b94c1e0159306a653161c2ca89dea64f16442c38c68945b1c9c3264585945a161451d5325964a16244f4532382ae2bda990c57d19e615da98fcba91442055c624531d800a243a331c2cf09a2198a98dc0d1019e105a98cc4ed03e14c5e221849ca62b17dc32e53138a5a3222988c4910b32132a96cc59925b14c3e202841e9c9f1a2472790a6a61b115c23a530b8b4e36f2984c5990be14c1e00e814d212948461a99210a60b22b485c4e998d0e3a62981c5991b794c0638c92f9880a4be297fc5a51b79474639291d0a5fb02242d384cea5f71c5c42c8756a5f31a2497bc35324894bd638b8719177935662888d58a5e7170c86e52f1880a21a485c52ef8e424bb63b085a521314bae3b085a50be14ba606985e0a5cf08ec15752e58b0212442d952e389d607c2970c7270e061eb630787aca52f184494b485990b2157a96fcdab24a1229e38688a6a5bb19ec86c52db850a0a4401b482987121c6441452d98922131296bc67b09ed4b563f5881ea5a703f416952d185220ed2744c31f1d114b3e07e86c1064a432a8d6c71323594b361c086cea0ab1cbc82a9088946316542c38a30a49f493c07351e7880a1a248f35237874648dc2af52cb83861f242e446dd826a1b728b1c35322c54b2605881f2a58f0e2409a83a2914b09d477b405b80b622922cfc7230b3e42a2962c6f9214246fa961c7170e322cea960c5f70cbd3bb613a8eed05f1440e1c4827522054afe08281f2a57b0e1416652bb833a068c0f651438a26450c9324ef787123bda95cc6d5058e132295bc57b0afa14542ee52b583da07bc959c0550299208e3c08822a56304940bb4629852618a2957c68924854ab6268845709dd0a6e0a2829b07694aae02c81f0a553119431252a78d1242e2952c3530d894a8e1a8834b03854a8634786c4a53f04d41d3529d8d121c643ab529b91361fbc31c52898e4e4a2294cc49109994a5e1598650a52b094c3b987e323f5495612e9254a52712448c3529187120f02946c67923414a2e33c862ca513124432852878cf246aa942c13514594a0e34486c2a503014c166527f852a18b293ec4670c5549de93b8a48a4f716442ca8a289ca3394439847838f06153293cc5fd0d2e197a93bc59318f54086810854c997f0e2438983be96ff2dfc2c88b68997731ec65f8c8f197611ec34b9032a4eb13642775273800a233a635d2730b0e1644635527398f6161464752718c161892937c5fd0d0e197a935c7130e222cea934c6510c960adc35c5261858a10da92fc68907b13a4606580d504963a4292ec7130e222e8292cc1ed03e20404125525786a6107a92ac33305c5494e38690b4a4a31a248bd517fa2fe429a927c23d086d492e39482b90c0a1932923c6791bed49168b18758a487393c8ee52418d1e1b0a91fc6510c9a48f628b84989f1319fc7c4523ba17210148b14eed9dda1fb291cc2751ddf1c34777523790022152454c35304ea22a2777d1dd20ae225436f8eee9bcb09d472d88d30db6379291ac7eb112948ce0b98580a463015408180b6a45f4154397522d90ee4692915c60b050e189a913d1eb1ca54896159861104d5488e86183a6a443144c367521f81f245a27ffc6791ffd436e34b91a521b639c290cc679236d43663b290d88f4f19f43d3477f8efe1cc290bc685242b0d24368521184ea483e20288a8a41b396489651d38692474a6cbcd972349482e8d290db240f1a5c38a8756a35b0e248d652058b061332901c6e50dd2192a900c7a923051b762c986dca3ef11ec2c591f6a3ff0b1436a51f7a3ee1cca8fcc7d5112547de44d87ef0c6d47d62fa870f20ad47ce1c4871d0ef147c61c086d4a3df17f434b8e989b4318b4313846f1b4147ae86083a68f531ea436a51e7a2c642e28f2d20f0da9447629a911ca3c7038412251e190ca20041d383a10a9637ba8bad175209142c61c490b10e6547661c080e6a3af1a1436551d38442108a0b1c38102c547462d290a8a39f1c3c39851cd8d0a1b428e5c3490d9d470e13a91bf87120e828a1c451228546de3af86caa367193c15e86cea35709b48d04c8b8b0e322a8d4c275074d46962fe86970cb9468e16086cca32f1f4413d51958a26039a8c6c3790da9462e15c8650a30f1c9c32551838a261af2434c869116526260028988a2eb0e248584c8387e6320a775ceeb0e6501fe077807ea2df00144c95157880a39024c7c005131d44ce018803305d203949324fe181c2038c7f05125842a105288fc0330046053288dc031209d0e961c483a4a21b11a48b950fd8442108287bc7050ec21d4a87ac537006d43be3b185e8a1d70dd418d50b98e3210143ac5035845a039a229c45324c940be3938576879f17f438783cea057144c19f8fe09fff114c22286249fe309a412e86269fc30ba401a926498ff1c3c63f910c9f573ddc6d5cdab11593e26234911e9ef31a3c85f48e38a261ae243bc70d11c621da7bbc7150d1e1d5a796c7210c953bb61c183a699031a2434b8c8099731a2434b8cb896532ca42114eeba30a2252771c5390e05373629c816f1b99271e09a89c69bef)))) (q (q (ReplayFast.packedGroup 6 0x1cfc01587270bae04745b4416d8cf2189c015870707de37cc2ef80e10d7a30ea028c679245601449dd90d904c2119c15485b30e0e05b46ce8727079a14e40158cbb0af6177400a870326b60fba0b6c46702da12741308412882b0afc1e844138cf2189c2d982c9277905b633c922b277643641308467055216cc0b683cd82de0fba0b6c53900561c1c1f7935b0e56104c9b34051882a19e431382610e7a3ffc68584db277219e491593bb21b2119c154870700a204940918703079a0fba028c679245643642d9846727760aa40b68dff09d6189c01583ef26b6014429f91ff03e1014601585b302561acc067805127791ace2d980e707021b543a593b717e105b601585390d6604640b68b69a4b2039c3a591f08d6737fc359857c882b098420a8b299d5a49da20ac679245610549dd90d904c2119c154811b0242072c59485b316d236769c983ee96d319e43138b6918770b143674b69a28e01441258a3d9d4228f2594c1290242072c2d992b70d671cac1f744158cf248ac9dd90d904c2119c154811b0242072c313826d005616cc7ff8d0b09b61acc6ff93b926f2039c1c086d50e964afc5b48bfc855300dc9cf8097012a032c06a933c84c326249dd86792456105431286fd0dee1bfc3048c3b165200dc13080970136035415490ec987710549d4867909de19e44d0d03f0c5910569dd86792456119c20a86fd0dfe26845948f11006e025c2e04b2982764cec0e7812b0b8205a40b284d90bbd26864d084150c46119c33c8da118762ca265dd08320ea160261dc13b0de21bfc37e858318d605a495b81cb02552ca633c84150c46119c6d0813b0dfe1bf486c8b290256059c95d8cbb1b392ca633c84150c46119c6d086050de21bfc37b86fd275243640908b2909e607741ed813b187616ac0df893919771a1465390a7112641349a88be2987730ec1a486cf26e64d5c2c04c3b982e1c34399889f10122f8c9bb841e9653048409d84672752436438384eb1e1a420c83a92e322860d242c081f30b56088461d8b29197530ee2d58c3b27870b2c41644158cf2477c20a53c1892e4efe35591868d5b0db435686ce882b19e4313841523ff1d2c8ff41e383c613ca971d2650a26367220ad3bb0cf248ac23380370276105429e81cf25c6170220ac67908ce189c20a85ab058a0b24367923d277b20b45f8536d8de61bd4095503f858a3c3220ad3bb0cf248ac23380370c4e436420a83db006e09b416282c909e61b3c342903f02d214e409d81dd045a06ec09586f5256d40fe0b4813b037e160c9b68ca6882b05a409d8467275243642758f0d24ca420c83a935503e60db42899379082a40fa9ddc67908de49fa9d4c6792456181c312862708de342c27584db2772262404d8f1126aa039c11b838127514ee61b686a90d9d436633c90d8a76f13ac9d081ad10594e4e39482b9247d4afe416808b009a4afa9b6d36d2725182e305828705620e6413553b5856209aa9d9c6450e054ec62e185eca75f087420a4d478b7617046a3821701cd4eb6394865096d3429c44a8a3d16d24eae400929ea753021408553a79b26083c10a81eea74b182c14486269d67034475953a38416413a9d0c1f303de046c42b539f80ba05329cec39b209d4e6e04b904f01b600da9ccd1470da14e5e2c38591186d48862e58e04a2371a943344ee38e4e3b8a7ffc6070cf246843528d0b0cd23fa63d0938c9f7f1d2c0f94fbb82820182792d11b05c13c4604d8f249e1b3ffc91092649be71cfc6f94f059e0a3fa478882f11f7d3c1678282ed05e63c32782cf0505de3eea9cac40515d137ce9ad8df2a7272d1c8ba8b8aa7230fe409f81cf03e14e3e04d86791b42073c6ce81eea71b193c516879ca07f06ec81f533b839e4cea9c5c33305c937ce29a8df2a7130ccc19c8668a70f0ccc170538587fe204a9c1c21302e94e0602f86249eaf09741734f2b842604840b948cf9d42233a792c445006d3ab62c88bf29d433ab47958ea1030a3c9275dc10f02bd3ab675d8ead03163d5a75dc17f03023aea209c4130af943ce01a80310e7e413c87980e324cf499c00a480390060e82974c0cf25d14dfe1a286bca6fb145424d48339f6e3bd48008f8d10663f9a9bdc1cb03da08340954db78e3236da9bcc5830afe31aa2eec21d0bba039420a5377880a2e42685c6070cf2342c336825d26c94dd626e84eea6e7453c367485da37e21746db5371839a16f29b7c72926b61c0a9a5d34b17d94db63868733112641349a8536b88864d7a9b4cff71f860bb47f653678e563b8a7f8c6790c0e19b47f893658cda1aa417053638c4e1bfc304860b076a4d8609f8036a6af4d5c28c8217039e17729afc395072e00da9adc39926b54d762e98ed6a07f410480a8755207d4d6e1cd8036a6b33ac42ac8ee6a6af146415480e10d794d069a09258a66b073c2e04a23a66a288a9aac1cb027608b40f553538e5614e41cd87029f4f170c6d5494b929617742ec821b1f4d4d4685c8b92a69f02d4279534d8b222fba100c25104014d2e2028b9ca69307342e05347901e22b208ec11d023e1c0a9a2d34303dd4bd638692f4a687034c071824aa06b08442ef4237846e40d29a0c21103d94cfe10b81eea67b092c0f54d8b8c0e19dc6c5533b8a7a16f299cc5d302e216026d5cdab22f54cde20290bea66b161c2ca8a16a667) (ReplayFast.packedGroup 6 0xc62799c2f105de3cca8a6c3750d99418633b8cdc9d831a0c8304e97813602648a64e958dea1bfc3254cdf99be19aa749ce951d823a4c1768e969d830bbc1788ec0a1a319fc8d04ecf858619424e4c6f513913afe06c80d7013602648684e959d2a3afc1798ece9b4319fc6d053fd806a00cc1ce4df78cfa37da9fdc0330a764d762e0935d0b754fe65578da315554fde917912c86cf0fec1b3510f89ee13cc22b84d1221d4fd604c809b16694fce1fb828b06254fbe3a3859d0be12e2667c93ef1ced286650d85cb14312966382870914b22e229f5c4ad09664faa8c5c6e90dca12448c553f18e8e1d3436a53eba7d6398a9f7c4ad1cc5496e38488c5026a2482715c0f701ea38aa927d25b0c99095e12882570741441e3899107237d0d9e1b3924ea7db0dd43b648479c6a378c69088471c0d47368e68756a1cb439430d53eb9caa017c9ed53e9864203129f3c4ff01fd4f962fa91f2a7c71d1c11993e18ba617b29efc23b0be1104e3898412a7a71d1c3a686cb0f524f4c37286eb20e2039c28b8576a7bb014c05f53db8e0e02fa9ecc08308d6133a9ebc6e50dd60844106857a948b16545224a7b826a29ea9eac12d0e9e1c2484a88be948f1654523448d891a13329e9c6e50dd601bc039857c96e71d1c3a68b729b870f343654b7386be370c6de4a3b96e604d451d4b878b2a28ca52cc13514b1295652a8135170d4f463a382430be14f3e39483d0a79b18343344e518bfa1a1c72853cb86921fca2dac5670f39114622885b524c94f2608e80368f8717043e185ba82b303d40ac53c7851e1a0431343cd8a320f329e2c6790d954ef628c85111aa54ede1c583a29a0f341c0ac53a98e7e1d4a42cc71710b21d6a9d2d12f0b2248ba9c7c6890cbd31ae3068c6aa70b1f5c8c081c8a70719fc316537d8d4a354a64ccc990b1229528b0c4dd08a91dee393929724ee00da285c50b0ef54416075807c9ee30cfc1744ed5901e20941e086e10ac126de8b09104927726dc48f827512753aa6754818f030a3dc2754cea9030e3b529bcc11502bd4dde1fa81eea6e7099c170407b83f2061403d47a384ce1e8a683cd0706b1120e220850309054d9e26885baa6bb085c0e95323843605e2169c25305da0b4a893c9e926462c92433c03500660e74433415d83f2449c0ae535787f619dc87b53558ec217c29a8d259041a07b2090c12127054d16027814c905f05e40bb80cf003e022a00bc50f08960aaa008c82f0906004400b883ca1b319cc86c533d80ce01a41e153258ea21b52971d12b0ee614cc75d52bf833a4aee08c8176a56f04d48ac527b80be0a721bbc08906ed49de30784950ca13a36746875aa4eb1cfc6fb49e18b2a27828ffd3292649479615c87292327183432644e589ca16ea70ac5a71b5d1fce2fb87dd0fe6385430e51838d124e1421b83492485450e33d8369221645cc05a83fb08d60c6c12e8036a24b017c788485d8e322172837c71920de4292890c20b03a5444e03291128903140c220848084d30b9417082690ccd446e3328898a1b3181c33450b18e26436485850eb81ea01f286ec3ff1b99436613682cca19f0a9431c50af8e5a0fba4c0c981080a251a421c50b04a2210a113c63507b101ee0798227232601ea855c4a9204540fe2e188a69c8f1b147238730a07b06040bf8ebca05700fc07f4d29807e3a146944fff81ee03ec0ca4ff189fa03fa786c06f1f1938a6714807c9c2b4b0413682cf06253736039807100de1ca49d686ff07a1367603980710c9d342e07e8e889977099c17441d584a207543e54c6b8ce2446a61dc0b51a810a6e1fc829a96d31d9c86e4a298d0638524d0c6652055262633a912092b31a049d2483f81d620fa03fc06b00fd233e07990ae908718d4421822a86ef12442d084cc86cf0ddc1b380e68d67189491584648bbb0fdc3a944139aea1cc21e6c3391cd10af68f286ca84c3181486741eb80b201740f5416581c2038c35c40518e0e19e402883f90526189c1f083e50dee1bfc6df829b1d2226249b140518cf201441fd80b5051e43aa028c05104c20594154c00512b1098633c87630f521b2c81e862509de181c8c141658cf2014486287630daa0e0415487a90d9643649dd922b08ce00dc0b285b104c2174428b8dcd07dd059633c87630daa0e0415487a90d9608ec09d859d1dae41c428c81cb26aa0594275936d1fe21af48d08605057a48fa154c7630bd217c4118907084c335c49ae80e680a3098486c93bb0b660144012806d00de033406d814d049645bc002927b119d014613090d9277619e49158051207a18b431286fd0dfe1bc4304816d05520f342098037267649d42ef821b07de42ac20a4413812e026c2e043cd8b6641a48cf83cd006d0aa633c805109de19e43128607134105b66ff84ee80a309842d990d9277619e491584670552014437e86070c0a188c1f7816d2676073c9be85c109d6136420985df01c2084435e938e882705bc8cf416d87de1bc437e82a90b6605b4635849d082617742d984f3009a20b463945dd89d6114c971934488271bc437f81210236104c2ee83d1061e4494045836d0599177616184f3105a07747508a28882713ac22992e3268607ca0b6c3ef02de15f49be857a80a30984028867924564eec86c8467055214f40e785c109b2138499d870702da367435681cf2676)) (q (ReplayFast.packedGroup 6 0x4b02a0ec1ef00aa07b287ac11f21e9506e1cb8176893b341424e52678e124d7c9338702a82319b42758318a4ff173c9b851778cea45da8cac03505c20b9c19f855aa263219440091310c39463633d8dbe8d671acc9158d8108ca49fa850d1bf214242e266bc7650cfa4632354c6a919ad40ce1fb935f07693ef60a283b49f631cd40c887b911393e3e30784950c9537461fb8dd09e9b1a0c2ee4f13848634ea787c13514f129262ca8a489e0f026c03883432329323e7de8f131e0e0bb47874a498b12323a518ca3114913ba610b904e98031cfc2ee443988720e822eec7090bb9191634386c28c571a0431543e38d0a436203dc6f31802506c6068c190e42161c8538893209a01ec1ec8f8900a2307c344941c80f7506c2c390a71126202c37987290e4e50446008c0d18321c8438585c326764dc40bd9421080a3ba4321864500f60eec7c485ab1f1901ee5f18f4d07c608e45a68389078615647cd8fdd036a16ac0de8f35094601ec7624f4d8b5e28240ab8f669dd3170ca108755282210143938c0d26761ca4379937102f616eca0d8587214e224c40586f518023064390870b0de21b94377941f053e192477485af1412055c7c74ee997c60f8c11c8b4d07120f0c2ac8fb1206606d42d581bd1e9a128c774807b826e01eaa10cc0d0de616eca0d8587214e224c40594111802306437890bf0d0a507c14f8cbf077a2d340ab83e51411507e7c4938ca83b20dc60e509b9fce0eec7c64c018e16300484d539181f2432a8a1c3c10aa64292600d143181a50443938c010b0e14b49ed8c1d0bee46b41f28b4ca2871c9ca0e8875181a3004580852d1c7a1c9c51890a71126424ca0889630e161bcc50480b527b6055c9e18c1d0abe2d349d285c327222fcc2dd937109a2136426e931522861a2460f541da82220048e18b4d2836161c8538893212614b443a94110e4e1ca4390870b0de630349ed8c1d07ca16bc50481570abe170c99d85bb02ee134498a83e10eaa10447b9541b8e4e30028e5d0a7080a227c85f88090d0a472c20f541988ae45caa0bc13b1c2550463948b92a7b719d439386f31b66369c0e693daa81f1ccc44a880123560e829edd3bd0bbd4f0e1c492b7112a412a9b6c17926d94efe2708ceea76702dc068908705c54d3e341934ea72b1a0414791a0a6ab13fc10488169cd70d147354d9187ea36428ecc0f923b13fae4f8840514013f061fa843699ff013c67f45ad80ba12f422185b10b5a11c433f90f69f7b3ef47f582f11f813ef617982ef1f794bee29286bb0a2619b28f8c4db21cd33de67b8f5ea3b30c948ad51938c0e18aa7e8c6770635057e7e8815ea1e343ac00382a6a1d30eec15346498c82192438150e78cea354a31fc63f276541ce280833122b5336e2528cda9fcb0eec3e54fd1a1d243e27e7c0e105d13ed630686650c993eb632382ab8a2e0aaa156d0e705593e5610d81748027004c1534f5f81ee01f2228c51108a13c7633e837527e53c069a58eb508ea3b365f28ebd880a2e5275acbe7080a2e5a2b5c56b0ac61c0a70cd39515f1385e38687589b7306240c6818f1e3933c667882f105da3c02678cefd05de3d7a4f0c9e1165931d60b8872b0af531ce24793be98d33a3c73186351c0d135e6dc84d69873501418c4bad80b24f6a513c7210d4a464a41cc2330bd520d64e7813514e91ece1fd8a948d4f10145c945a3880a2e322b9c2a90ce21d7c36586a70f521b542b9909921e239a439186f326aa41cc2ef82171b6515ce2b986710ebe1b2c34285830b461ecc71285a910720f7441a8a029073421c63448358b8614b497d8157210e2eb23d9c57318e6421c2d1c6710ebe1b2c35387a90daa0aa4a0c85a3042e47622d1c6710ebe1b2c36a941908ae15cc35286850b86168c41a8e252822289c39e86710692160c38284290f661d5c45588b3109620246348c390a5a108c97d817f0a9920d62b9940f18e51ece38a8c748b47168c27085a919e115ce3af86710daa0b2c41a88390ebe19c436586a50ae63eb43d984ad1d6120e63af86710daa1b2c35285732786385ca0c86a70f520aa410d85691c32039a41ac2a90ce21d7c36586d50d4a15cc7d68e1728321ecc25688351dba0e045ff48358ebe19c436586a50ae63eb43d984ad0daa20d41dd82c11d9920d615486710ebe1b2c35387a90daa1a942b98fad1c2e506473487b3095a3af40fc80fb09fa0e0416090711d9a085c75a832d011e20d423d88388f670aa4338875f0d961a9c3d486d51c2e50647348ef11f6a03cc7e7907117fe086c10b90111f163e540c28fe5058a3f4401f87b29fcb1b541dd82c11fc93f3e3af867123e1386697494110bbd385e3af86710d961a942b98fad282e265481184a91de1265625689948ae7386470b857321313eb615486710ebe1b2c35387a90daa505c7738fcf28323eb48ec5419803a00bc9fa84709f5b40b4a0b8ee701ee19c43af86d503ea086c10e82111f0640247d7818505823eb2a0bc6710ebe505616586d48b4716a42d185d8a827199427954118ce21d7c36a82a90b9e0e04838540f89c233c68338cf0a81b008401a8470a61708ec985540b813602644cc42618cfe098283bc095013241daa04c2932519501600e802d2809501e07e82d2936f26dc37c540586ea0a72a01c67b0d9550063a58e90a7ff025404c87490e96) (q (ReplayFast.packedGroup 6 0xf7446e890f1e1a063c75848dd81ba036c20b862f01be1aeca49895311ba231434784052031243e0c381851d910f161e2897a8c5b01bc0368db91d4a060c74e43c5a926001438783c50c5a243c398889f10123e44939898b131e0b1414789b12639263e038806d13560b344c8898e9363254c037806d06a63aa477c49918692526a316cf910e1e18b444a873329261654939462d878a524c002880113223614939898b0cf218b42ed826d253e24aa4c8d49313223e4493949918e1e254c2ca873312c61d8c7c88fa921de17c42e182212399243e002807300da26444d8846909950f16487930d078a0f4c4a991cf112641340028d8521722512487d30d000a36144959239121e45cc47a4d8580e601b426543c58bea473c44a88651b0a224c826807300da4c341e984cb12a600144a285951efe055c4c383c50b861be26c2d49300e601b49398d8509953b26038806d1dca3b227bfc07300e201bc7bf8f66a39b224c44f904d1012108c1a491cca9371c3ca4d549f8ec637b2a49d493055152761ba9496a9371a1c72354998692525e1fd80b50d060c6aa4ac1b51c25524e4b185a71f2135de2c38d76a9230bfc1c2548f8b4a258a69fc0df01ba01cc03887211a7d397e03980711cbd4a6e2fa929a9eff18d47bf548da2ee1bf46d352ab88ae1532855c05d2555251e3888713128d22d645a8ef1215640b24cacccd203122d645a89951dcd522e10492caa91311a471b54878d161474361500da032403432d8fee963b161c58e48398b3a20e2a42c74d0e8e1b2a189c2630625520e3a385e8a903409481884a52075292633e835e94632924518547f89163a52a3ec7490be151ee39f8703249b14f429d80369f731a0c27b4faf8a0249327cfcfb91f5e18d47cf54798ec2511aa3bc5f1042217a2a3ac607289f513ca1a465f8e62225443a8e4705da197aa39c70f0d0e473c72891f51c8e226c169878101fa1b0a728c70f1ca10b5612a832705a9185633b861505ba19a20afc18902bd51c627681f2997b32e465e546f8a7a04aa488c095062224420b0c205077605848744935813224d2430c08f10c1142e075850a962f164458b53c980da013c9e44e0583a2175c7024f0f8a6a15ea5decf0f13a527fe5de89ff0b0e27d25dec5890b2a2ef2799cf331df54dd62319374a8db00f4079818b00f1456e048831f22b551ae3b194698daa13cc081946490d321a46d154678dea1bfc326546589e6518e23b84eea8c3115c315c28f0c55517e1fd8a9ea76b0b7430a93b4a8bb0b74135545b89c2439aa2cc68522ed428e8518420a2b31b6c8ac54578ed61f3413f545586ea37b2a29c5d318e9514674f81891e413a6e0c38e9aa64b1d2c99251ed884247b48ee424787f61d3c3a28751020a091aa27c6b11aa55126141828d006d4ec6a2489eaa553128c03e47b384424ec2093c12707f62a4a187d44914d5049e1fd92a90e961ecca27859d07ee16649108d430b960fcc1f7872b22520ae409383d1061e085412285ee94f729ec4ea41278f660fec910874b024e4482a27c74b288e1ecaa26c405166d512e059806090633f644188feea5530fec7128a949e5f3cbc81e8f5a8af314d42bc439b8dfe0e6c9545449826a27122bcc5790b75511e2e585e8a88b172c877543b85860f429fdc251270a43a22bcc5351c0a350c2bc5121a442172c89085ee8ad315a46a18e04a7c71bd437686fb0e0232ea133c6ff0dea1bec380826704c63dc432653d18a0203fa9bec715287543a619690e89f1f13749fd4d998cfe36627acc5031eb11276374849c9b2b1a0c6ca4cdb89fa336a600c683180133fe3938f8e836706cc67f53798cf613ba9abc73d26ad4d962ce93e2a20b00ec88253638b4e4f4293bc72724ed446e289911aa36f19ec8db4e798ec239e2674c67319d14ce6338937ca1a7084c86952cf87f24d8a8fbc67126c9252e28c894aa25714049674e398e2247da70ec0ef1c39289639593388b0b28942c240a7814e38e269bc79d09e507fe0ff9378802744ac8ce80131a6d510e2dc9074893b1bc437f86f70939454e33f846909dd1a4e1a786930d893ec640783be9bef055c7d848a18e42468415f915287bf133c45084cc82f70fec6fb417582ea0f7c0bd544189a213baa1fc5190d7136562348d94a47f1c8430291a1057e48faa1ed1970f313bce11d85ee99a31c1c7794ccf88e201642794ccd999a333c34b8cd0999b1a243478ccca87717f434b86389a8f07f40fd88a69a5b34b42df44e39a8e138c07393718bae4dc2308c60d0c220ba2a1cc60700a250de234916c8f8713843e1853d0292017402a8988a86b19b43338f5d867e1aea1f8c76707e128962c885950b0e28926e1cdc30da93bfe02e847099e33d746788efea86704241254d05a7fa3412a18c57d02324c821e1c157078547ae8f58e08a147428c1df542f8d1e490a592caef07ba2c929d9c27523c14ebe9df86fd1b6526662438998a22f0d1410e9117068a4eba8e0c1852381464e2b49322a29b1d7c8a640578c0e4efc33f91931312097402b8303276550b63b3876107dd1f5623493828daf1c6c84987d50dad4dae039936a9ed7017488f84709ebb02746788f5d05e63daaa15cd05093150a601080310291478e06891e2a84f00c401a8da108e150960a2813f0f59508e02e8cd2a8430164669541f8d12) (ReplayFast.packedGroup 6 0x18e001842f01b5009e06d8003085e036c001842501b6000c1b88073011e0fd40f984eb0e0e1c2422b949300da0f5c031802700de037c46f88c111ae3794461406f9a5636c41dd925a804f006c38480db00060dc40138707053a106c038806d00dd01ce154807300da1322037cda919c6371c01f91c080c701cc038806f00da018c6b68d571a4e35a466c8d650126140c079803d031607ec864832d1ab9054e3b39096811f000c1f0808f292649cc06d800302a6258c218842f2611023e06d800300360094a49814702a601bc036913507e20624217808e87e3258c2cc88f482a72404a49815300060f5c4a383f1118a23444618389226a42d21f8c90100060f5c0a988e911ee4f0c4704393865e142a193c43b1085065e2c78df68313000c037806d085e3a8206dc15301b5037633a83f081b70624154800301b60f5c4908713032e224c8498f9107d2230c4b180030ece1c4c2c18599125a14b40ab88e125e6157a06dc32700060f5c00180dd01b6258c4748767048210647e0432785520624038806d1f22160c858419780e601b490287328313065c4da919b0311065e154807300da36ea0c4c2a902a6000c1eb894f00e601c403680270c32065c0c48d9d09920b3493d8901269e446c8854197800601cc03680270992466466b927a831326e477b893682a70f8400140df830a05fc66a40cd82ae0e2491b408f9b723a6c316400fa5aa410a001d49300062322002c6872549000e15480df12c616644ae8003000a05fc06f8583031222dc15489630b32023c44a884b00e601b4296847c800b000c294815302ae22dc38880df0b0606244a982a912c61664047889f101222743dc88951096224c00780050a5a065c0c08135064e033441f825921d21f5c1c9807300de01b444586310c661b5a41fc1890552037c4b1859912a6160c45b8d75011d1b5e9ac86d6864f254c00280df0b0622dc00781890552258c2cc808f11262254425889d0f72227c40485290006055c0cb81351249065e3888327032d14a606f82a912c616644ae43279aee14b419682590a9a0a9c2118041026744243c490ea819b266c1e9894c811f1ccc7e5870f1335003e4b18003001e06148be400f81be000c0078133292600140388025019a0c9c2948181011e3e74794885b20563e62047c0710bca3f8c79b81e5011e3c2a294c07100da3adc2f28eca864f037c00182a90b3215644ae40cd80e601c40368fdb1d8a3e6c0c08f3503ca3c24047c03b01fd003e039807100da003c27e84ff1d8a3f7c0c285e51f35003e039807100da3b1c7ed81850a123e742f28fe2800701c40378f69031225b4037806d1d62037c4a988bd0446089445b949300e601bc012818b0006023c01f800f1e46216c7b0400f8b06003a047c0df116e160c002807d0f161e4c3de87d3011e003ca49807300de009400d8f2310b605347b0839f1ce9023e06f88b70b06254c387873311361e04002807300de003c7be8501254a14a2007c509044d000e06f88b70b06254c3878733113e20243969493000a01bc001800f011e0334781808d107e444c196841e819b01bc7b1408f800a003c03e878b2302524c4a9806f004a216c77d82c5011a027c78f834b2225003ea49806f004a00fc01d8efb10b63bf2001c0df116e160c4a9870f0e66227c40488951096023c00780030082033406f8583000a018c924852d0a99003e06f808f0c6a22dc2c18953000a01f43c49109064e444c0079337054d0c9e06f88b70b06254c3878733113e2024066c32d0642107a047c1332926001401480dd019a01cc03780251ad23c8c8ae885b03c23d847a9803f011e444c1908327065e3dbc7b68f850d92524245ec8b701be160c3878733113a1ee4a49800501b60334039806f0322065401e88fb1eaa092c2f288bc91f722dc06f85830e1e1ccc44e87b90322065401e800500de3fc47c548bd9efa4f9c7c048b781be258c15485a512f504ce15480df026616644b141338552037c099948f120104cea4988bd11ee062447d80db019a0914037904b112622dc89a813307a623a40ab8f5a916f23dca4988bd2096225442580df0a5a0aa42c1807300da11f62a68457099104cea4988bd12a6088c112852d0e3622dc039807100de01b40318133025e44d40c5817f07a63aac75388e908fe11f412c82a50eed0f162e59128831301cc03881890c9e1a141e2916f07ba0f9c4958005128a254ca49927311bb0e2438c8405217222ac45692f11002203c8ed83c0878b062406f948f12f5062603880730c9e1a1406f858312a606241ff8dcd266e24f20c4c07100e6193c34280df0b0642fa06fc8dd031201cc002806d1a7e037c266899281bf037403980710c9e037c4ce872729260f14468c5870b2a2342487c29313550f16039806d099a243a0c4c189000a0f1246ec18911ba0624a4980051f2245bc939898d0b2a243e03880730c9e1a140028953266e42fc86e894491bb00143cf83c59f2226320c4c0dd01b60f140c4875f21321c9420b8723292600144a9806f1f2249cc4a289870aab10140ab8f7483130f141ee88dd121e0f1406e862f01be1aeca4980db019a01cc038806f1f3e397c1258e25131606247b486351f25062606e80db082e01b40c4855513023b724c5c07300de01b477381891f05243e1e280dd0c5e037c35d806f00da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc444f8809112641342088ff11fe62ab422b873111361e0444a887510ca104484485f704da012c5b984d109e2357c8d3895305ce3f8c27d80ff1da23b7432d865f1c313fce20290b9261e1b048084ff1a41a2a6a7f1c6c3206e196c7f94ecf9d9e13226a1cecd1a853f7e22b846308d6186c01b85f31dc53f6e01b88bd056609ac01c864c9f23166424887271f213f2e9a38e009f83122c4e44fa9856e3e7e0b2943f24653e76307848b08c614ec8b04f91a8621bf429b892527923e427cdc689266d331e6638cc5137b1a5c99b49b38b963cd2314c9bd1ad626ca232c6ff072a0e5c23286289f330a4c3ea4f9180ba4c427c2d08309dd3e062c38ab89eff161c2ca8a3896db161c5b64f7d8b0e32527bcc6f30dfa49a27b7c9fb080a28727b6c4110492087a7b1c4910ef52ed62c38bb486270c4c1664f6182d20cea786c70f1e1927e62ca89f89d3b366c04485a11d393d6e33d876d20b60af436580e30a26384400a4f558b2a287a7a9d14725993cde2ca8a429b2319e43838d909e6b36e429a933b24653ca61fc83e51e460ed40a2892528613c8e380839726413c7e245801a9e27030c85f4953872a254a788d38308de2342787c3f70cfa3c7414583750f360c6c16683e500993c36388871317713c2e14794969d6f17f475b8e269e131cb40288bf29dfb1cb40284ef7880a3802779c5c31b5d3b9613690d09d971ffc40590849d931a146c24ec7a092227c40493370a1a455c98781fd27213b163898389218d3ade2a191ac9d5b1a749654e378e5a2fca3d6c7ad0c9918263048e369d574e741e84ea981a60e1271bc4671c6d3a9e08e8148878f0f1c1664ea588d24bf20b3c8c1006e059c09d8d569d431d9c82e4e9d8992005c2774e9b8d02213214ac295050e00da74cd1a124560a5401b4e758b864d9a735c3f91b7d39a62cc92989cbf10b42f74df78b9e17ba6f9c7070e7a181c9a942ab85561b2a6e6c67909ed36ee6c2867b1b7651aa5c3c587170d0f361e685e8946b16542c38a349b871d8c6c2867b240251aa6ddc685227936e629a937084d309a43354db18ce21a943654da1803649626cec4ef284213ca636c58718d936363b19331084127b62ca859113d936163b194029b031d8c3b645718dfa15c49d6494b80be4a022ebc5d30bae252a4f7c5870b2a27ba524c375149135fe3fb835c9aef046c0eb4d75a6764ad26b8c5cb223935b623184ee9ad31d2c2f74d61a5d23c4a6abc1cf28dd354e3d6894c9a87380462e4c7da172485c9874c7b8a6e240263cc11b02913106a0386c29767427c5a9495d97e62ff22bccbf318f62fcc55b8bf318f231f42bc8b6b0ec631045d983ef04763bcc6de85c3036a4b14709895c98f32fcc55b87090af22fcc1fc8bf918f1338e2e58f0e97e72a3c272cbf319c615e46a18d530b2a13926a9c24119aa229a6a1c3ff06fe2fc269fc8012385338e2bc85a3171a2fcc5ee876319c6160c2ca93df1405338e8ab88a70442335266cc3fb1a4533562e18ed697f31cfc8c64bf18ece09047e0499384da264a2bccbfd0af22fd45c68b490e320e2491c90b315f62a3c096813517e6384c11d8a0296e71a2498a457997fa2dcc547444ba442172c69985791a86112c2bf4b7387f22fc43848bfb19aa1cfc5f98b7317f2168a66bc689085133562c185950b0e3ab45018bef17ff08ec2e585ea97f309043b3918310e22fe25b9ce6f217e3de45fc868528b62fda58cd0d303d926e61a9930e936b1abc35880e6936311c422290e0933b00fc8dd45a38b462f724cdc6af2296143c6a94999925e193a4c9c4571cb526461b2837301cd263e1068178931b034c071824493170fdc6c64029805207c24c3c945086126068df909f04da04b44bd40cd8e3e03324bdce1323a6525a4aec95d16d510c61fd8430820f041c045496d9e564d424b1d3fd2855257613a8b188617013418582cc92a750a41da419f86fa067a4a7d0ef127a17c249ac26d2939000e0018934929b000ca3d4947800649324a2c00328910e6e001839a89c7000c271493d8006370a0b1c00302c524de0018998925b000c819492b8006509a492c00321e924860018d7e8f5b000c3d6490180064b8247dc003284923de00192668d53000c35448f580064492474c0031cd50d9e001836691c3000c9b748df800636020cfc003033d1dee001877a91af000c5b943cd80060f32359c0030d6508de001823691a3000c96748c980063c42462c0031be5230e001935e9183000c9ad48bd80064b6a45bc0031b41119600184649087000c86a483f800639a219bc003066d0da600183689047000c6b046d7800635c2316c00317fd0dbe001836e8b1f000c83840e78006039a01bc003006d14a605983188a170b3c1a4910a8a070f745c644e587d2280a243d465016e008c83a447d88021f74821861d059e17cc33444318d0602d418c44298f024f2c36243f1816a07c21f1c67d22990aa62fa90e483a74e240c4c1030709042e667908681bf220495240db800649342728036811f0d2408540738006121a038cef910464a92037c2cf07c501b627086751b4e16fc82f853d03a5018e33b875280534e8c0f9402783ca052a00dc003028a4d82001c01b07d6000a012c5fd1d31006e00180250036524c01383e10299009e031802700e6000c04783f501b600a40f984ed0851) (ReplayFast.packedGroup 6 0x55c0cb85610326089421d8c3a9e272edc91c8aee9e0b238c8964ef788ae17e276ac68f25493a4657d800517f53a063c087ef1cf600946134e7b963e001464a450b9ca2142ca4d4e2982ee05e401880e105c5355e5458a81004a2a1a6a3cbcf17962f340128bb69a0f1cfc438491181322442651c0fd1f5d24ae2cd9478805b00b44954c9989464faa45bc609116d037639e80dc9073174c41c41c18e8a1d0c18d81c1063131ce38b9142822f045c97141d580d2075261dc0651c512fce38f8ed480ff011403f44e38a6a138a495c02112552cb619090f0946b28d464c4b1781ea341a3d1d0d70f4526ce58b8b2c804b1c6c0124953912a24ce43a88650bee44b4498d08911c7115c331c26d0bf310c43318c3a88b7116c2fc861a8d5b004485745ad94da3e6c53c4581967e2e0c7cd8b5e8a53161c2ca8a0480230f9400844af8d0602b44994455a5ca41b2174c4550de6194216cd0091dba12a4801411f8636047c18c42678862525c08fc36505d103fe80f8ffb0d82409a008c3e101fe0f4c14583f70e1214a434190771262004493b82670e4e12441da92970ca2006c37b8f911529029617580b51e360114a1e80a4802303fc294828b07ee1a0c83b893104ce0ed416c83d325764e54175839f0c5e004408f42d985160dd435694972851047e38684110e62224c8268953095e115c2c0401181fe0a2c1fb85290d0641dc4988267076a1cb42d78a4900221a0c08f82d918e5047e174942922e64d3c25e88e30c9d004607f83d30e1a160c397889b0f021cb42d78a490d060a2c1fb93950c5e10c41a0831900220d2416580b30d8a028c0a486851e9a00cc08f811b0c9e178c2d6848f086613ba133cfc104cd1ab678e86ad05d1254e386872d1efe27fc6388ef714451aae7b8864e8d3b1b5c0f6452981fe4e5414589310d0641dc34e927713660f4c3968bf305d60e7c31784110a5216442574537a3ba335c44d44af9fce40547e9902504a20cb4025827b095e0312294c3f7051614dc498939524ee26cc341907704ce0ed435589530b6631cc18c80b30a5131ce7b882e90c9e03441b281b306251aae34190770516525c61d88fb06ca238c9c6452985160fdc1da868320ee1c2421889530292249408d86ab24423e1432742678d060fdc38482670a52230a4d9c68307ee1c2423880b300ba0c6413383b48d3b0f4c9ca872d17e60a2c1fb82eb073e16142d88fd31fce094434e90251366012c1da827b25761f347c6910921d2104480a469d8e5a16142d8828b07a64e545f984570e1a1a742c0801f00664afc49649b380961c241cf839704ce0eb40bb8ff51ea23e340488253021e019c13d87cd08b21daa498c28b1243098c16083408d57388c04580a31a3622d234ec1770e1a16042cb858b1466483451b458188223e347f3901507763b349fb8b988a6f19f41ba8313009a0c6a07fc26107a603fa20ec67b218a253a07fc3e507c203fc20e87630a6e361486286ad0b021a1435583d90b86248478945818e5a160c51189ff0bd2101449845378ec61c9c33d8d85218a1db435686ab02c6174c76b8921041a082ca3592211cf6420c29b8580883b03fc3968a95083a28c42d7870d08221cbc80a88951d9a219403d869d13662fca34ed0c5181a3e7434e88c3075a0eac0418c5988d6018605880608d3b0fe474086fd0a7a22f47de8fda883b43143968411083a1a742d98bf3202a3b3439a889510ca26ce8978c59080a2f224b6c70928464b44669469d88221c9c86284910d3a1c0437f8c731d9e23de231846b11ed1a763938491252e1a7400d88fb08c63b3a34ec72707f20ed44b6829123660afc328877b0dfa355c9bd91af0b01107639387090e5a160c59489f91e6e12443898f23252e3ca4136829120ae17cc2fb894d19450ef67db841d202903fe1f283d301fe26cc1f08f0480231c347bf872f1126424c4058acf155e2afc4e98ad715163a440ab933722ae10143b883bd0d3a1a7c6a3822500213c163868f7f0e5e225443a8629184e2e6c61887738e5e227c4048893241a3b44230845d071e0e445f589730ee64cdc8ab930f0d3a351c8ec4ed18bee48342a08778936703fc4d94e91a74a2b5a4d9c70d0e4e1cb460f8a9d184e30544d9849112ba4e94618490183023e3207fc3d301fd0b4e39f90690a6a240207fc0ff0e5a25741f0859105a62e642c882d30e1a1cbc44f880917d226e458342d3a14e225443a870d1cde1a247278ecd1c324b041aa905506a60b4a740c73f07f23a4438487030c1e23ec1da896d1aae22f2734c2f9246a1cba6d0c4951e4503fe1e980fe82733e5c7a88fb702723bd22eac5830be228c207fc3e107ca1cb407f85d513fe357c70c8e6f15e9357e5cc872d13fe2e2c6a1c3531c9d17562ea8e19265239bc58345d58e1a1754638872f113e20244dc8be88bab1c342ea872f112641347cd8c411a85175639692f9144503fe07f84910e4e17544d98b910e4e124407f85d50b323c8c94b82e708221c243898d5f0e5e3a0480a88951d9a38644328e6925b20b241658fdf012a3c126afc4910e4e26cc2ca8a068bab30341fc8e910e4e124494b8db91e6a17549348f9d0dfe23ec6d083b5039e22f207fc3e101fd3106389872f11361e0444a887520aa17dc3448e4f18824e3a07fc3e501fd2dce34492a481ff128c54b8a7d0e1a)) (q (ReplayFast.packedGroup 6 0x3da47818f9307263ac2052cf0d0e5e22543968f1d14921e6c2d78fe70c523e341dc8c8d0a5a055c4458a530bea2932012c025032a029485780111e1a1cbc44d8781032e0d0423680051e1a1cbc44d87810a1609f45ea8d4315e509f62fe827c88db3c3439788950e5a01442364341832e42bc0088f0d0e5e226c3f7889510ea02940ca86811e1e0d0414984291aad0d065d78bb1293649bc1a482cf27e5065e85780111e1a1cbc449909311361fbc44a8865014a1cb40ca85b1032e38dc8978bb7179614b485685c321de2f1a0cbcf0d1c6e4e946a34005975e2bb40028bb0814b06540128197215e004405283410bb63e6c60445dba092224c849889b0fde11947cd8c2c88cb14b43898c428683412444d87811d222fda052d0af014a0a4c824889510961a041a085db0c4e115c37f8dd1025a15342968a908853340c3408f108683340c34082931e2102968578011032e0094389872d032a16c471b93a5014a0d0452588d119210d0671b90491d02226a052c39f2092226c14580a50682234421440a59fa6525c05282c104a23f9a0cbc72d032a42bc0cb866300a21192331c713032a198c71b93a5152d198e85780112092224c849889b0fde1c4c0ca8f09274a308c62b8c028c5305dc0bc80311f9d119614991890be6412444a88751b762a521c8d1e3104509f634b8e38832f42bc39681950b620fdc145867d06ea0c6c026878d292e1c241fb918d152906560128195215e0044786872f11361e0413e819707222a1c52e800515150e460cb827d215e0044786872f113606541fb86831f322a1c54583911509065e13e8025215e00440ca819708c9142e5dd8bb9000a2bba232cf0d0e5e226c3c08ae908ca350c5ea4465800a2e6a0cbd0af04fa0044786872f112a21d40ca828b032e10c410682cf179e49bc5e5427da15e0044786872f112a065413e846508db21d454385fd1b762a0a232c195215e00447cc83f91e1a1c242328bc717f22efa232c67b0e5e225443a93f708ae13bc2688017262a13241c7c685127109f6786839f0e5a0bac1458a4906ea3c742d7879b1fa63f9c800825106420a9c3eb87bd04fa09ec23093f6841b41542fb88e327ed06560ca8025215e08341c78f990022412444d878108522aec55f800514c910a61fb8683157e2aec55c83918d0e10a21c7c025032a42bc008820d1f320e3a0cbc2931a061a040cb438fa092226c3c0838f192a32442858e7a871f412444d8781112a21d438990550bee4fdc13684570bf23024602800515f908368578f99002206546019049112a21d4389872d27ee115c33d84ef09a2005c98a84c50d0a36142d74195804a42bc0088195239608347cc8341a092226c3c0871313a6273c4e680051ca2526c82a89c1059e0d241368340841b3e645068a0b0bfa412444d8781112a21d4389905527ee115c3318a11000a27620cbc4650535065685784a3032a3e64012801112de08346114195832a42bc2518f99032d08362969049112a1c4c2fb93f708c2222c2a58391071e30ea0cbc713004a4124008889b0fde225443a869b08da18a4663871302ae412444990930a5a157c3b88509113a1ee49fb84610a9608920cac4a3209222743dc90af0e26055c44990930a5a157c3b885090b8604e40088197153104e60ab81950272506c7c641978e26055c8248893212614b42af85c30ee21424857889d0f72128c2fe83cf070e04e454a9049112a21d45248dba8273055c1cf83f9032a3e340bc8e1b257e08341da82c90271065635f872d0b5e1d8c0ab85ef044208c40cb819502f200f47c58fff19ed11b60ab9049113a1ee444d87810fde1c4c2fe869b0d32001472886872936191431c835700d20a8c74491fb04461f8c0cb8195232200f47af41258cf60d6c6dd4025a4ba1cb4397889510ca04942368b9f225e29fc5d28a17173e2e8492e872f11361fbc3968ba7004a01445d5446d8e5a285c396925d0e5e225409285b111361e043f78865142a30dc623912f188a1cec1cf82931306312c2368fd293070a4c4c1867923121bfc14d8aa2942b497439781251126424c44d87ef1436287c50a8c578a5a310e2fe83cf08f618ec1dc87709437049439685b111a3055c356cf8d02f24afc417820d1ea23bd40c58fb685370a6c468412597161ab40924a1780220fba092d0af024a3e645f38beb28e62f9239dca171d8a2d6a236c5fd0d363944343949b0c8a094c32f80fd06b21cec13e4125a15e3e64092435b8e1239aa092c35b149242bc3b1925d0e5e225443a8be70bfa049462293f708ae1db433d93791b7636141b682c120b6005c28991b4824b42bc5f38a0102ae17f492e872f112a21d46dd870907f211b4091c17702f24afc091812526f511b66bd918c86b71cb42d783ef06b60a4c33c85db08da310c7c68a1b130623445514a1b82ae286a621c29323121bfc1cf84a302f2386c95f820d02720ed4165932486b74974397889510ca315c1ad8457225a31521adc72d0b5e310c39683ef204a4974397889b0fde1a6c1ad85fd098a11cc00b863b0c6e40e432d8ff51c523e341dc852d079d0d6e1cf86bf05d60a2c1ba8f1d1fa640043cd804b06b63f9c3fb82a3232d254e4a9872e9e0b17dc782422582ae065c0c98223044a444a34cc5fd0d3211fc31b469b8bfa1a6c8674c3b8e5e22743dc88932126) (q (ReplayFast.packedGroup 6 0x163c389820d0e62227c4048893209a08942c046998c52163c008820d0d324c2c0ca46998e264e9471b4629841a065c3148f9b184d18a62c78713041a0dee1bd87308b1f3064201c1971699056e201815b078113960b186d0841b172c106426f8196035c1c2420d8c52139410680110e261cc444a88011d4a163c33f826f2341163e38987311126424c44d87ef0b1d1a4e00886878c8a4314331c6790c1251ac6c28d810a26058c93282330b9e3b5a322c76328a918a62e5820d0e261cc444a8aa9241a152c8d88a6c8b1f2a845518465155513961068aa684473e2423486791d39083600883e500222f8c10687131d4a4e5c397889510023bf433f842917d613941e78223168e1c4ca0744e58a8614b484f8b5a841b00445f1820d0e5a176c38993970e5e225443284e5225e2f92285c2170b1d083609681430e261cc444a8801041a427c2858b5f0a5a17dc214888a841b1c4c4008875213e2d7c5ad85870419176e11d85a70676386c0f6874b055d172e1f280118022172c2ed859513f9176e2e585db0e262884398889f1012224c82688d911b6101485c86f90a1a4c3c20980f9064a07f487d45cb802218a42ed864513f6270c2c889f313f21cb44ff858313ee48842e58d9903ba17aa322d32f002118a62ed871300221cc444a88010c5216442a3909f14063e644f546298022176c3898731112a21942a2912d1415176e2ca80108a172d6c5869103188914263898731112a200484f8549241911b6398889510ea17dc90688e320ad10a61c48b4687732c1c4dc8c30872744340284281880643ea113d17311924d3a052c457025a3762008c0a500222e62012c67924561d8c86293bb28d636046c286090f520e04289803701ce38149324011814a42bc0088281044e00945438b911a6613446cb4281814a2a0c113c0a5044e0a045c5838f9736350c70c8e6e850342bc052828b0852429c44a88750e1a08345ca4227814a42bc11383f90e12486c8c642279726029614080a5044e1c4c3978893209a42bc0088c311f9a30aa113c281044e1c4c397837b913e2024449904d0449089e0528ac9014a089c60e83f90e12463420887b11c950a060528be8844f1c4c052872f112a20045a992c7141d04e63b18c7c814b04e48578011014a04bc38980a5044d049638988ef11e22aac55093f90c8a1a6ca4392510816147c96540a5814a42bc1498011027246242f98341024a412444a88751b760a02092c0a5215e00441a0829323121bdc2f981390e262a9c3978d6702490d066ca8f0e84df09b48df8a6c827309bc7cd813904de42bc00889bd185909f68ed8db684df1c4c09c82278e5e00942a790af00222fac111889b0f021fbc44a88750e2617f43438c7f0d36191431b86390d8a0dec07e84fb00d6089ca458e6e84473ad47374139814a19e4857829323121bfc862829a814b029409c8be50446004413742238e261cbc44a88010b024b1c7cd8a4e8273029409c9049112a21d46b58f9b0e261dca0cacf9b16a904e60528c4117d5029609c80a5032a00441118aa8832b1c4c397889510020652052c139014a1c4c01290af002209f49d282811c6e1d8c7a98599260651dc1224281937a2b1a13ec7130bee1cbc44a88751b762a9a09cc71302721cbc449889f209a20245f28c19044b1d8c33d8c7c827342bc00881390ec63d6a09cc7130e5e225443a8865225a115c33d84ef09a2247498a40a5827202948578011044a09be7cd8cc6844b42bc1458011014a04e41ba9497044726f45664195a26e427c53940a5827241248578011014a06540974197a092224c3898196827304e4111801118b61c4c3978893209a1a5c7668e7084471c4c3978895100228749638b5e82731c4c1118011027208946208aae8273088c1458138844b065439741398bee1c4c09c4223814a1c4c397889314da065e1c48ed0832b226c14583f706ea3c7433e879b0fe60e3c16641398e5e225443288751dee44b2097cf9b137a2b4a052c71312a5009685780a5004a2a241fc801117a63c34384812f15ea2f0c5e4873f231a357c5eb412f8516525c1a4837517ae1a3c72340a5a15e004478680250e5a1cbc449904d014a04bc64b8c49032a2af40288340825f42bc05280111e1a0094397889321264134396812f0272294c0ca89d100a209f20cad0af1f32029209cc72d02ae3e642d886ac825f004498f8c630ee211ec7cc8c3e814b42bc0088025180e02941c9872d0b62234460340a5804a283c01290af002202942518be9073e04e46128f0d0e5e224c84981570ee214b42af850900d6225444f8809113a1ee444d878110ca2c1c6158c3112e23abc8fa86931df20d4c82392a52116118413782250446107c839812f050104e685780111e1a009439788932126055c3b8852d0abe14242e184a3113a1ee409c8a9a814b42bc0088025014a065464b8c6f032e324a0cac025215e00440528195072728ac5298a4d032f117c23a4195804a42bc052872d0b62055c0cb40a5804a42bc0088f0d0e5e2fa4449904d014a065464b83419f9a326a0cac025215e0044786872f17d20294449904d032a294c13ecfcd14ad065601290af00220a2c786872f17d202944499093209a055c3b88195032f2a6c14584310c523e320cac19515a23f3456b419589461a0c05a843109ee1e6c31485250986) (ReplayFast.packedGroup 6 0x1cc444d8781000a4104344869717a90a0614082d39de64942121c125002208ec09e81271c26050409d90590486009214bc025024a3a9400840058b2200145cf42818b222ec2121c8df0c56119c4ac8036844b0494008813d0b3a0064a228b90828709b417c413d803229f401281250032004409e81430e1a1cc444d8781044a2e845778b73177508963988893209a00642c3838f1282250c5d58aeb24a2380472785c70b8a0d341aa8d4a8287004409280250e5a160209ec23b1c260fec096813b0282416446f8b8f0b0e14b4a309020804b172c0128019172900960088019024a00942ce813d172251140a18a69247229720a1c683024e14dc545413d8272163c59e923915e100960928019002204f4012889510ca44b422b845f25fa38da09ec019027204f43888a80827b006409c868305d617dc398920d20ae22544498457009621d422e8ed114d2239c1c69441032d04e6386846c824b00645c940258e621c44789926a803300441f28139004a00643898b530e62227c4048125028604f453389b915ad050e3898731112a20048df826d113e20241dc872d044904f600c8025027223fc09e8663002104f600c8c1c8273172c00c802516a63094097d239160d049600c8be8804b009400c8a9a804b006438980110e62225440080251c2608ec60e4025825a050c5d940198e2600943988893209a4a9c09c8a9d003204bc0088125027200942a7858f0e261cc4449904d254e1c4c398889f1012224c8268b2b1352269c202930f23da42e437c869f06a20a5a097c0250e261cc4449904d02724a9c60f4125824a04e438980250e62224c82692a7153904960978019024e004409e8143024904f60128011003204bc09c813d0b1e049c39f8cd10e5a1da209ec7130e62227c404889510022604449904d254e2de2097c01902720094008824305021c4c3988893209a1c2454a84110b3a0da40618487241a3b4499580b30a960e1c0978f43152604f41694281848604e401287130e62224c826828106d34a9c56742818e261422121c139004a00441f287130e62227c4048895100226042368893209a4a9c5c1413980320044140824300220dec09c42818022009409c80190e5a0e4c061841304422a542ce8dbc832b026404a8318827300640088139032a090e1218a94832b0a041fc8011028600640ca8c190e261cc4449889510ca422413683b5070e3b42140c0110032065460c87132656100a121c67b048504e633d8713004a1cc444f88091126413409c8011003200941408a94852f07f475642818e261cc444f8809112a20040ca898108da0f945bd4125852e1a0c1da81250dfe49f2092c2971a060ed449686ff1451009600883e500320044012836905022a9c214867f0a9e1c4c39888951136224c40087ef0f0241347528aaf14da46fc13691a1024910a63898731112a20045308aa9238629b2140c01917c600442ce80250e261cc41408bea86d300941b487130e62224c8268aaf018638021b4c01100320da405a8127047607cc0968713085242cc5a343698e5a009400c8369189e049c39f876919a10da601283690e262aa4284d20d2656152c71385ac86d30064012801106d2167405a87130e62121c1408c5e890f483422b8fb886d31c4c2ed42238bee24c490640258032088c1b48487004a2a9a243c01106f60da6111867b003200441b48aa7048716746de944521de090c2438d5886d300643898011032a1cc421488931da23152111c3690c8a1cb41b4801104462a9a1b4c019024e19ec00885090c0216746de876321de08cc2e185d106d21b443428daa8c03004400c8aa70e2606542edc731112a24cc62a41958b3a06522c7c59d17fd142633e8099012a30e418b428191264134779929c841b4134953401980220f9400c41979ad64c546b1832b25290066389820d0e62224c8268011032e00642848b6d0b1e0a042c8858716c90a067c482808b1f160c11d85871b7a4a9c5b84509803211963898731112a20041e7c547213d065611d8dbc8033065c00885090032065434385ac85031c4c39888932126226c3f78ea514e229bc2328a74832b00640cb867f0a120834008817d220e09b40ca85db0c0246843898731112a200484f9107079e0a042c746018cfe169c7c4846922a613dc00b91a7098d176e3898731112a200484f910705d64e541e7c131008e1c4c398889310160e2499e86190a8646b41e786010c0625bca2b458f8e261cc4449909311361fbc55f8ab508ca2b4a0cac019032e1a4c28440198a12065c10680110e5a00640ca8581a616014200cc011032e19fc30c8713041a1cc444a880102fa0e24883909f04da16040988543235a0f3c300860323421c4c39888951002427c88380471126202c1c4933d12de00643e7827f050230b22c0c72d002214243898731112a200484f812d0bb601440cb42818e261cc4449880b07124cf444f880911361e0444a87eb1baa3be49528353208e03ec346868b05021dfa284cb4d032e19fc883826d0a12468460d45098e261cc444a8801213e224c2fe854323e50dee396822384460142112c7d500a1065e0088197044a0dec2c38b6e86f71c4c99542258e261cc444a88010a12427c645812d044a176c7c042258b2231b20cbc20d0b1e0894535819706f63e6c567437b8e260dea112c6290d32)))) (q (q (ReplayFast.packedGroup 6 0xed42bc87010df61bd4012867707f20ed437d9095096a22d42d885dd092a07cc057892c8adf008c1f283e707c21c241d6858f000a10442bc88ff0c0115ae30682b328b90ee631583e1077200141f283e7082215e49a58819096a15ac48e88e70ada15ba315c02307c20ee41f283e7075a001438484110af22654300d34b0a0e23ec51543b980460fe41f283e707c21c242c790950c020a1414882bf075618a42e8858507721a2a300c3f9076a4254030873a8b1f0eb41f083e70af2183439e83e50e1228aa2b1cc61080a2f4229ac21f0c920ea64c882cc86274034561418199e2060474942d98c1a1cf43d0863f0cd1008e16c80230a6a22c41d4828b07ee1a0c01683b50626047c160805926d627221d4c2d9004614d41f0841107ce0f9431580c3075216c45098f451dba2b140c085691ee90ea61f083e707ca2adc061841102be4054010829100b2180417389be85b314d41f0841107ce0f943158ab7018615ac2c982d907ce0f9448e90150ada15ac2b788e68047183429a83e107ce0f943158ab7018610444fc85630dea0e541d483ab0b1e19dc830863d00464dac46840238cee008c02c8ccf06320c6c1608fb48c7b141c16c891d096a15ac2b685dd0b95163e22584e1158915be2c781811db915ae50b90028ac714d44c5870907ce0f941f0862b156e104406185070c1a28ac33a89f90a6a26043468291199e0ed426d874b0ac616c42b58a1e8ac720b42f4879d20f615bc381453591e20bac38483e107ce0f9431583b3075a14d455b84110186090c48e872705b2125ca1483930a0e18bc25a8a2b0ac6190431e82cd11de22ec1b28991197620c47028a20906332d4344883091e30f9c31583e10e120f944fc83b3075a2adc20880c30486247416c8507145619041668773029e488456245358822030c48e87270a0e183429a462b87ce0f844ae83e50822030c315890107c20f9c1f2895d149a1044061862b000a27e43848a5107521f8c80a85e711e215b44684a518c1a1cf438490150ad62342526c70907ce0f941f0895d000a1cf430683ad048628ae25a88b50ad616c22e8c5d10b6128a679f8ed903163e82510c683116213dc05980368e231c446654a1f882215e406185070e4e0b64669801f22422b1250dcbd902ae327229ac7030a6a2b12062c251270a031250bc45f14a1197e80688328b97197c2e58ea2942b0fe439d8059005127e61f383e10ed20f94384841113f20fe43f180052696254a4fccb290b6627ce20889d1818640524e6ce670d95139635484e48f1b1e749bc477b9bfe1e3401a877a93833b3422f89bc937f42347f749bd9d6a4d2c7f58ecd1d5e1c342cb922e93733d0c76d9017201e00f49e846d38da613ca4d4d477048a17c24d3d3890709250e29280050822250a464c8c909e5268e20880c310312656002897e906720cc41849838b0a40524c0ccd308e21bc434649538b662ca480a4943a6962652249cdff0f1a113c24994349283395c2b585ea9273021c4da493388c619d426f84ee9263388c46c491d8b0a24062d8901491ff036406b80050d7223ba478cedd1f4a3dd480d8f448d1710447f59014805f00bc24a868a91df026c04c8411137e4d2c80646ad997a32e435642678516099a473cf411d3e12cc79f4819a012206480848e38d4e313a309c6130d1b465434648db81a2034c35d477b8c261dea174c60f05d1236619c8384855314b415446918e321d647d888ac89631a445ef44a7a902129c81184ab2039129e25884a72059234676e9011095a402245dcedf200a12cc809489d8b224d2a225c67519de112c33345dd8bce1772438ca23080a27fa422c67509ed146e26d851a8bb34aec6bb85d91ed920ce7f78ff905de3c52411c0d1016d206625290028fc71cf443847cf8dea36823d8c0e51d511cee46191950e751e3624d914f1bfe0394134477f98d6183499c86a51fd11dee33891f70ccd1dce07080cf07091cee37f868d11851c463448cc88d5b1a3c65b469f90321b7c30e469b936a193a337c2e108d9143e287866e8d330ffc3fa469381ce123c266468d89be33ba345c9250ef61c9c31486879f5233fa33ecf37237a2912201cdff09e1057e20184b4822b04540af4403880611c2331cf5112023bd232fd1551e5d163e2c78eb08c57164c45d46298e7a183425b45d18e7a1c9c306856b0ca112de7718c7b006d12d62e884b7096a12c477844b79dc212dc81146018b2627a22edc4ef1bfe22d22e8d025207612cc77a45cba07a3ac22d6d015213620ca2c7cf8b09663dea2c0cc811089142633b8c82890f1e7491e866e87730ee477a446da5f619a2225c33f05c1110e334866b013601ca214c05d1d4d0ee61dc8f508807110c41643b983021ab21c9c033004605221c7c2fd24a90e1e128938527d10dee82090010d8240ea1b4c71723dd0a5e07289a28503117c29690e48487017477f80330291089639f8cd082d347e4398413d90ca21d489692ad2629049638686890cbd0096a4b8431066632ea00cd1a51cea481a008d497221645cc9a7825d11ea4cec8994005800a00645cc400580320044092813d0b3a0a5c002844b172100160928011027a0a5c00c8225004a00142ce823b0cfe18248ee8893209a0a048d082bf058a0b244198169208a3a62002c243024a004409e859d052e0064112870d0a4a) (ReplayFast.packedGroup 6 0xf949ec88c3076a1d2c0948087135228c44e841298cea0b3483581d30baa13cc2708128829f1c9c2488651058613320a4c023029218341f086751c661e8432784bd098221140e982cd0522208c73041498c1a439c71981490f421bd47da41499d2e00ac30683e50d1a45dc8738e330f423ed43278a2d0292398445e80e122024db20a4c02307ca0f9c1f083b50e96052433a8129234e12fc27b41298cea0b343b9938920d605e42f88a3c81971c242458d1b025222f2062ce9f1e823d1c79f804127a1012676e8fa51f8a26747ba402b805604fc0a283b1075a0ecc306802307ca0f9c1f087090cea1f8c66e87691266006c159826b05be15ac20880c5070a01247b192bb0196130c0d988450bce178c34d81e1043d032e33a8cdd025a18340658457097e194434d870b046217ac2e1814f082240549a584b10e6614b43c140cb8cea13142778845210e11cc88d81e50bd6170c065814fa3fe27fc5118529189a0d4c8b240cb88220dec80a934b09624c4c42940c58cea033c055909109e61384792402b8e120f9439e860d004600ac0418ea70de631e46d9872707c20f9c06284c30822030c0a49014818b1c241f2873d0c1a008c01580831d4e1bcc63c8db30e4e0b0c165808707ce0f8406580c5029227cc0d9864f13420aea0a4c5291589032e05b884480931834159826b05be4af2015c3e108220ec41d9860d0e7a008c1f383e50e12012402e8429029231e439386750056046406584af28220b6c061814f097a16bc2ee8f4d0bc6087c07389b50a35053e393841109461334321814f0a52284c2c48c0a829f3b6c8078fc3202e140481540cb87ca1f0c33a87090e7a183421487270de650a41f383b1075a0ecc1f0844b05b2136c16687e30ee64e1c4d387690bc219a445c86850b06027e06190bf158901261f2839307ce0f8420883ad0766008c26484cf091e12442d792bb00921cf433b85dd20c21c248438f4d1aee14fc2f1853480930f9401184c909220e4c1d683b30e121cf484388450a7e48c432482cc804b3dfc626402387ce0f84011894313f200941fc83e700460f941f08049009a0b2404f81f303e20ed4118823f1c5a022c0298988813f013439e8709075a051409f81ad0af2022c4d880cb01a64c6c03989c11032126c4a0849e809327e401283e700460f841f2809f12ba01240b9828b029d05ce4ae873d07f20ed437f814f0cee0c2c20883f911a220b47f585dd0b963cac0f6414f8822115c121404987c20f9c011895d07ca012204fc02507ce008c1f083b3028a04fc2bc809f1dfe00b422484df0ab633bc46d879b059a089c46c409f87ce008c1f283e1009310444e080be804b0f9c01183e112860f9c01183e507c20e7c012895d029e013416582c9058610441dc804908ae014c0b989bd011640247e28f151ff23f6446d8251270a08ac80c40498822030c7e28f451e2a3fe47ec900300920bcc077825104f61f443cc809e829f0f841f38023004a25740a7845705ca0a2c1fb8677076a104437f830b1e022342185cdff111a199a172c3e107ce008c4ae814f07ca115c4ae8411048726f44688173a62e19d4249414f804619d42ed40bf9dba400c2599010804b0f9c01183e507c20094026895d0486100c4d1402587ce008c1f280bf05821e6c0128055018a257405b88db0cea176c275866a818b19dc9f940bf87660f9c01183e507c20b3405f9231061615e4121816d134502fe1f2802584862112011c9f907ca0f9c1f0862f0046013416582c9058600941fc814f000a02fc1da84112696519c4e485170d720c747ec8ff91f8a031478a40bf809a013c04580cb1c4623ec327938d017e13c20a7c3f9009a053c0f983b5212a08c411f89b528cd053e0268709009e06b41d6813f011617442f88749217600b4369402587c20f9c1f2802305960b241618025000a053c9a5841106260ed41cb946702ca388c122817305ca2752189c3e107ce0f944fc802305960b2416180250e960c4c029808b020a388c2f789990be10c4e01183e50ea2013427b42e59e8a3dd40bf8fa4829f0f841f383e513f2008c16582c905860094026804f0762022c06880cf01a64c6c71184af0c9e0014317934b029e0b94189879d0cbd0c4e002934b145a48842298312804b013401283b987ee3f42012c73d0e1200941dc87010dea519c3589373009a18bc2088657018620ca1dcc73d009a1c241da87510772014c4c043b9877210442e880c313050ee620886570c5e1c9c06184f51f6a20ca012c73d0e12013c1d6808b130215e406987090c1a1cf42e883931d4e41ec25340238e12008c1fc83b9051615bc1da87010df61bd401283b90516008c1fc856f076a1bd44fc90950cee266ca4b8e13046226421dcc56f0772008c1fc83e507ce0f843008005269610442bc850709d20ed42c7896c89d31c244fc802307f20ee42b7860107c20f9c002934b0822141c84a83e50e021bd41cb862b0b6213a4461936b0d0e49da274c059259200a42f384e91a6518ae4c183970dea0fe43e78471215601647958ce3005118061dc856f00460fe4306868d092a4b44238458f8e4e0a442d8815e8adf0f941f380230e12051409f83ad07660ee40168eff005e16c41f0815f0af112561cb83950dfe0fe484a844b09c228521dcc02307f227e41f283e707c21c241dc828b0ade)) (q (ReplayFast.packedGroup 6 0x39c2ec83b4801f0f8420883e7007200149a5801b04c2003a01cc90f001d008e8a084e12869006e6668022801f003c1f0801b000a0f9c66684112696008e29290188037003c1f083e70036008c01c934b009232d40148ad88093368c455886518523abc22b9173153d00e656a8cb1005313849a74023801e1c3400d828b07c2008c014868f1026391ca4c80c280530f84007801b05161c3475a87310fea204c44f85c30d0a2024014841f0692525c54c4029a91a3142011c3e1185a2fac01184051735008e40986a30fea0bac1f28a11173625d44b985951d8d006e1f3800f07c2006c9a58c2f186a368c34788af0f021b145f683531615006e1f3800f00460f841f2801b00523b3475a8dd708e9006e01c8c0f00362e442028be080371c3439883f908221c243fa88130b861a1402486750fc6156c3b490e3195e47d423a826d08ae211427790bb0162136c39d83b5027e006c0f081e5088617ac16f859901ce4aec10f4049913e2024449904d1b463144024841f06a62bca024d30f06a62bfa01cc039158a19d4270946501a2236c13440399526030c014c7f5102600962e186852919003e01183e107ce003c01280cb11fe00a41fb828b04ce12bca4b8431016a4d3c010803105660b2c1b2911b1f72193c3d684bd21061bcc93f869280530f9c1f0800f019600941f280052696104401487090ed216bc5188e451d8100be13186aa805702d42318fb8805300941fb828b001e008c1f383e10e4e124494b802b076a00a447f802e8057124439383e50e020e5c4e48fa91d2900a6011800f004a0a2c1fb80290b32124449083e707c21da439383e50ca2193c37e8165062a115460091ae80531244393929707ca00ac0a48967076a1f1c05e402587c2003c002802307ce0f940308029082226549a580cb0072284c1f083e707ca128c31783b305920b1415f8f57004a4bd4283826d000a16bc02486850eb222ac45688b310ca203c4048083013e132422b861f1ca61b7c5ec90811939027e1d583af0e12122c68d88bd21fa4142041c00517d901261d782bf058a0b241d983e50c9e0d1c247869d0dae3cac2e54025804a06ca01cc0cb07c20f9c0078005269600a416484110a0e26541d583af057e0a4414283b304da018401183e50e1212447b184b70c9e14e42f9868502ca388c01c85990ed2092c264947120b500968ff8a23004a0d4c0c68f3a8073124481784cb0b86115c3ae91790c3d00a61f083e7001e001401183e5082226549a580cb013e00e415982c3056e020c0a285af07f20ed41cb81770e02012474a84c902ca388c783943f0b7600a402c91491185012624786d7009105164ca801b09164522041c3f907ca1c9c248802f076a1c041cb8f9f1d2900be1f28709075a051409f802f003500e61f083e7001e027c2c180cb07f200149a5899500c2008c1f28083076a053c0968145027e23ec1668f6300ea130c2608a1325ea193c34280390eb209ac0b9801b09a20ba20b9c8ab115a21d43db93151436064a04fc0cb07f20f841f3800f000a4d2c4ca841100460f940b982b305820b0c3c381cb076a0e5c0a481771426027c8ff8a23004a51441a9818d831a3b4a0e5c01b091613320b9c3e107ca0f9c06583f9001e00149a589950822008c04183b5028a04fc7b1814f202a47fc511802506a63fe20a7c3f9076a23ec9c5893104d63c7c32741298d1204f2041c3e128ce2724711848b11b2230c04182cc81970f841f3800f018b001454f40bd8e4e1244a1884cb00ba249204fd369224e3dca030c0050e22158c6658b2f17a231848b190b88057124405e857f233e461c28c8f78801f008c1f0802b013e0fe484a800f05160ed420887010dea19dc4cd828b0c1a525c21880b511ee0b047da8d40801f027c1f383e50e12018414283ab00560fe484a82910c52003c2d78583059209b4306873d0046128c1f0868d08961f8c45e84e10bce07cc0f69051013a02ac27581cb0e0626d43858e33059e031470c8e692695031620880c5140e152c514400f8e12018414283ab0056027c1fc9095052218a415f82c5059209b41f084110c1a1cf401184a307ce0f9422587e309b61da426784cd09d607cc0f882210dae3cac0658347059e003c7f588710cc5003e4dc91ff14460094007842080c3008c04f802b0c1a0fe41da8397072a1a3484a8495006e020c030409f813e19dc011828b00560fdc1da86f513361c041f0841120c21834094814f0586191c47b84c8829f027c145802b07ee0ed41cb80230cee1bd44cd839507c21044830860d1392122c01b808307ee0ed437a870111ee512a0a4c6f509223c8a094c09f051600ac1fb83b5072e0e5437a90610c1a008c326947f058200dc05983b8814f183471987a10c99027e094858302921ac434283e107ce18340538e61013d029e01181290cea0f9c1f2802b029e16bc0b98cdd0c1a160c0a486af0d621a141f080a7059a1e8404fd3bf013d05ce8d384c309ed029e33a877311b241ac0e980a709e61cec27083b50bc235a20a7c60d0e4e124494b86510586053c23584c8829f19d466e87090e7618a2094c1490d621a141f0860d00460f9c0a781291cc2030c9df817283673f5c7a18ff71db63fb401e81331f6505ce4098ac4829f0b0c32384cc8253008c01581490d621834346867519ba053c1f0841107ce) (q (ReplayFast.packedGroup 6 0x136c9a7412f80b201b405a868305c901b6036841b025e4b741be8392825f04bc5a94297843a08546ba42438dde3b0a067c141259101b6121805911da033c03683950dfa19d42708db303ba13ca036c059047a08bc12192dd072a19d42709177277e112c4da8003004250d403685bf228a4452067c8ed04864b7433a80cf052e221419e86fd0dd21bc430687a3110e0e5c335433d867a0a5c02c83950cea13848bb83af136a50d2067c059068a0e6c06780ab07d20de21cdc059068a23b41cd83e9048601641ca86fd09c236cc9a481cf06f202c4039439b8736016412183f507d201641ca84e122ee4efc22580030062085c95a439b848601641d5839b072a0ebe27081cd0b7d0eae37e8da7072b0e545ba439b91da090c96e86750736136c277866708ae26d41d5923908ea2c121d5c47516f90e6e33a80e7289e0e5e2708b7509c20e5691c8b2686f33efc9bb811b273e2624827434587ea106c3f1843724c20b2c1f48dc11bc6392467c81fb007e12848e0818b1af23534795811925690ba62d98e7e8487016412180b50d060904172c3f507d24e84641424380b2090c2c1815284870b9420d82e904861cd444a93b307262c1a121c05905d20b9447282410ece0fd45a98b690b86090c2e685cf033e1a645f842e980b21d9c33a908f05d20cf43b383f50fc609041a292611bc50d163b383f50fc62fc41658cf9048237041f48153232626746bc433d843a106419e83451c650ba65b4805885cb01641208ed70cf60dfc6e4911717e105de1418176804b42fc01288a680b3003c02c41d1a01218d47ec40dd8692360202cc05914d629f406e87130e62227c4048893101641345468a9d11d63f34174405980b22b0402c870d0e62224c82680dd000a0744541829ba172009437c41d181ba2a9a02cc70d0ec60374002867505ca0dd4368868500b21cc4449904d154a42e45c840ad913e2024449904d167a31f45ae4059a18a1d8c33a84e10536421c2798059015a0c2418286d1275e24dc0e886a886832bc463e8b0e85371a0c2708d070dd61ba42dd85c122ee085c6d686a881bb003c06e836b07e6477444d868319ae2254400829b07d20d0214dc3f30d060de414d40dd801e03745a991dd112a2004544909f07d247a21c9d1dd112a219484485f711361e0443a8b0915ba1a24957938f04e24b4c361437da3ba2254432923916a617dc844812516a90dae00782e481bb037454a43479a0e1bac18ac6e90659037639e8675062a2134374876707e6414c19680dd07d22e445358ec513950d0653c8a8b177a427a196d1771b4e0c763428fa6862b0374172c2e514d50c4e826880b18e5065e26881968617183447042e9a20e0e249968db7261e101437c90850d2a081c90f841284d334cc6ff826885cf2b6c0ab8ae085cb48e452f42df86fa0dac47680e685b34ca45c3923913dd0ad633982b480270eec00942d58ece397a08bc067022d097e007825e81b743b406d42b581ca51d2158c3990735004e196801285371e9c34287f28527430446942918c4238245be91dd112a1524898428b8e5a2dfc91c89b2850b06f445a423787ea4ea2112c587269907ae1fd8224803b007411b81ea84f702bc7dd426b8a261b5a12bc2571d1109a639583c50ad235c2133d0d31d55098621587528487460c5bc422b8a3237120f6c4e122ee50d428c80e31a59072e3a981f304761da20d9c763275106363b393a882ef0b74a08417391be25320a7c7bb22d60b520a4cef50d6a3c6a0a2c8550ac104fe64f83de81970ac415a866e80e3088403840bd806e249408c857a813f3ccc798408389c24d72030c9b51c6501262fa863880371464a1a400f87a6012400d800f28120d02024c3e107ce003c00d8293135600149a591890dfe19e4915940908220b9c0308dc300910186149829b012a26fc48f404987c20f9c00d8293135600149a5841107ca3e644a9401b87c20124007801b07ce4d2c00286710e7a0d6c061404980360f84208800f009219ec3b1835b282a141a024c3e7153e003c00d804923da088466a87f480930f841f38bed07c2003c00d80050e7a19c41ad8a8c80370f841f3801b000a308200dc3e100720f9c61083e1001e006c5f182eb0d7e0184024407b830e1082030c3e50b2a2822024c8a7217e429c44f8809083e0c945c9896112ca3b1a01cc6a717c5006e00d800f0ce21cf41f383e107ca416ca008049007228c49dc8061194d00e61f083e707ca0124007841100364d2c338873d20b6500401c8ca72772128c32b86bf09c201ec807900b09f6135440a88410a4603dc07e8edb05963fda03dc67109c213cc2d780ab09c50186270913f09c500e600783e108220f9c024934b007101261f080491d9a006c0308eb508ea115c84388e280c3003c63593390f4201ec7da404987c2104400783e5009201840418a450a8a11d2041c00f07c21c34399889f10122f8c20f83490d9e1a1485f4061801e0f841f28b951e6e472c62a4039807201261f283e70d4a18343bf9293146216bc80a401b87ce2b2c1f0801b07ca003c02480c30ce21c3456084e11c7a1f0c843946508d64b341c0873b0d0a4c941da826d0cfa42fa024c01b00730f841f3857908220f944e089528037003c33883e507c231ac99c86a50c1a33743bf94030f42136c2709293259a1d2ca3393b91cc2) (ReplayFast.packedGroup 6 0x1c1c340875308531bdc9e3441989b22642209cd8b016a0fec340828f12b2047a201cfe1217901ce039814085a31c1c16843f7a26e007453d425da6960074766412b8dfa1bfc09541818e1e4a6c8e7409f8302097404f406d97b601b45e743f39c4a2fba1f7c719077e4d1c85243b586920ed206fd3b301bd0f9e3ce8f2c87cb1c647e583be87bf3f742a98f6487a703dc0798fa2878b0c848b343bd83e607bc08d934487730b9400242ab855613221dac6710d9907b633a81ec876311a402843ab966a0ad4730439384ea0e4a00ac41100290e6e13a8ce687330fd43b384e6872f4e54303867f09c24d3c0f6439592c612621c9c00f16890c6616d831883d307a452a847b14750df61b88f0a838f14640e3429d8062007c14e437b977a1a3c41a43798476505a1bbc0cf22e50d1e00b931709dd0b4639e86731d4107669be926f05a207643dd42d1a4de0b4420643458cf248ac9dd8609006d059e33c922b277618240b343418d0a0c2c356433d8c0a18249c9430b8c0e45da16ccc4f06a62c9a148c49d262e1892145c46708de2302142c6710d521b2a12ecefb1e660bcc79c42178c1a26d4073850f0ca907a69428b6a82bb0e640ae40b188d602c44c441a78e3644bc43191ee82ef08ec05a934f1b5e16e40f7415f8ff215320aec283276905267ac918f0f75050633a8da709c2006a09dc9b50c9904be39e830a821f0b7411c40638e7a018a059c0b308d63ee202cc0e101c61af201cc683050623d49368944803b00e400e805905ca00141ba910b269e1994367410b89be35b2042c231047e021201cc72d05ca00e4056c00f07dd00e601c801d00b208ec6de858305ca003c00287630e1a1cbc44f88091126413444a930b0cea18643098081015a4ecc1a040ff88e23bfc96440858cea1d2c0f484f30136136c2724039801e2d3491c8b00803b016400e803905ca0014042808fa1c6003c8b9934f09b6033c118808e819f02d41fd8e13025e07ba042c03905ca00148718059003a0fec11d80cf1c2604ec03980fe803b007400780850216277491c89ec8217016401c810b047e08c4172800521c60214007801d0c320b64087860d136a4a4a087c01d04420b943868731113e202444a8865021e1514757410f9eaa3ad4210410b85ca001401c801d0b0617ac8718085001e186416c85d30216183494989392531042e01c8619003a0b6417280051bc20b9438687311126413430c82d90b2a286452089f71f9a28fa076c0ed0f89021602c8039003a160c6d785c305ca1cb430c80851c6e22743fa408580b20b940028039003a160c11d85f10e9641646d780cf0522003c33a86190112042c087808525fa13ac0a0410f803a160c01c82e5000a016411d85f10e96033c49990591b5e0a44044810b006e01cc97e810f02833ba40f7410f8cea074c27582cd0566006a085c13b163206fa00ec00f05ca1cb41f78059003a00e411d8e130362052207fc3fb0cea45cc0bb8226811f1b5c4c882db22150076172872d001e00741f74085853a0974451401d85ca001430c8141003a184c040c4e10cea042a00ec01d001e18640a08e3705ca0164002803901020a2c386860d0cea08ec2f885eb0e96033c08785d3010a156c23884f703a6117c07f40858cea337434289b51c8e02ac042808e821f016401c823b003a17c43a580cf01020b9400286750bd64ef40a0861309320b9400286191c6e184c23884a6803b00e42ce8619028238dc1728059000a020411d8675021e1d2c2f78613277a17840708217050a0074238410f8072167417280050cea186471b828500b20cf401c4081801e0204386872f112a2de49d98b2a810318640a08e3700720164040823b1f6e05f42f885eb20761d2c28f80cf02be0b0c16581a703623f9c1bd90011f1a3d4428c8887021e40541de83bb02b9020601c859d0c32050471b8735112a219417280050cea0a1422b8eaf262e184c2088eb508e20204468433d8476033c19e428589de1e74142433d85ca001430c861308e1050601c805904760b9400282af1c2a1d2c87180cf02820a4633a84e10b9a173c27980ab01ce513c37e8073039e36ca0a0c03900b208ec70a80890b4e0b940028933001e19d40a0860d06ee4ef484e8d610bc2269c10e821b05160dec7d685ac85172cac91c8b78828300e402c823b055e1cd444a88650e960b940028e150112169c49981410ba60a2c82781ef05ca001433a803900b2385411d82af0e96033c87185a71266022439a889510ca05041458073003613ac6cd428b82763d820a0c67519fa131c22b861b0be6006c26d84eb267e178200dc01b0ccd00e600782e50e5a0fbc01c814100b20fec172872d000a0a2c3b4834685172e442328b74828300e4172800500b24774145889501120e5440084e1067a0504306849127b64a5c225414180b20b94386839523ba2254400833d000a138483381cf1c7a39641458291004609b40a08072867b2db45da91c3163900e617280050e7a0164396876900723b0419e8e7e80730e541728005007200920a0c14118b1052605a82eb02fa052419ec1bb29290b96007806c84734cec06d422f8d12380409e88aa804719d4011412f82364e7a036c05900da04bc11782390d0602d4641826d23ba2254432908916a63ae48c2422f87ea08e4983823d045e0dc488582db01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x50bc342924b17ed0c1e40982d58d0a479215ec71d0d1e0af2163c75f144e19c48d142bd880a4bda155c731112a226c3f5878100df410c03792a4814b45cc052897a83cf27a409a8ae6838f21442a641b383ba0e420a0c37d15ed04ae00789ea818b05040f640b780a202ba02cd3810c4d014602c8dbd1dae106433c876300a2389490c87a90a320b1c35e405180b21d8c05b80510762071c98482ab0fa902de062928d083219e43b1812b072619149dd80b68257031402c87631dae106433c928d09e6144415e40c580b23b5c86284190cf21c1c3b181b30e8a04ac27992d71ab2111422885110c46017c6fb8d81057a0dbc47080c4825719e43b1812a8367016476b84190cf21c1c3b181b31ab204ae18386d480b31d8c33c86d5058a106433c87070ec64a3402c8de9231216a42f286f70daa0b54095898d057904ae02c91890dee1d8c33c8de9248e389421585a9131e4864946841903ce077c0958429068910ae1ee8059885601640dd90ee88574a3420c86790ec610ac214893c88571d8c9e240598ec64f14a4f928b08560424946841900b20ec4122442b86fe527a214c0d701b21af220cc7631bda0dd420c86790e7a1c1c21687630fc6003c04283fc8833181ca1b87070ec61f8c76b949f001e0dd41bf857328720ff21fcc67b28d10e4e081939886fb0e4c5e843418ec602ba0b3c68302cd0ce6104840c842f0ce436482170d710c5602683bc86231c1c74d42d987ae00720f0d20d16a5046e08d939a828f1a248bf405580aa046c0f08146858f18143128d5b11410aae6f682c70cf245b495c844f055505a638781690c710ac607a8e21007e21b214dc40524890a5e2d78a311cfd0a36448910485074ec41d3427b81a20ce4927419b8a32039a0a6c119009e066c0a6424b87123b2c84f422d948e33020a6c00f0299083603281fd09fe456c8c890fe83c7353c6a6875282cf02d488740af841a307c0578c1902ce0edc12581e3000a2a546108609181a19ec93a83f9169a30745f18e3d068a48ac9dd933b045a170c268920b258a4a1c60d40af82ce2a5405781e3181a083460f867b076e092c0028c2124ea0fe45a691031839083613d80af04962f8c1a9816707120a0c33f820d074209b48d08265183508360b3824b03c62f8c60e820d0ffd0a0e0b380af04962f8c9088c1883c7303471e8a9502f6078c05782eb18320d1413141e3981a059c12580af17c60a6c00788ab1a7e2d320b3cb9302ce307c1468297015e0bac007826307ba0a0a0a0c4e10cea050400d86eb0b7e078c3f1429784962f8c0578353183a4abc1ee8c20851b329414683dd194d0a3612580af05d60b640078b75248648e4342868f1832492c650426384c626aa0b3cc0d07ba003c0b38283850630620b3c00f1c7a19ec12580af05d62a54028860924564eec0b39439038e0ec41a287d5286e0ac411681cf2676373437884d9057a1d2c9a08119216e105414b937f23fa1b3a141cc21015e48e45a642658e3a1014347924484970f5c125426389c20eaa125c24b05ca30645c9826307c2092c5a68ee5220d098e54a8c0d04ca092c39f8d9107ae098a132c28307ae0992141c24b05061c4c6068341015e003c5a6828d0e62441c44d878106220bb43628c1e8623307c60e8e5118350a366068e3d152a05ec0f4428387ae2e4a132c24b04c70b9460c424b87d63082057c263049602bc13282e5184109960578a9516020df460c426387ae02ba125c3eb015f02bc61080af1602092c54a826304ca09ee0078b4c84cb24d47774263981a1cfc1258683152a0fec60f87690a6e3b0483183151839092e54a8413183108b64a39335006d071e7c48050815f02bc580417b839e14f46d940af981a05ec71e80af0852003c54a83fb0e7e1c142098683016a071c9ba9173269e13641168991292e0a0c4a280110c2e073c2ef81f10e460472116ca95016a0fec0e68db91a4607c481a822d26764e7a0e3ca951c7a104c1fd9173269e33ec22284d9128a11c407f8431292e12bc855820b108502be3908429001e2a540578263038e184406880e107da092c1bb41c78c9a194428b8898815f38f421483dd001e2a54057933b038e4ff44c341c7952a0f7421480af267638f4390870504ca071c1468d52838f10c454a40af838e02bc132c283244902be71e87210e0a0994307827b039e073401b8945015e0c441b28991287e0fc628a82c10c9d09ee37e83fb1a4617048858211083109961fd873f0e0625342db80af051a42ac8af941d062209ec1089432838f38f4390800f07f61cfc38286ff038e0e740e7811d07e1071e37f872100420a0c13292970c9a071c0b28e231322177c166849107da022a087c67707f60c6c43e80af021d10a60148a9482f71c1454a875f085210ac947817a88572c9c33d93a888532a541fd8b0086f70d4c90741e98c120a5445b405780ae181c9df82dd106e11bc4a341278852104c3408707001e4e54a2a828f1b2a26ac83f842b0892049c1ee8525001e10440a581e906f6030c80c41e98822030c7a241278826052c9c18127262e26ac17586190b6216148188fd31ea201ac0f488bf08862ef441a8a77008e22dc048825318fe09fc08684410869112621587070d0210a483f83ed051e26ac224444b87b60012224c3db000a517a221cbbd14f620d47288a768857) (ReplayFast.packedGroup 6 0x25c4338876511d608dc37586e9065a091a0a1c90b0fd602340488142849f02dc4ba41a592aa093c12382e512d20a640d28311015d0a6612382e5112a0a644b48875012249bc4b7867f07c246ac40087eb05a60ad448342d3811a024417c429992e20a6448542b5a37e240a14cc95f112a1fac048808d05f209b412382e512d21afc30390d1015e0a4e3b380c4849f0f5c4aa41a58e7a093c0d24289848e024c0488d8923b90a0e8ee8247848e23aa140c3e70ccd094e52480ae848f25f405787050ec2091c9ab8ec1049f024c04680910e7e154405a8d13049e347a123c247001e094a131c5a50ec2253a129c3ed124e024c04680911196257c485895504a601444ba8d6f0fd21f64131866112e1094e0468091026a3bb44b4424fa2660e4a0d2c1a50aa1091e1f5897c844b003c5a341eb9a8a34e43608d5083c3026404d80d701b2337a0d9c599015d066e108819a834f263c99185ec82ef0a4c8e14159a1823aba0a9d09f15d1051e4e1813514d104ae41693170969043e0078b54802f160c2c8858717de005c09585870b222fbc0578583021e2e1c64991dd2616224c7be904d05a504ae2c180af021e161c2c88bef02a600142a2812b265e31c497383d50e1a1d2c0f08de502ee2c82095c0af025628bc9938ea50b0e3212095d32f0b0e321a087c2250b0e043c55c932f1579043e2c1801788d2454c7c48017098903268448b5280ff0e2442f909e80f306cc0ee898c802702bc01283eb001e280401280130b4a27ac03c8a0b00fe28448e890ef13e2170c52492c504ea276203fc02500264bbc5068a010b4a1d841ee8feb266221a203cca01004a4bbc50685a50ec2014484c8a110de21c944f893c7057a2762009c0250ec21c14501800f13d6004c5078a0700fe19fc4e28237140224ac502807903d6276203cc05114221a249528079110609b441391a106d2283203cc051142200941bd807880ff003c4f58013141e281c5018025141617dc03f89c50192166c502871705020e2403c40c9804a1d84a23810f140a28440d380c8821f043c43288810d124a940a98a00802704ac50589c50826276402882eb002504ae00789eb025601fe012829b00fe2842095c61905d6184c0408a0680c70fec031410fa112003c13a89ea81931e7c506407987ba27c202bc35f25de1694165813f21dd00960128305142200243478a0d0c1a1a148bb8a06801301e40048a0b14261c3472d8057025501e65038dd70049015e509830514220a0c0128893209a281c44d87810d8a0d248bd85c304da043c4e240258012282c1418893209a226c3c0889510ea21941828a11048e281450988c7141e17dc34492512112507c36286c30b8a171c09282531a1500261418893209a226c3c0889510ea0c145088247140a284c463802500ae0024507868924a21984957865d0b8a171c36180fd0c063a22004ca1300ae276400780090506224c8268305142226ac7c4826d05120a645068f770b86281c11c815880af0c141758057141e004e00984e1140d015e01280090506225443a91a51f122832012c00909a2454a009c3ab135500261418893209a226c3c087e1060a28441238a0514261c3446588c71406162c0098a0f24a23804a4381471c9e171c28f8323102e46e43c480c9004a3d6421e84d30972002403c402591960a0c44d8781060a28445018013141e521c449904d14261c347008247140a162c727832324a2171c46381470a3e1e943f381c32426281c39f867f0d1202bc383889510ea1974330860323f64a941768a01081a45d475083e114d5004e30386571406284c1238a050b160a0c4499093209a226c3c08305142223344658a070616009427093bf106e1a1415a853b07b216c491e85c30b8a171c2df81210612135441d805705c21e84009824f0ee23d9c36186c508f6147c8a840578826015a009c247140a15643d0801307bd0c2681485591f0d0c1605b80af1416284c524812b93b248e40954283a3ba284a123c2471416284c1418a0f060a3e248a98a0d09a248b2182c283141e091c5058a13015e0144508854f1196231c5018591028e497c7378e4f0a3e1474104832325950a0e0578de1140d05668ee889510020562123c00f138a284c4f5923913b202d48ee889f1012225443a88650e1a3bbc111826d141e525c28483491402108c1108376845f1b6c3984159850627aa03fc07f07d60f74208407f93b20fac71287050ec21a0c1ee84190ea601fc7f58edd0d6a3c541828309061a3fbc7fc8fc5063e056458b87890fbe38842fb822f08061c5c4fa407f8d061d8438283eb07ba10643a98a03009a0b24165882f058634dc7f58fc520123fe478a8f751fb201fc0fa81f9048e3e9220ccfeb1c950a6e5248e2513be1c5c6c08d8506921a141f583dd13b60a6c4eb4403a54e0e2438c88ab1002222c2a1909e858f1a94163420b8e264a420d9c20b03650ec6339911087271cfc201439181e238ea1bec44708e10c6633b8318867b3e2419e436f8d5e47c20b9c70702e50d16338877a82b71c7c0ad4269824e2fd2099c03f02660f12093c3dd015e2ff41b78345024e0a3c9ff9395016e4774449904d11361e045fd8ab100ae09a42c08bef102636ac92186c30b8a03f419185211082256c4ab935486df104c1a2c3d7016e2fec8ee889b0f022f7457d8353254a)) (q (ReplayFast.packedGroup 6 0xbfc17e8d2101d6378a0a7c8650e9a1ba434286670206348470480eb808a0b2c1608cf91c0e03ac31a8e631bfe128c03e884f0f15040e374874d05b2074a074c1150e0e1c242928e8f01d20e3c1998de30206053c1dc83b70d2e2d4c13a82c107ae0b2c7038cf9065e459c3eb91810aea348417f8188829f1a5c8e441038a4a3a3c383810304ce330a081c38f1bc60ccc167874d0772477444a889f10ca21d4404814f225a358c22b84d109ea0bfc08183d70709053e40088650e122d4c13a8b3115a20dc40528c6281d304542928e8f01b21c1c3848e1f01d2053c5a98cc324721c345988ad10862264c8b9414f8e0e053c133c6891989053e384814f0cb2477444a88650c3a09b4896845710ea17e4599923916a1053e3448ad281d31a5c70f87072392477444a886505e6053c074914104cd053e1dc870916a648e41db8e1f066a053c70340e981ce03a40818d2085e70bcc6dc826685e71a3c56b40e98656039c074886f1c11099e3478cb281b31ba43a680990136035c06c90690cda387c73686b71d1e196c4d241158596045211bc2c51bc50456160811506fe0e04376874f0e8e1d3438486eb111208dc73f854703c6052c98393d3290a175c63a4237a90a06cc0fa411586fe0452109c6e928160014109411587b60e0411b8213290a07d42d0811527a507d60fa8090846f521437480051d7e1aa441c80ae83eb2e2467c8e77111a12cc72a411582d607d43a687470a9e1c1c37287050dd6128c2d090cd27ae1044285825d1b1e33ac7218d6507a60452109c3750e0e1c1438494051276378a100c74f0e9a065413741db86ea19dc0f083db05e6076c16086ed0dd219dc9c486e50e9e1c241e88119256a0dcc109826683b707841db86e927121b9437681e50dae076c27c823708da399416083d1029a392467c8de31c0e34846cf80eb04010bce1ed83750cee078437493890e9e384c118823f0dae08dc23682ff03e20b04133c6e50dda0f4413384e3024108de372899a81db1a0c05a84dd08c613d2048c00f01da2f7404880af046e280c1f98b49026a02444ab82930a050bbe09a8293880a0e241d18801103e09a421042818c1a0a02134c405101a207c45590852102056c20f86f921720cbc07c85c5085508de1f68090824f1a3c06f40ed87d602465fe8091001e049c5fa91dd112a219443a823716a61c34537822301d908de5fe8091015e049c5fa82691dde03b41368bf523ba225411b8bf523ba227c40488951002219405a86831906029461f4269a472477444a8a63156608de341812914922fea093c12717fa0244057805117f61c1c30c867f046e09a400242378ece0fd41208237230631da093cbfd012202bc559805123ba226c3c08bfb255e1a244098dab06464a0c27f80fd11e610a4931409197fa024471b83d7001e2d245fe8091151e03b45fa8bdd1dde09b48ee8895113e202440088650149024609380b717fa003c0488b8d0e262fec3988893113e41345a4822b9f9a0bba048cbfd001e024444a8893100241340578b8d17f619cc115829316b246fc13691a1187a168c6d142938ce6181c16882f323420a4c55842f384da45d4537422b8b06181c339805905f237848bb93bf05e64e5c1158f5d050e434217cc3cf16cd02465fe809117190bce9fa8947106d03be07782f306b10bd604c809b19dd03069a180c085df42e437c850d080a0e2440487fd0f0a107c21091bf210a03e40fe83aa845f13fc104822e852b0a5486842d781fa13fc177422f845e10320b4c68f0bea0edc8ee81691f5650bc8fa881311360f143f78781233a1f6c92084fd01fa0d7a153c6f12911096e15c83db02424f3a117c25b05dd03b657d800f17fa2fd491c8b4880df108c20f82fb03f603b2021c26d045e1fb4441806f05ae0b3c17a82f9069a0d5419c826d045e22b43868731112a20041d083a70dbe0e2c02182a686730f5c136822f11061b0c342924b045e220c9208be6854f0f5c386873111361fbc04e8673076e1b0405087990f2a467415386392826492c4c28e17085236aa16bc26d045e1fb444183b721b21a14362834d06aa1c34398889510020e841d3838b05ae0be402180a10f32467415382bf1fa90b5e136822f0fda220c03790d90d0a1b141a6865704da08bc45683b70e1a1cc444a880107420e2c16b87e52426385c19c8daa845f0e0c44b822f074102360468ec68857023487d4429811a4d5220cc08d2595045e046811683ab02340ea4403811a1dda1f3c08d22250f7e0468d2887ab023489543b3811a4a8a1d5c08d22d10e4e046877c86d30234742435f811a1e5a196c08d0ee90c7e046876e862302343b5430d811a46e20e1c08d03850c260469208860b023440b42ef811a1e92170c08d10790b4e04690ca856b4e24666429984ea430c8df428982c61db2141c439208509862b292b0849f093c17882f31c1d093e6e582ef1b9d091e3a3874f086e22220d5d2b50295016e42d83b300b506960d58f2a82871b8442c4093815a50b413040918e261cc2046c08d112a0a0a046c09112be091c049808d09c223ac05a8f18812302440a1824e812325a43f581a5011a024448580af125235bc17b8349001e21ec1af8b54849f26ac123c24f048e25c443b8d6a849f25c41448975016e25a20d2c28312aa22540d2824f12ea257c4b488751ad6) (q (ReplayFast.packedGroup 6 0x293c09a81e281ef1c143848b550e0e332c07b80ff21d601143c48299221217ec9f440ff807a01047e440f78e0e1c14665870916aa17d4704829910d62f6c3fe83db14b20e9a078c3b7111103ae67c8e771932026604c80d59cee0afc06a82eb0f4203a600b8e351bc60bb470f40d5857e005c67c80d501d21e6c1e383cb002e38ac0328e351bc639246bc803f064608141ea8e8f132e07d473684a309f60f9a074c2bf002e33e471580d51c6a378c70f80e909462e240fa8dff1d1e21e473640e981aa0afc67c80170dd21d3471a8de301e23a3c1a192fa81ab33e400b80d501b218bc3a7874d1cee03dc74786471cc62e2407582bf01d103de37486e50d0a03dc32540d581b233e406a86471cee3a3c07bc0f7057e378a07bc6c1064a03c425184b31caa2eb470e8d2081e300fc87587930fa6328a06ac01719f238ac15980d90c5e1c1c3848e771cc6480c5c480eb09fa1a1422b927b1aaa378c01f90eb0f121e2c3e087bd090639b427580d51c3e323c1588dfb04fd03ae5c484c9012103a618d8de309d600fc8758e6d1c6248a206cc0171c690356332878681a7005c1278d151a120bb468840c1835e009a05fc54703c5026600b82cc81070614009404586420ab48754017859633e400b8099008a1d343ce80831a6d026603a801717120242041cbad09dd00b604887070e9a39dc67c84a51caa33ec01680531191005e00b80990e9a1ba404d866d0e9e025425187070e0a0b0416582c51c0e33e470f8d211bc606544bf82f1051a245c1db83b8802f035400b82cb018201143a787470e9a1c246e08cf90106062c6bc81e3024202fa060c2cb008a08dc6e08cf9007e46ec4678d7903ee04846cf40bf823206aa00bc10901aa1ba437287470e0a1d34160842f015a03ac05f8231002e4e2406986d6817f042437286ed28663acc060820f07a1005e06a82c101d61ba43728231002e02fc328848f0dad005e00b80d5058203ac11882cb094608dc67c80d9007e1afc0b184f91cee03dc67b401781aa0b0407582cb0946011411b8cf901ce03a400b85e51cee3a1c27f902a81d71c1421780ad02121b9437686e71a1e0f42074c6e90e9a4e2402280d50e0a10bc05680e702121b943a386d70462034e069899b070a11b46c981da81cf1c1414b40e3986a1a2461940d381c6034c14240d5808a022406a80e7015d005e00b8e7e81cf038c06980e50b4e1a4c09f948281ab0fa4374874d015e4d8c2d388d701aa039c4d3844a81cf02bc3a3899104660aba06ac0af0b4e235c9b183e90e8e03544c882330be1035637486e50e0a1d343b983851a2e23644d3827b199a0f6c9a58e4c818b471469e4083830a0b2c67c40458582011437486e501d6020c16f808307d21ba402292890106035411a80c50596020c02286e90dca33e43288e071b8215b421280f31af2267c72440d58e0a2ca41744083808a1ba406a808306da0e049e0821301ce22249b280ae81af3b240574083810601141378773017e41ac06a888927de02ba05fc6e90dca03c2041c0d50e0a02b404180d5017e087410c86e50dd615ec10a820f0a9e05f43a787470e9a37046cf8d7903fe41e416581b50f1e33e4a3681e2817f0d9420b408386ca035402287070dd21b9438286eb05820b14165888924ee28b432892890402125c048899102ca05ac06b857b0376087c041825d017d020e383874f0dd633ec07f808303ad035e0488045092e1c1c41f8567096a3bfc0df40d581ae05c407180d5008a1b9437687470e0a1bac15c918b07b64f3c19b821d0af617bc2d940d7808a1ba437280e901ae03c6072827a81d3011437486e50e9e1c24074810905720f6c122930701ce03ae24b865081d302bc3a385f10bde011415c86e90dca159c32840c58e8e4f5c9f04045818a0114383874f0e8e1c143a68709084a10bc7248dc106e20f5c11b82c105960fa40a08e0719f2004c1dd818b1af2078c08c8f2b035503663828525199a3a3a062c0af0a9e1d3c3a3874d046e0b047038251018a05f41ed859d26ca39fc20785471c92078c0b0819d1af103161658cf9058a0b04022811501b21ba4382874d0dd6004c05680c50b3239fc2469453031e41941d48dc11d1e0ad483540c58e0a02b416582c1046e011408a86e90e9a1bac06280e3144a41946ff8e8f286a3332062c705002633e40488077015a0edc01f8e070dca1bb43a787470e9a47f472483d10f9605bc3eb9181018a078c2a38e7f0ada2e22062c709256602846904045822a03a407586e90e8e01140628cae808b045407480eb23ba226c3c086e90e9a4e242368107020634841608e0706921b1436380f1046e0114692888e820f03ac3838c2281d703ac374811501d21d349c4846d020e446c74782c11c0e18d47318dff1cee128c88d8e8f065e1c1c38787311126053c0c482370c621c1c384868f170647cc165852f0a6233e407b83de83131a3c5e7414f9cee128c1db82370596459c67c9109007e1e247af4107822a1ba43a680e90cae153c37286eb003650d4736866709f2145c1508e63020e15da075c6e9022a03a43a693890cae153c37286eb01d63a3c35d8e0d0a2e144c27c82a11cc615dc73681078882041c26b882a82070bfc08141079cc639dc2408cdb09462e2472a80530352041a075c11501d237743a686e90d0a199c9c4846d029e) (ReplayFast.packedGroup 6 0x35e471a8e771cc6370403381f9064a328c07e84fd0fa60c32018c003002e001c0488e8f1af238d473b8e63064a140403386c101fa129472a824d1b8207e41c94021803e001c3a684c1125e16d4277401f804200c400180070dd21b9401d801f054200f601e82c30c9900f601e874d02d900ee00384c11cc500c60108003002e1d1c3a686d10dca1bac7418e2f1ae615ec2f48e7d1ce63974192850d00ce081c36080fd194a16ec3ce84a306590086239800324060a8400382c318d230146bc85591d0d007e00387470e0a16c42d581b90bdd000e00382c90042001c01880170e8e1d3436a84c3098206f4001801f0dd21b9438287091d9e00ec0f380e9132e13ba01dc021000e00c40018705037a130c00f870922e629ea018c03b0007000c73f80af000600c4003802109861d3403e8709029a052c022804f83ca13da022c74700da17ba018c007037a0192001c5830042001c00b874f0e0a1d34384804500a60c6c03e814b077a021c0188a3123fe08c40698003290500c601080070e9e1c2404382c3268a0464018814b260e0ef488f804f0e9a005c18d85830dca1bb438280bd27ae18b400183d101a622245f889e080a7011400980070e9e1d1c3a6870903c603040a68dc1030e35e2022c0450043001c02981bd00421d1c2f880ae80a7008400f80070e9e1c14384831514f6016a010c01f000e005c3a787050e9a1c2408281b7059206b4045804d0042014c18d807d03ce034c19f82e30cca13d200fc0550d0a02541ec90bf003e082400382c9002e0b0c73f8e351bc6381c12684c1064601a41288e551cee398c02580fd09fe0b5c21d830921be0c7c7f29167021a35e41db81a0803f1a1404a90bf000e015416481b7020a022c026801f058602640d080171a4238d46f18e0727f635e204cc017076e211a04ac31d0b06520c05740558d0a3e9c02a405b80b601f2041c14d03c501f63a3874d0e9e078a036c007002e1b9437691172876091a032c1b11a91016e00387090362052a02ac0af0e8e17ba022c089000d00f6003870727b9001e003801727e1009e36f92b6800f001c01381a3035e0fa41ed817d19f2035401e80171c5634c46938411018900f60038027037600ee2a38e7e804f03ac0488007015e1d1c157400799f2009c0038dc10316004a003c027000e005c67c8e2b01d6036406a87070e12026401d8d4502960ddc02d403b8e0e1d3c3a3874d0e121b046e081e31c0e3a3c0a5885700b64c1c9d08119060602a46bc8e1f22e206141068e490c5a3a1a013ce7719f203ac04880d901aa005c37486e50e9e1d1c3a68709004e18bc944864d0ca2123c07382cd1c0e00f40f1814b260e08c411f88e9007500f638387050e1200f402283b7015a09041fb402781b2001c360801719f238ac03280eb01aa1c1401380f700fa1e243c891090ff601547058de70642094409983b7015a106c21380ef1c9a040c2148fe503d63a2c6be91930a8e3a0a02ac0171c5601f43c591810f1202ec02a8dc700da072407f406d9b8e4f5403681c91a1a04040ee8d870222020c6f582b10cae1492041c33f0336380c10181c480db1c1c3828709226e29ec0c0883480ab005c715807d0f221fec3c480650e0e1c14384832100aa01b40418d091a5e025489b8a7b23ea20d204ac101012a442405d81dd1b0604440638dcb067e265c0cd8ddb1bbe080c28240c78e0a1eec67283b71ba6109c05640838642005c715870502660edc056841b06b20bac1768083048202ba041c7070e0a1d3438483f71df634d4080899728c501b603e878b23020e4202ac07d0f1646043c4910907221c240a581e50e0a34241288133076e02b42138102804f1d3c3a3874d0e12381c74780550f12441403e8d21007a009c0f140558642019402a8e8709fe10a443083051c92367c10386531af10156884874f0e8e1d341088c650a32392401d81e3007a01f43c887fb00aa0edc3dd8f5d1c3d015610883210e0e1c1438480ad07ee106c11e835900060bac70f829d04aa33cc8748d788077005c38386e50dda1d3c3a387050e9a1c240a5885700b607949838119062e105419f83670159001e08387050e122d5400b8cf91c5603ac06c80d50e0e1d3c3a3803b064203c420d83d707d210dc1b0806d07fe1fdc1c49191233a347403e8007007a01049f483a50e3a1ffc40583c1227236946958db50296033c02d403b802e38ac6fe8da9018e020c020803b00aa37d4686817d09d643e46fc879309f633d2041c07d0f221fec3a08df1227622241e480831ab9031e20d83e900aa01f43c887930ff61f4c1b080c70a4d01563838709007a00ec01f8d311a1a371c0a5805519b2016a083c01719f238ac07580d901aa1c1c382870901e2106c1eb83e9084e01b408382eb021237c419183610fee4644882807d007a03fa084c7070e120c841b087f72322467468e910500fa001c01e81031a5e34f414e83bb0912349a083c0171c561d3c3a3874d06c61fdc8c8919d220a01f4003803d01fe078c081c709029606640f28d0121d2346207fc7091a1a009c69840f1802e035407882cc81ef1c2401e803b007e34bc0608d0881e30354703801719f238ac07580d9064203dc1ae87f72322467487c8b2d02fa03c207bc0d919f203ac383870905d60a745aa826d0e9e1d1c3a680f7220e48e45e783db10b6)))) (q (q (ReplayFast.packedGroup 6 0xa41cf801d23ba22545de8169025220d453b810b018205744a38a928053003c8ee889500522d4c03e8683013204a45aa409984a601f202ec099015d00a60078a6b00fa1cf416c8029021e02a4057402980fa00740ae91dd11361e0444a88650d7e01f439e808d016a0fec341872d03c21da4077826d292e45cc18c83490d8a1a14014855b222a1b5c0f981ef00ba046a077d4190c4102861fa80ba810b16ec008407d85b2003c077808500fa477491c88951136227c5aa87eb0f0220248238353254a495c77c86850a020cc40fd80fb1daa4abc5a9892316a219d418493cd08fa46041678277014235ba077c00f168e48e4042caf9001e2b7403e801d1dde09c48ee8893209a226c3c0889510ea2c244848169160a021458380ef05aa490a077c07d003a477444a8893209a3bbc43a889b0f0209c45848909010a2c1c0b48b050e1a03bc16a875681df01f400e91dd112a224c8268eef161221d444d878104e224240428b0702d22c14183807d0e5a00748ee889510023bbc584834f06ae2424138827911361e0443284070eaa1b0c21484ff10820c241ed8025026a0e8c1c6831f08b61482042c70d255e4b7c9418e01283e0d5c10484ff1d1101f61b5800f010a01f48ee88931bba21d44328b0712122b74386912d21123b4422b845d08c20e340cb9378810b003c0578ddd276601f45a9867b1d9204f203ec0af0ce21cf48ee8893209a1d8c03e870d010a3b5c2e191d70ead03ae0078a6a81d31d0c39e811f21e607ba073cced210101d633d876500e903660af880681073bfc9cf8607010502b64a582cd06fa02b2062c517018903561fd93a080bf017c67d86831191034e33d8263015d033e008873f011903269778c048007000c68240638006018a063c003042d031600183948183000c09740bf8006072a05ec0031b3902ee00187e2815b000c12f40a9800611e204cc0032319025600194228127000c433408d80063b02045c003238d02260019352810f000c46240838006047203ec0031b7d01d6001875280db000c38140658e3e0f0a02dc27523d501560a8820a80a704d48ac8eea809f0a3c01ec04f002e00f40578003000a0fd433f818d0021013e4d58016807b005c4d58a9b001e00f400b90d10122164402780050022000c39f80af0ece005c33f800f0e5a497c2e183e9012617ba027cb5515ae2a2c75b8ad2807b02dc00bc01d002e024400285911d9a229c85f85c30d0a5234008401f807a0bac00f90a7113e2024449880b209a27ec46a8f6f143a1be41158cbf261e0c84046403da14e227c4048893209a007c4fd88d51ede278c50e86f9083e42fc72081fd06a20d2c286842a802f024400b83e905ca282c2c882e5003f429c44a8801258e2e5200bc3e105ca2d3a008c01717c20fac0084017809e005c1f68010802f007c5c88011015e1d840098053007a101409a92c70496200401d8069103e166c149841f06a6005a029c03d0026004413a80af0ec2016c03286dd0122169402a83dd00a50196008803d04ea004c977806480b7004401e82750026016c2d280658dba024202dc013007a09d4008876100aa1b7404891d125fe25246c283cd0ed9015601d91c280a700f45e281271781010e1c48405100500f6057803d003e2bc44898013002238941778b1a807b007c00180110ec22a4c03183fb08361a0c76082430dee121400a841118261344841850721b60b0c656402181f2106200fc3dd0023305c00f80112472013a008c0110d7e008200fca9315fe007c2098c0e803f2a4c57f801f0272305a00fc01f15fe305c5498011182650e460786710e7a02bc91c835b1695007e0018a930022475423c80ae80232a4c01e8413002200f460b804323ba225443a88651526003c5a980531e0a2dda008ca93007a305c02191dd112a21d4432870d002232cc1118caa8023305c00f8a93007a010c8ee889f10122254400886517c200446548eef04da0292008c043182e4774549803d1126413495792510692170c008403d8086305460b8c13255e305457f83530079014e0648b76808b143420c4043803e2f8460b8043009e48e457f8043182e013c8ee889f101222544008865008a0294549404f801e2d2a021c043181d0116136800f00862d2c60b8eef181d010e007801f182e2a4c209804518a62d7458789ab04da010c8838ba2808b3054022826d182e1c341558a9308262bfa022ca930826434457f8c1706a650bc608403d97c2007e00f8c0f05b2305a00fca93007a007c0578c1715260fd43b382412306304a01ec2d1015d00ee20287ff1002413440f86f90f661082018c45f012100b607c82d28043303c00fc0b71829005e64280b71911001e07c81fd05a5000e0018e8f0042001c00180170e8e1d343688089003e1c14016803b045900b600f85830042001c018802d0e1202240a587470e9a013c2f8403b9c6a1b0473b4031803e1d3c3a3874d017d00b60038021097e007c2c186e50e9e1d1c3a686eb005a15f42a38082805b001c0108089000612fc901801f0e0a28d41618c688043000c00386e90dca00f4048801f1cc612ac73b401f803e39fc00382c9000e130426184a300063a3c0038e631caa378c16183271c0d007e00f800700ea1c1473f81a9009a16c42b68e63059200b200fce7f003e008401884a3015e179400180171d1e) (ReplayFast.packedGroup 6 0xd942188611069202d4211822119b2022401593e306de02c44c8402b85721ca412d93cf0ae201b2012c0510055007e0828051005600dc012801f00e600e402c803300b60d241a78357292e09b41d08803258a2174850880103f209a4022405ba3ce099491d8019009e1a1407b405991520dec1a99301000a09b413280190ce6016a028c0af001e00d402880050ec6016403788050fba0074054803304ea0e6c72980191b62013a037c03700a2001402c801d015200cc13a806f074221ac6f7406f8fe22024028800504ea46a409a813701ba01ba083c5c300110166082801d00b202bc054c08f015101660848033016e00140578457020e004c09a80592351042622b826d2706001413a8032820f115c02892fd020d03fe19e8df31d310286059943480eb0e2438c90a280b74684027401b8a22006a00bc261002d00f602d8b6907ae170c01e800f07d603fc3b3805b07ea02845f883ff043a1eac03a80530eba00d4455880100e60e8a083c031000900f601e82350ece02942f7403d87d6041c01e83eb0212067c28c83f08213239400e405b87d6007201ec05b007a19cc3038f16807b0dfc1f5803d009e04241bf83490e2a1d5c08888ae82130424440837f06920fac086410987d600641bf81090692042c088c7810219042e1f5837f0692042c4138883021b1b14015410b915e0fac07f837106fe106c7388209021a042c015410d87d600ca085c8751002427c0ec410987d60416007803480b70fac1b8837f0692003c02780ff00b62d54082887f209a3ddc2e1810796d2007202dc00500b600ca082d2a116a9040e0a1906e81ff0fac1f48013001e04d401a40fd97e622b207dc00f16c103de05990e681e302cc008409189720242077c4bb012103b6252809081d712a404840e9895a0242071c4b3012101de03b809081c3164c04840db8b1a0242068c47b012100462df80108197170400840c189b20042059c4e1002102c60e68010814b173c00840998a7a0042047c73f002102261fd80e8810f0b3c677408184ea037c34293cd059e410c141869f0fd901f6095809080e70e24012406184ea489c8d4845700b3201496b8401013a037417d4055839e0042002c0051851014e00280e2809f0014617404b800a2c9201ec005199900e6002934a806f00145f64035800a2d5a019c005161500ae0028c34804b00145ce4023800a25fa00fc00512f100760028a9e8033001461940178b7a0042004d33b0021001600280191b2a0244004859723ba226c3f788951096200420980b7272a0bac01b801d026a014c008839707464edc370838d0a9a012c22c827f0f9a0c441b488fd26fa23e2004c01f000a00642099395002e1cb44e7868f0011007e00c8005082602dc00b89d28033005c00e8a0b003a2a5c01b80050b2a429c44a884b026a494c37092ab22e5005e002801707b600e200bc3db000a013c00b80af01660de40124005815e00448ee88951002007c00286730c0e016402880370032170c011803300aa00f4136802a806700d401980da80ab001400f8051004619cc303805927ea021c19e81ec8033007c002860728b236aa002c01f006e006401e800504da441c0088a7d0e7e0e6200cc3d7076e4774449904d11361e043f7889510021c3400f8051006e004439f8055003224345848909160e01cc95792df1c024a0c582835709fe101c728825726f9006639f91dd1126413444a887500c225dc618867f00e630b400c92790de61bf4380853d059e0164305817280e71814031c33d011207a2030d1dd11361e0476a8353254a4abc342924b185501568ee8893209a226c3c0870d15f225445f48beb255e4b7c7009283069a0d54117403d8faa00f200fc063006e0074039805500c2007a02ac063003a2e5402780af00c6005c2d3823b003a01cc766803723ba2124449812d1016015419d4073809e02bc031801707d209043b3872d00e62fc41ff93090bde175481f4073809e02bc1bf82410ece0fd400e80a1184e460c612406387b6007401b8063026a282a031d1dd112a200401b884b07460e9c36f86e100c6153400884570e7e013c057801d12d62c0c0398c270ec64b5c33d9379011637dc26c828880e7007409290871849018e1ed80618b2a004a027c01d152d00de01b80ea807336540274037802200e4007803716aa01842e192df16a6181ca2c80391f4e0182011d33b21da104c339860705a21acc02c8239006a0a1c9388295007a0a2c039802301960c2c27083af0de616fc43983d107b60482030d33b21da07a201cc00f003a2d3a01bc01d015e01440078b4e805746fc53e40298c1a0bd406880e105b60182012c02b004a00e48b94025847600dc218401d803a477444a8865004a44bc048401d80fa477444a88651002227c4048029003a3bbc0528a9a803b00741ed80250c32018c5498f8f0101018e03e809905b21cb4031808f0ed1009601283db003900de05a83fb03de1a0c69d802b09e6089ca2186650c29009601491dd112a1cb401293ab23ba225443a807d018200a440088650e1a088c1fd839f260e227c404826d0862029400880b101da00da052c26d292e0dc40528be8806f0b740bd80368183030404c91dd112a200401483a30dbe01f4432861b08ae0aec8ee889500fa1a0c54984e1153604a454e40c180fa1a0c04c91df0166)) (q (ReplayFast.packedGroup 6 0x13c20289af0052293a021c04f080a295c4dd8029800e420200fc01f19362c8c6c58c94803f02dc0a68b1e800b03c420283890d2e1a3c3428005083e207c40083a3005204d400f4029809e04d451c40058d1e302435080f10e2a101445286a30d1e00a403480071b6e00b44db820705a603d41c48421103e20041d18349008609b448883d51042206c31a86970d0a007c0c1800501dd00b60fc802c800f1e1440788b310421d6c2108007083d00a62fa8389080a1c5403a83bf07de07f4408880f0fde208431d841f00d600b200fc0b7068203c4027800f029a27ac51b8a3313be19c413a86cd0692483a00ac4c9003d000e08d81bb0216003c00180d502c2050408e85e5029600a400a824d061e01467a7802f9d4603a47a540158216046c0dd800301aa05040b0811d0bca00a4012862f00f2007c16182cb05921ebc061802a800700548b9800280573f6478a8fc5070e3fe2008d0032022038c76e4003823602bc2f28015000600ac0084003815e009401b8003002a046c08e810b0282054c0dd879d01f6007c017804d05960b2402880d3202203b48044051806e323c0a190028057077427840038236042c05781410bca00ac11f8231023a000a015c09701360042001c60d0e7a0094007810b136a040432587a10006121a00ac0af047e08c408d810b0282054c03688b1005600544da80a68057503404680b500be070200ac025023601b402880150055014608580af02a6050408d81bb001e3dac2f2811d004a01440b580bd03e234dc27980e5056e1d1404986510dfa10ca028c10b015e05040a98cfb281a046c1268231217a01443c382e3066602b2028c1df021602bc0a9814119f608c485e805d023622c4126823f0376009408e8045044201bc1608051018e05d2037ccfb217a003ca06927b1ed602b414f8025001e004c04f814300de108440f881d100241340438b5315b64a9c57240bd821602bc0a98141281a009408d88b10dae003c67d81bb1ed60e740b5812f0e8a030405e416b8ea24c62097c12f03e20056275801480f306ec03c804d030a007a0a9c6052912046c057811d027719fc08bc60902d5021e09a815280df0274039808700de0e241f241018216183409d402b820200ac23b407f854a0c9434840238bea045c138827901f2008c13a840507121c640c48069267a01fc40685431115062607c811703fa0e2416981c31f9a1efc45588ad04522004407827c804707f41c487190a1a42e445588ad1002222c407909f1b6e05fc01141178bea10141c48719258a1be48378e8d136e09c413c88ab03f203e4400909f23b6008e08b921c803f007c01141879f9204d400941858f3a00420c0c135168105ee1a093ed13bd05d66ad864e82e70464999414f8436053a08dc10b0236052608c80ae81f7042c94b40238046408a04acf6b075a0252069c0310291007600e80fa800b034c0024171803a2fa20b7c2c7000905b600e8224802b007400a416ba47e001202bc057000901e600e807882d30a6c0024167803a3dba0b2c01d0ee5058e00e89c682c300744c6415fa3a20012061c01d018505761948004829f05d4002414d87c600120a4c01d1d99050e00e8e1882834bb4002413fa5d6001209ed2ef000904e62cf8004826746dc002412fa1ee0012095ce79000904a63cf8004824f42a40024125803a0ff2090c5a50009047e2d48004823b166c002411ba132001208cc7610009045639b800482231c94002410d8e460012085c7210009042600e8a7e820b007462e40ff803a2aaa07bc01d175103c600e8bde81bb007462f40d5803a0922064c01d143902fe00e8b60816300745b140ab803a2d7a054c01d18cd029600e8aac8143007462d409d803a2baa045c01d1671022600e8ba4810f007456f4085803a2c42040c01d13b501ce00e8b1480df0074589406d8e720012031c01d1715016e00e8bea80b300745f34053800a38940644051803a1ec2027c3ed000900e6007803880930074a268b468073001401c83dd166d00e600e8039080a2d1a022c0050ec2464c4c785ee807b38940024017800a0f741f681a52326005a01cc00507ba404401bc01d082100d633a80a080670a04002402b89da022a014c79d09321134042402587ba001200fc01f1dc203b47734023a05a03ac778401f81c603a480e401d807a02ba002c0af007a001200cc52d0e2e1de2002c01d001e00dc0288025003e00d401480330056014c00c802301be0012011c6050046023c0314019803200dc1db804f0bfa3b54440888310ea209c93c91a50fb605249be402b806600d401b802b013a00e4027868f01be001430383531daa22043f580b3010e0bda01cc02b0156008c05791e5136a029405880f08057184c0198037006a00ac33a802301fe0204002402b8cea013c34780df000a181c1d880a0805300d401b8051004a007c1db83fb0d06104c05a80050052013c38a868f02ce006439e802b23d609b413c949706921b1492288811106200441391190746012422e838d03a900ae0968135017e004a014c413000a008c012801f005602bc0148167003100a605a802906de1b5c1ed80d48057007c01a8413000a00e48f0881f016a0fec011803708624e9c01540398826001405a83fb004600dc012801f04da10c416793a70056207c43a941f003202cc9a7402ba92e) (q (ReplayFast.packedGroup 6 0x1ea408a82cb009200dc283801101260314667826b0039009e05780010682008e090841c803b00f400a80a30bde33ec04a8f950b95006e2fa800701a2186c4318636802f29240004009816e00060278013001e002409a8000801300240128048801300042a3800880171624078400980120edc01b800b015e04840be801700120edc00f898f04423dcc0ab802716e221a40294017815e04fc005c009002e055c057803d02fa0edc00580371ee9005e057803d01c2005c0be8009076e00040968b7114e2006c005817d0b960b2c16482c3009a00dc015401b81e20edc0be82bd15c20fec18a81230b95005e00480af007a000c00b801b000e2d4200dc0030442006c978801c803705f41db898f0442006c43480f08037055c00d4017970a2dc400380d102ae03f47384009815e000401e8009004a2b6c5a1808b25860d4c9228685000e1a240c08b530216029a004c00102fa04640678025028d00060008009004a003c0578119002e033c5344017815e00f4007802500020024024800f004a04640be808f0016005c0468a70802f023c0be81570232023401b814b1e410026004800f0002005c057803d02820444011858900a603c40168b3a804705040888121007a3d4495f8f8d004e008c0ab8053005b0af45704023827a2b6c5a0800700e204fa00bc0af004a005c0b28e11001e008c000817d007a05e401680ab167e15545b7402d800205f4018804920063dac7a240178046003c0128001002e02ac59f8ae30e3210149808353248a2d4c13280af0d0a2e0401e86750065005e0708001001e0094011817d006a3dac79e8f51015e005c01e802d1e4d00d601880011e923ff400f800f004a4afc7bd802d804e0d4c1734027801e0094045815701e1008e0078023015e0a9c0a04023800200240128023015e00f40be8027006a2d4c070802c806b1cf467486731356045c164829100fa00bc08a911f010500b659b8405260224145708a5b03d2055c0838102804f000401c4023815e0004012808b02fa00f407881570016006c09d80be803718bc00380d11f26399c7c14009821e000601280090002018a004c0af000200240128a7c8017046400b81a68013009400f8001171e1624000801f004600b408c8b8f0a5a00245cc80bb003602cc0058b9504ea00c40e340098e2e24fc34480df172a07a404c800900aa032c2e184d10eae448c01388aa805b00b4000802515d1006e33a8141027a04ac378801b006900b608c80cf004a05f41cf814b006e030c7a24023800200945cd400180021ffc96340018e3200041c4880b2126008c057803d01e200640ab908100ca14b495b855f0816102412c85610f6a17143198191032603cc1704023800216240144001a13e1ffc400880b103e00046db840500f5000684f88070ff21ffc40583890002153436c852d267a008684f8801103e1ffc405904d1b6e092c37c90b9080a0554286832f083e00842104001815e00f484f87ff209a1ff41c4854100460454090802d04961c6485c829f0dc61a1400085f30c9a3012016c8070f721ffc84981570e3e15840758192804702bc08c803b213d002e18089aa800f0004012868f1736003c34b86850682001c0218b52800f1a140a680b7004a013c0008697001627f45e68e3f15ea04d49114001801e001c000868f01621a5c5a9800b8ce20d048eb4007803e0004007804f13d6001c202868f01ae2dc4057815701b6034408c810317e6170c4108421044217ba003c001001e1a3c342804f003e04cc0578121076e27ac057811916e2055c2028589034e00dc7b940058a8615040ac83a280030004002805b0bea0e2438a93e521ca1ffc2a5909e800b008c034800b000217d41c486a10d1e1a8c38a8405000e36dc02f802d103e222c2ab801f0009008e00083890d46011c202908500ea20344078801104246fc011841e808f00041c48715008e00a401882a880b714b401440478002002c2fa83890d1e1c54342805b027203c4296888b101a01940a6804f0101002e45280018d2e1a3c3428001001603740828341008719c4365402981e2007e01e80ae8017000434780b700b5000634b868f0016013c00f83890ffe0e0c40580012109007e05b91bf04da26ac9638a5680031c5435186a1000201a431882a3003e36dc2028821115a108420f86f906a207f41c48029213e1ffc3bc8557083100a60bf842a803f10141c4880d0f0a203c400888b116620848df909f02261be4210841f04e607f41a883b308061f2429985c8801710141c486970d1e1a140059085101e20846138c25083e0d041da400b809e004c000829f076e00dc20282eb07121a5c3478685184e309400583410ce24854073400b8c5e309c6128c0302720d140e840018d2e1a3c3428001001603740a68084801702dc0548d8b00e500061c4868f0d461c54202801f00ce000400580b9267a2174407827f10421f446bf841e803f1a1434786970052007c086840507121a843518715000e42146db8631054618d40a8805f0b86081c016881f10422004445881b074646fc2958113008e09fc2bd87cd0b0606cc670830506d23aec03b843f012100b6210802d083d00a61c486970d421a3c35187150d0a00a4021405f936e00b48b24029816e1014027814d13c624540144043880a013c021805f1b16279c48d802880bf) (ReplayFast.packedGroup 5 0xf0002002400340018006002c0028003015e0484000813902be05cc02b947d044226dc5cb400b827a02ba002c00f0009000e0078009015e003400081290006042c08f803d1b023b5c165800b0036004a006c025009e00440038005001a26b45258017179500360028b97006200440068fc7237d0036008827504da001c202804f002a00dc00e8019001a525a00ec005002224644f28017826a005a00dc149003900660a4808c802b005400040178526008200ac0af002a052433d8005083a00f46c0811f139a0b2c41a814b00a100560018129015e00f46c0811f1dae0b2c0a5800b002a028c67d805d029e172c0b482eb0249002e497878c800f001c002801701fe0044000816f014a17dc0278163004a002c1c48108802f005c001800102de0062005c3a3003e002a00cc001000e004402780250036004c09a8019013a03dc03080ae8037013c1bb401987124b1c3fe801f01e214b438f86e30bee05c200bc00500b1001e003804f0191001e00080af000a028408580070252004409a8003023a3b5c07885c30a5a03340128088801703c400c87fe800f160c09340058016001c00d8011000a002c0038011003600c40bb8001009e05a40574005826a03841c48004800f0004013800b0036004400b8001004617d41c4804f000e02bc00c8a490ffe470c0404007804614b42fa800710524c12011c34102ba013c0788007214209d40bd401780020d040ae801b002e0042005c01b00020d040048025009e0044011815d001600a400bc02b002e03c2015c1350e3a0e242968157256e1ed440688550326064484080650abe1584079847f06be4644954803f008203641d240298e3a0e2406488d502ce28cc003923b21721a4403f852d115622b445982a3105220044078825101217fc319909f02b610842ae8137026203e42e2840280170e240008583001603240b38a330626290c40e8d8c8017005c0054023805203840114029809e004a011c0110036008c00b802880471c741c4852d02ae034495b81448037006c0158001004a00241a08023178d00ae00880250012006c02789fb026a022400083410c5e02bc01e808f176e19ec20e8d81068e034408a803705963af400a9007012a00ba013c58306821074057401b80020d0400d815d0cf6015c057401b8062013c008818700620004057803d1492012c38b801a800b4b1c83e8031000a153200bc00711b90046057804f0022052c00b803d13d600940008341004e05b46c2841d1b020fe4342804505961e742e5805104424bc40a34011807a013c4f58025000202dc1a08027218a19ec6c2841d1b02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36243 : (runProg 6 (evenMask 217) (s36243,get4 s36243 0) p36243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s36243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R (R Z7728 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u7 Z719 7),(R (R Z4813 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R (R (R Z5552 u29 29) u48 48) u93 93),Z1558,Z1558⟩,⟨(R u57 Z2524 57),Z6436,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),(R Z4957 u14 14),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,Z5699,Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R (R Z6696 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4114 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1107,(R (R (R Z5228 u29 29) u48 48) u93 93),Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z6034,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4434,Z548,Z548⟩,⟨(R u84 Z1227 84),Z5403,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2241,Z6236,Z2241,Z2241⟩,⟨Z3335,Z7275,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7809 u104 104),(R u65 Z22 65)⟩,⟨Z758,Z4834,Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5570 u29 29) u48 48) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6488 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3866,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z928,(R Z4979 u14 14),Z928,Z928⟩,⟨Z1817,(R (R Z5818 u45 45) u48 48),Z1817,Z1817⟩,⟨(R u63 Z2842 63),Z6744,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4254,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z5281,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6094 u52 52) u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3046 121),Z7044,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z577,(R (R Z4624 u45 45) u48 48),Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2277,(R (R Z6288 u52 52) u116 116),Z2277,Z2277⟩,⟨Z3385,Z7453,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R (R Z7851 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z800,(R Z4880 u45 45),Z800,Z800⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z6584 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z313 7),Z3982,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1853,(R Z5850 u48 48),Z1853,Z1853⟩,⟨Z2888,Z6795,Z2888,Z2888⟩⟩,⟨⟨Z477,Z4317,Z477,Z477⟩,⟨(R u71 Z1172 71),Z5322,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6144,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3195 126),(R Z7140 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,(R Z4734 u14 14),Z599,Z599⟩,⟨(R Z1364 u28 28),(R Z5483 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u110 110),(R (R Z6342 u52 52) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R (R Z7520 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨(R u65 Z847 65),(R Z4924 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u42 Z1732 42),Z5641,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6644,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4058 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u93 93),Z5199,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1905 102),Z5976,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),(R (R Z6861 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,(R (R (R Z4393 u29 29) u48 48) u93 93),Z518,Z518⟩,⟨(R Z1207 u20 20),Z5347,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,Z6188,Z2213,Z2213⟩,⟨(R u126 Z3302 126),Z7208,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,(R Z4777 u48 48),Z683,Z683⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2453 u127 127),Z6392,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3519,(R (R Z7616 u52 52) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R (R Z7780 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z725 7),(R (R (R Z4819 u29 29) u48 48) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1571 63),(R (R Z5556 u29 29) u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2541 121),(R (R Z6444 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z187 84),Z3833,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z897,(R Z4962 u14 14),Z897,Z897⟩,⟨Z1791,(R Z5793 u45 45),Z1791,Z1791⟩,⟨(R u63 Z2827 63),(R (R Z6704 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4197 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1116,(R (R Z5232 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z6046,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6964,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z555,(R Z4486 u48 48),Z555,Z555⟩,⟨(R u57 Z1239 57),Z5415,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2246 42),Z6244,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3351,(R Z7284 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z7819,(R u65 Z27 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z4842 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u92 Z1643 92),(R (R Z5575 u29 29) u93 93),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2610 u116 116),Z6512,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R Z940 u20 20),(R Z4985 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R Z5824 u45 45),Z1822,Z1822⟩,⟨Z2855,Z6753,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z431 65),Z4263,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R Z5288 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6104,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z3059 121),Z7069,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,(R Z4639 u45 45),Z581,Z581⟩,⟨(R u92 Z1315 92),Z5439,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2287,Z6298,Z2287,Z2287⟩,⟨Z3413,(R Z7463 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z807,(R Z4887 u48 48),Z807,Z807⟩,⟨(R u65 Z1695 65),Z5621,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R (R Z6594 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3994 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5038 u14 14) u48 48),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5858,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2913,Z6814,Z2913,Z2913⟩⟩,⟨⟨(R Z488 u106 106),(R Z4340 u45 45),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1182,(R (R Z5328 u29 29) u93 93),Z1182,Z1182⟩,⟨(R u42 Z2151 42),Z6154,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3201 126),(R (R Z7150 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4739 u14 14),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u92 Z1373 92),(R Z5490 u48 48),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6352,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3472,(R Z7541 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4937 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1750 102),(R Z5672 u45 45),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2767,(R Z6656 u104 104),Z2767,Z2767⟩⟩,⟨⟨Z334,(R Z4062 u14 14),Z334,Z334⟩,⟨(R Z1075 u93 93),(R (R Z5208 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1956 102),Z5988,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z523,(R (R Z4399 u29 29) u93 93),Z523,Z523⟩,⟨Z1212,(R Z5356 u48 48),Z1212,Z1212⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨(R Z3315 u127 127),(R (R Z7225 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z692,Z4782,Z692,Z692⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5517 u29 29) u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6400,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3527,Z7639,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R (R (R Z7789 u52 52) u104 104) u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),(R (R Z4823 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5561 u29 29) u45 45) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6452,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨Z2831,(R (R Z6712 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z392 1),Z4220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z6054,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4502,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u57 Z1251 57),(R (R (R Z5423 u29 29) u45 45) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2256 42),Z6260,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3357,(R (R Z7290 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7828 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z788,(R Z4869 u48 48),Z788,Z788⟩,⟨(R u92 Z1650 92),(R (R Z5581 u29 29) u93 93),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2626,Z6520,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z291 102),Z3885,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z945 84),(R (R Z4994 u14 14) u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R Z5830 u45 45),Z1829,Z1829⟩,⟨Z2864,(R (R Z6762 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u42 Z450 42),Z4291,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u7 Z1149 7),Z5303,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6118,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7083,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z586 92),Z4682,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1326 92),Z5451,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2292 u106 106),Z6314,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3427,Z7473,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4892,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5627 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z6616,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4014,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1027,(R Z5047 u14 14),Z1027,Z1027⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R Z2928 u104 104),(R (R Z6827 u52 52) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z493,(R (R Z4369 u29 29) u93 93),Z493,Z493⟩,⟨Z1196,(R (R Z5335 u29 29) u93 93),Z1196,Z1196⟩,⟨Z2194,Z6166,Z2194,Z2194⟩,⟨(R u126 Z3208 126),(R (R Z7168 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z638,(R Z4747 u14 14),Z638,Z638⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨Z2432,Z6360,Z2432,Z2432⟩,⟨Z3491,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,(R Z4943 u14 14),Z873,Z873⟩,⟨(R Z1762 u106 106),Z5678,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2800 126),Z6672,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4071 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5214 u45 45),Z1082,Z1082⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6008,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2955 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,(R (R Z4407 u29 29) u93 93),Z538,Z538⟩,⟨(R u84 Z1219 84),Z5387,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,(R Z6216 u104 104),Z2230,Z2230⟩,⟨Z3320,Z7244,Z3320,Z3320⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4799 u29 29) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1539 126),(R (R (R Z5524 u29 29) u45 45) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6414,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3534,(R (R Z7671 u52 52) u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R (R Z7796 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4830 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5566 u29 29) u48 48) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2560,(R Z6476 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z909,(R (R (R Z4974 u14 14) u29 29) u93 93),Z909,Z909⟩,⟨Z1813,Z5809,Z1813,Z1813⟩,⟨Z2837,(R (R Z6729 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),Z4233,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1127,Z5256,Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z6066,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7025 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z573,(R Z4595 u48 48),Z573,Z573⟩,⟨(R u121 Z1276 121),(R (R Z5427 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2273,(R Z6276 u104 104),Z2273,Z2273⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R (R Z7838 u52 52) u116 116),Z35⟩,⟨Z796,Z4873,Z796,Z796⟩,⟨Z1659,(R Z5590 u45 45),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z6532,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3939,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z952 84),(R Z5023 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1842 u52 52),(R Z5844 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2875 u127 127),(R Z6788 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4307,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1165 71),Z5314,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u92 Z3116 92),Z7107,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z590,Z4702,Z590,Z590⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨Z2336,Z6324,Z2336,Z2336⟩,⟨Z3437,(R (R Z7488 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z827 1),Z4901,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u42 Z1714 42),(R Z5634 u48 48),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2732,Z6632,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z326 71),Z4033,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1050,(R Z5054 u14 14),Z1050,Z1050⟩,⟨(R u102 Z1899 102),Z5962,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2940 57),Z6848,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,(R (R Z4374 u29 29) u93 93),Z509,Z509⟩,⟨(R Z1203 u20 20),Z5340,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,Z6176,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7199,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4770 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u92 Z1426 92),Z5504,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2448 u127 127),Z6376,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3501,(R (R Z7603 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z884,(R Z4949 u14 14),Z884,Z884⟩,⟨Z1771,(R Z5685 u45 45),Z1771,Z1771⟩,⟨(R u126 Z2809 126),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4101 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5222 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R (R Z6022 u52 52) u116 116),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R (R Z6881 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z544,(R (R Z4413 u29 29) u93 93),Z544,Z544⟩,⟨Z1223,(R Z5394 u45 45),Z1223,Z1223⟩,⟨Z2237,(R (R Z6226 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3325,(R Z7267 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R Z4806 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R (R Z5528 u29 29) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),Z6426,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3548,(R (R Z7703 u52 52) u116 116),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R (R Z7774 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z720 7),(R (R Z4814 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R (R Z5553 u29 29) u93 93),Z1559,Z1559⟩,⟨(R u57 Z2525 57),Z6438,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u84 Z183 84),Z3828,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z891 84),(R (R Z4959 u14 14) u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5702,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6698,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4191,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R (R Z5229 u29 29) u93 93),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6036,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z550,Z4436,Z550,Z550⟩,⟨Z1228,Z5405,Z1228,Z1228⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨Z3337,(R (R Z7276 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3617,(R (R (R Z7810 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨Z764,Z4836,Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5572 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6492,Z2596,Z2596⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z932,(R Z4982 u14 14),Z932,Z932⟩,⟨Z1818,(R (R Z5819 u45 45) u48 48),Z1818,Z1818⟩,⟨(R u63 Z2843 63),(R (R Z6746 u52 52) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4257 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z5282,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u38 38),(R (R Z6096 u52 52) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3047 121),Z7046,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4633 u45 45),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5435 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2278,Z6292,Z2278,Z2278⟩,⟨Z3386,(R Z7456 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z802,(R Z4883 u48 48),Z802,Z802⟩,⟨(R u65 Z1689 65),(R Z5618 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6586,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z3986,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5032 u14 14) u45 45),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1859,Z5853,Z1859,Z1859⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6804 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z478,Z4319,Z478,Z478⟩,⟨(R u71 Z1174 71),Z5324,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6148,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3197 126),Z7141,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4736 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1365 u28 28),(R Z5484 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R (R Z6344 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3469,Z7535,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨(R u65 Z849 65),(R Z4925 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1739 102),Z5643,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6646 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4059 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,Z5202,Z1072,Z1072⟩,⟨Z1911,Z5978,Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6864 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,(R (R (R Z4394 u29 29) u48 48) u93 93),Z519,Z519⟩,⟨(R Z1208 u20 20),Z5349,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2217,Z6192,Z2217,Z2217⟩,⟨(R u126 Z3304 126),(R (R Z7213 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z686,Z4778,Z686,Z686⟩,⟨(R u92 Z1432 92),(R (R (R Z5514 u29 29) u48 48) u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2486,(R (R Z6394 u52 52) u116 116),Z2486,Z2486⟩,⟨Z3521,(R Z7624 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,Z7783,(R u1 Z10 1)⟩,⟨(R u71 Z733 71),(R (R Z4820 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1572 63),(R (R Z5557 u29 29) u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z189,Z3835,Z189,Z189⟩,⟨(R u84 Z901 84),(R Z4963 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1794,(R Z5796 u48 48),Z1794,Z1794⟩,⟨Z2828,Z6706,Z2828,Z2828⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4199 u29 29) u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1118,(R (R Z5233 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6048,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R u57 Z1244 57),(R (R Z5418 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,Z6248,Z2250,Z2250⟩,⟨Z3352,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7824 u104 104),(R u65 Z28 65)⟩,⟨(R Z783 u48 48),Z4845,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u92 Z1644 92),(R (R Z5577 u29 29) u93 93),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2611,(R Z6514 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u102 Z288 102),Z3882,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z941 u20 20),(R Z4986 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1823,(R Z5825 u45 45),Z1823,Z1823⟩,⟨Z2857,Z6757,Z2857,Z2857⟩⟩,⟨⟨Z436,Z4266,Z436,Z436⟩,⟨(R u7 Z1145 7),(R Z5289 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z7078,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4666 u48 48),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1316 92),Z5440,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2289 u106 106),Z6300,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3422,(R Z7469 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,Z4889,Z809,Z809⟩,⟨(R u65 Z1698 65),Z5622,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R (R Z6596 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3995 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5040 u14 14) u48 48),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1868 u116 116),Z5860,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6815,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4342 u48 48),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1184,(R (R (R Z5332 u29 29) u45 45) u93 93),Z1184,Z1184⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6160,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3203 126),(R (R Z7156 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z626,(R (R Z4743 u14 14) u45 45),Z626,Z626⟩,⟨(R u92 Z1375 92),Z5494,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2428,Z6354,Z2428,Z2428⟩,⟨Z3475,(R Z7547 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R (R (R Z4938 u14 14) u29 29) u93 93),Z859,Z859⟩,⟨(R u102 Z1751 102),(R Z5673 u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4067 u14 14) u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5209,Z1076,Z1076⟩,⟨(R u102 Z1957 102),Z5994,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),Z6871,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z526,(R (R Z4400 u29 29) u93 93),Z526,Z526⟩,⟨(R u84 Z1213 84),Z5361,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4785 u29 29) u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5518 u29 29) u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6402,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3528,(R (R Z7641 u52 52) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R Z7790 u104 104),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R (R Z4824 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5562 u29 29) u45 45) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2550 121),Z6460,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),(R (R (R (R Z4971 u14 14) u29 29) u45 45) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1802,Z5803,Z1802,Z1802⟩,⟨Z2832,Z6717,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z396 1),(R Z4221 u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1124,Z5243,Z1124,Z1124⟩,⟨(R u71 Z2019 71),Z6056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z6990 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4506,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1256 u29 29),(R (R (R Z5424 u29 29) u48 48) u93 93),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u42 Z2257 42),Z6264,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3359,(R (R Z7292 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7829,(R u65 Z32 65)⟩,⟨Z791,Z4870,Z791,Z791⟩,⟨(R u92 Z1651 92),(R (R Z5582 u29 29) u93 93),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2629,Z6524,Z2629,Z2629⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z947 84),(R Z4998 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5832 u45 45),Z1831,Z1831⟩,⟨(R Z2872 u127 127),Z6773,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u42 Z455 42),Z4299,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u71 Z1158 71),Z5304,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z6120,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7084,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z587,Z4683,Z587,Z587⟩,⟨(R u92 Z1328 92),Z5452,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2294 u106 106),Z6316,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3428,(R Z7480 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4894,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5629 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),Z6620,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4022 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R Z5048 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5956,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6830,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z497,(R (R Z4370 u29 29) u93 93),Z497,Z497⟩,⟨Z1197,(R (R Z5336 u29 29) u93 93),Z1197,Z1197⟩,⟨Z2196,Z6168,Z2196,Z2196⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7181,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4748 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5499,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2434,Z6366,Z2434,Z2434⟩,⟨Z3495,(R (R Z7562 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z881,(R Z4946 u14 14),Z881,Z881⟩,⟨Z1765,(R (R Z5680 u45 45) u48 48),Z1765,Z1765⟩,⟨(R u126 Z2803 126),(R Z6674 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4073 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5217,Z1088,Z1088⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6012 u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z540,(R (R Z4409 u29 29) u93 93),Z540,Z540⟩,⟨(R u84 Z1220 84),Z5388,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2232,Z6218,Z2232,Z2232⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u110 110),Z4801,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1541 126),(R (R (R Z5525 u29 29) u48 48) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6416,Z2507,Z2507⟩,⟨Z3545,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7800,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R Z4831 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R (R Z5567 u29 29) u48 48) u93 93),Z1606,Z1606⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6480,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,(R (R (R Z4975 u14 14) u29 29) u93 93),Z910,Z910⟩,⟨Z1814,Z5811,Z1814,Z1814⟩,⟨Z2838,Z6731,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),Z4241,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1128,(R Z5277 u45 45),Z1128,Z1128⟩,⟨(R Z2024 u104 104),Z6068,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3032 57),(R (R Z7032 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z574,Z4602,Z574,Z574⟩,⟨(R u121 Z1277 121),(R (R Z5428 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z6280,Z2274,Z2274⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R (R Z7844 u52 52) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z797,Z4874,Z797,Z797⟩,⟨(R u1 Z1663 1),(R Z5591 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),Z6572,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3947 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,(R Z5024 u14 14),Z969,Z969⟩,⟨(R Z1843 u52 52),(R Z5845 u48 48),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2876 u127 127),Z6789,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z467,Z4308,Z467,Z467⟩,⟨(R u71 Z1167 71),Z5318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u116 116),Z7119,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u92 Z591 92),Z4709,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1358,Z5478,Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z6328,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z4921 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,Z5638,Z1715,Z1715⟩,⟨Z2735,(R Z6636 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4035,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z5193,Z1053,Z1053⟩,⟨(R u102 Z1900 102),Z5964,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2941 57),Z6852,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,(R (R Z4375 u29 29) u93 93),Z512,Z512⟩,⟨(R Z1204 u20 20),Z5343,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7200 u52 52) u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,Z4771,Z679,Z679⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5506,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2450 u127 127),Z6378,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3503,(R Z7613 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3809,Z163,Z163⟩,⟨(R Z885 u20 20),(R Z4950 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R Z5691 u48 48),Z1773,Z1773⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6688 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4102 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5223 u29 29) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z6024 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z545,(R (R Z4414 u29 29) u93 93),Z545,Z545⟩,⟨Z1224,(R Z5397 u48 48),Z1224,Z1224⟩,⟨Z2238,(R (R Z6228 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3326,(R (R Z7270 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4807,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R (R Z5529 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),Z6428,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3550,Z7708,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7775,(R u1 Z5 1)⟩,⟨(R u7 Z722 7),(R (R Z4817 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1560 63),(R (R Z5554 u29 29) u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2535 121),Z6440,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3829,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z892 84),(R Z4960 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,(R Z5790 u45 45),Z1789,Z1789⟩,⟨Z2825,Z6700,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4192,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1110,(R (R Z5230 u29 29) u93 93),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6040,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6955,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z551,Z4449,Z551,Z551⟩,⟨Z1232,Z5409,Z1232,Z1232⟩,⟨(R u42 Z2244 42),Z6240,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3339,Z7277,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7813 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z775,Z4840,Z775,Z775⟩,⟨(R u92 Z1637 92),(R (R Z5573 u29 29) u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2607 u116 116),Z6500,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3875,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z935,(R (R Z4983 u14 14) u45 45),Z935,Z935⟩,⟨Z1819,(R (R Z5820 u45 45) u48 48),Z1819,Z1819⟩,⟨Z2852,Z6749,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4258 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5283,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6100,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3048 121),Z7049,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z579,(R Z4636 u45 45),Z579,Z579⟩,⟨(R (R Z1312 u28 28) u58 58),Z5437,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2285,Z6294,Z2285,Z2285⟩,⟨Z3388,(R (R Z7459 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,(R Z4884 u48 48),Z805,Z805⟩,⟨(R u65 Z1692 65),Z5619,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6588,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5034 u14 14) u45 45),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5854,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6811,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨(R u71 Z1175 71),Z5325,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6150 u104 104),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3199 126),(R (R Z7143 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z4737 u14 14) u29 29) u93 93),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1366 u28 28),(R Z5485 u45 45),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 Z2418 63),Z6348,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3470,(R (R Z7537 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z4928 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z5644,Z1741,Z1741⟩,⟨Z2761,(R (R Z6648 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4060 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u93 93),Z5205,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1914,Z5980,Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z520,(R (R (R Z4395 u29 29) u48 48) u93 93),Z520,Z520⟩,⟨(R u84 Z1209 84),Z5354,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2219,Z6198,Z2219,Z2219⟩,⟨(R u126 Z3305 126),Z7220,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z689,Z4779,Z689,Z689⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5515 u29 29) u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2487,(R (R Z6396 u52 52) u116 116),Z2487,Z2487⟩,⟨Z3522,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R (R Z7785 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u71 Z736 71),(R (R Z4821 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1574 u29 29),(R (R (R (R Z5559 u29 29) u45 45) u48 48) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R (R (R Z4966 u14 14) u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1796,(R Z5798 u48 48),Z1796,Z1796⟩,⟨Z2829,Z6708,Z2829,Z2829⟩⟩,⟨⟨Z387,(R (R Z4200 u29 29) u93 93),Z387,Z387⟩,⟨Z1119,Z5238,Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6050,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6978,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z561,Z4494,Z561,Z561⟩,⟨(R u57 Z1245 57),(R (R Z5419 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2251,Z6252,Z2251,Z2251⟩,⟨Z3353,(R (R Z7288 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R (R (R Z7825 u52 52) u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z785,Z4847,Z785,Z785⟩,⟨Z1646,(R (R Z5578 u29 29) u93 93),Z1646,Z1646⟩,⟨(R Z2612 u116 116),(R Z6516 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3883,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z942 u20 20),(R Z4987 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5828 u45 45),Z1825,Z1825⟩,⟨Z2858,Z6760,Z2858,Z2858⟩⟩,⟨⟨Z440,Z4278,Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z5296 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6112,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3071,Z7079,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4673,Z583,Z583⟩,⟨(R u92 Z1317 92),(R Z5446 u45 45),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2290 u106 106),Z6304,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3424,Z7471,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,Z4890,Z810,Z810⟩,⟨(R u65 Z1700 65),Z5623,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6598,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3996 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5042 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5864,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2926 u116 116),(R (R Z6816 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),Z4350,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1186,(R (R (R Z5333 u29 29) u48 48) u93 93),Z1186,Z1186⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6162 u52 52) u116 116),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3204 126),Z7157,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R Z4745 u14 14),Z629,Z629⟩,⟨(R u92 Z1377 92),Z5495,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2429,Z6356,Z2429,Z2429⟩,⟨Z3488,Z7549,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4939 u14 14),Z864,Z864⟩,⟨Z1754,Z5674,Z1754,Z1754⟩,⟨Z2770,(R (R Z6666 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4068 u14 14) u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2953 121),(R (R Z6872 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z532,(R (R Z4402 u29 29) u93 93),Z532,Z532⟩,⟨(R u84 Z1215 84),(R Z5383 u48 48),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨Z3318,Z7231,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u110 110),Z4787,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5519 u29 29) u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2503 u110 110),Z6404,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3530,Z7656,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R (R Z7792 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),Z4826,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5563 u29 29) u45 45) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2551 121),Z6468,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R (R Z4972 u14 14) u29 29) u48 48) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,Z5804,Z1805,Z1805⟩,⟨(R u63 Z2833 63),Z6719,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4229,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1125,Z5244,Z1125,Z1125⟩,⟨(R u71 Z2021 71),Z6058,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7007 u52 52) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4590 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1270 121),(R (R Z5425 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2258 42),Z6268,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3372,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R (R Z7830 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z794,Z4871,Z794,Z794⟩,⟨Z1652,(R (R Z5584 u29 29) u93 93),Z1652,Z1652⟩,⟨Z2632,(R (R Z6526 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z293 102),Z3895,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z948 84),(R Z4999 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5835 u45 45),Z1833,Z1833⟩,⟨(R Z2873 u127 127),(R (R Z6777 u52 52) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u42 Z456 42),Z4303,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u71 Z1161 71),Z5307,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7100,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z588 92),Z4686,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1339,(R Z5474 u48 48),Z1339,Z1339⟩,⟨Z2332,Z6318,Z2332,Z2332⟩,⟨Z3433,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),Z4896,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5632 u48 48),Z1706,Z1706⟩,⟨Z2665,(R (R Z6622 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),Z4025,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z5049 u14 14),Z1046,Z1046⟩,⟨(R (R Z1895 u38 38) u45 45),Z5958,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6835,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z499,(R (R Z4371 u29 29) u93 93),Z499,Z499⟩,⟨Z1198,(R (R Z5337 u29 29) u93 93),Z1198,Z1198⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨(R u63 Z3231 63),Z7195,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4749 u14 14),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 Z1423 92),Z5500,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2438,Z6368,Z2438,Z2438⟩,⟨Z3498,(R (R Z7576 u52 52) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,⟨Z882,(R Z4947 u14 14),Z882,Z882⟩,⟨Z1767,(R Z5682 u45 45),Z1767,Z1767⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6680 u104 104),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4074 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5218,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6016,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2957 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z541,(R (R Z4411 u29 29) u93 93),Z541,Z541⟩,⟨(R u84 Z1221 84),(R (R Z5390 u45 45) u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2233,Z6220,Z2233,Z2233⟩,⟨Z3322,(R (R Z7263 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z705,Z4804,Z705,Z705⟩,⟨(R u126 Z1542 126),(R (R Z5526 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7683 u52 52) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7801 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),Z4832,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R (R (R Z5568 u29 29) u48 48) u93 93),Z1614,Z1614⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6484,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z915,(R (R (R Z4976 u14 14) u29 29) u93 93),Z915,Z915⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨(R u63 Z2839 63),Z6733,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z5278 u48 48),Z1129,Z1129⟩,⟨Z2036,Z6076,Z2036,Z2036⟩,⟨(R u57 Z3033 57),Z7038,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u92 Z575 92),Z4603,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1282 u93 93),(R (R Z5429 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2275,Z6284,Z2275,Z2275⟩,⟨Z3382,(R Z7418 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R (R (R Z7846 u52 52) u104 104) u116 116),(R u1 Z37 1)⟩,⟨Z798,(R (R Z4876 u45 45) u48 48),Z798,Z798⟩,⟨(R u1 Z1666 1),Z5593,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6576,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),(R Z3974 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R Z5025 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1846,(R Z5847 u48 48),Z1846,Z1846⟩,⟨(R Z2877 u127 127),(R (R Z6791 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z469,(R (R Z4314 u29 29) u93 93),Z469,Z469⟩,⟨(R u71 Z1169 71),(R Z5319 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7126 u52 52) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u92 Z592 92),Z4711,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R Z1362 u28 28),Z5479,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u110 110),(R Z6332 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3443,(R (R Z7510 u52 52) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R Z4922 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1720 42),Z5639,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6638,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4038,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R (R Z5194 u29 29) u93 93),Z1056,Z1056⟩,⟨(R u102 Z1902 102),Z5968,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2945 57),(R (R Z6854 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R (R Z4386 u29 29) u93 93),Z514,Z514⟩,⟨(R Z1205 u20 20),(R Z5344 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7203,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4772,Z680,Z680⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5509 u29 29) u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2451 u127 127),Z6380,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z886 u20 20),(R (R (R Z4952 u14 14) u29 29) u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1779,Z5696,Z1779,Z1779⟩,⟨(R u126 Z2813 126),Z6690,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4105 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,(R (R Z5226 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6903,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R (R Z4415 u29 29) u93 93),Z546,Z546⟩,⟨(R u84 Z1225 84),(R Z5398 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2239,Z6230,Z2239,Z2239⟩,⟨Z3328,(R Z7273 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4809,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u93 93),(R (R Z5530 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2518 57),(R Z6430 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3555,(R (R Z7710 u52 52) u116 116),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R Z7777 u104 104),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),(R (R (R Z4818 u29 29) u45 45) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),(R (R Z5555 u29 29) u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2538 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3830,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z894 84),(R Z4961 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R Z5792 u45 45),Z1790,Z1790⟩,⟨Z2826,(R (R Z6702 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R (R Z5231 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6044,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6957 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z553,Z4478,Z553,Z553⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨(R u42 Z2245 42),Z6242,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3341,Z7279,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z7814,(R u65 Z26 65)⟩,⟨(R Z779 u14 14),(R Z4841 u45 45),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u92 Z1638 92),(R (R Z5574 u29 29) u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2608 u116 116),Z6508,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3880,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z938 u20 20),(R (R Z4984 u14 14) u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1820,(R (R Z5821 u45 45) u48 48),Z1820,Z1820⟩,⟨Z2854,Z6751,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4259 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R (R Z5285 u45 45) u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u48 48),Z6102,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3058 121),(R (R Z7051 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4637 u45 45),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2286,Z6296,Z2286,Z2286⟩,⟨Z3390,Z7461,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z806,(R Z4886 u48 48),Z806,Z806⟩,⟨(R u65 Z1694 65),Z5620,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6592,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3993 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R (R Z5037 u14 14) u48 48),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1866 u104 104),Z5857,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6813 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z487,Z4334,Z487,Z487⟩,⟨Z1177,(R (R Z5327 u29 29) u93 93),Z1177,Z1177⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6152 u104 104),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3200 126),Z7144,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R Z4738 u14 14),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u92 Z1372 92),(R Z5488 u48 48),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u63 Z2420 63),Z6350,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3471,Z7539,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z4933 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1744 102),Z5647,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2766,Z6652,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z333 71),(R Z4061 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1074 u93 93),Z5206,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1923,Z5984,Z1923,Z1923⟩,⟨(R u121 Z2950 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z522,(R (R (R Z4396 u29 29) u48 48) u93 93),Z522,Z522⟩,⟨Z1210,(R Z5355 u45 45),Z1210,Z1210⟩,⟨Z2220,Z6200,Z2220,Z2220⟩,⟨(R u126 Z3306 126),Z7223,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z690,Z4781,Z690,Z690⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5516 u29 29) u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2499,Z6398,Z2499,Z2499⟩,⟨Z3524,(R (R Z7628 u52 52) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z7787 u104 104),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),(R (R Z4822 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u93 93),(R (R (R Z5560 u29 29) u45 45) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2547 121),Z6450,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),(R (R (R Z4967 u14 14) u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1797,(R Z5800 u48 48),Z1797,Z1797⟩,⟨(R u63 Z2830 63),(R (R Z6710 u52 52) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,(R Z5239 u45 45),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z6980 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4498,Z564,Z564⟩,⟨(R u57 Z1250 57),(R (R Z5422 u29 29) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,Z6258,Z2252,Z2252⟩,⟨Z3355,Z7289,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7827,(R u65 Z30 65)⟩,⟨Z787,(R Z4868 u45 45),Z787,Z787⟩,⟨(R u92 Z1649 92),(R (R Z5579 u29 29) u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2613,Z6518,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z943,(R Z4988 u14 14),Z943,Z943⟩,⟨Z1827,(R Z5829 u45 45),Z1827,Z1827⟩,⟨Z2863,Z6761,Z2863,Z2863⟩⟩,⟨⟨(R u42 Z444 42),(R Z4287 u48 48),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6114,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7080 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),Z4681,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1325 92),Z5449,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z2291 u106 106),Z6308,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3425,(R (R Z7472 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨(R u65 Z1701 65),(R (R Z5625 u45 45) u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6600,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z5044 u14 14),Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u116 116),Z5866,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6818,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z492 u106 106),Z4362,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1191,(R (R Z5334 u29 29) u93 93),Z1191,Z1191⟩,⟨Z2189,(R (R Z6164 u52 52) u116 116),Z2189,Z2189⟩,⟨(R u126 Z3206 126),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R Z4746 u14 14),Z632,Z632⟩,⟨Z1384,Z5496,Z1384,Z1384⟩,⟨Z2431,Z6358,Z2431,Z2431⟩,⟨Z3489,(R (R Z7550 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z871,(R Z4940 u14 14),Z871,Z871⟩,⟨(R u102 Z1757 102),Z5676,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2771,(R (R Z6668 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z337 7),(R Z4069 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6004,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2954 121),(R Z6875 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z535,(R (R Z4403 u29 29) u93 93),Z535,Z535⟩,⟨Z1217,Z5384,Z1217,Z1217⟩,⟨Z2226,Z6212,Z2226,Z2226⟩,⟨Z3319,Z7241,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u110 110),Z4790,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 Z1443 92),(R (R Z5523 u29 29) u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6408,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3531,(R (R Z7658 u52 52) u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7793,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z4829,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5564 u29 29) u45 45) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2556,Z6472,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z908,(R (R (R Z4973 u14 14) u29 29) u93 93),Z908,Z908⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨(R u63 Z2836 63),Z6720,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4232,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1126,(R Z5251 u48 48),Z1126,Z1126⟩,⟨(R u71 Z2022 71),Z6060,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7020 u52 52) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4594 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1271 121),(R (R Z5426 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨Z3373,(R (R Z7393 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R (R Z7835 u52 52) u104 104) u116 116),(R u65 Z34 65)⟩,⟨Z795,Z4872,Z795,Z795⟩,⟨Z1656,Z5589,Z1656,Z1656⟩,⟨(R Z2634 u52 52),(R (R Z6528 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z294,(R Z3899 u14 14),Z294,Z294⟩,⟨(R u84 Z950 84),(R Z5000 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,(R Z5843 u48 48),Z1836,Z1836⟩,⟨Z2874,Z6780,Z2874,Z2874⟩⟩,⟨⟨(R u42 Z460 42),Z4306,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u71 Z1163 71),(R (R Z5313 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u92 Z3107 92),Z7104,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z589 92),Z4688,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨Z2334,Z6320,Z2334,Z2334⟩,⟨Z3434,(R (R Z7484 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z825 1),Z4898,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R Z5633 u48 48),Z1712,Z1712⟩,⟨Z2719,Z6628,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4026,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),(R Z5051 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1897 u45 45),Z5960,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2939 57),(R (R Z6837 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,(R (R Z4373 u29 29) u93 93),Z503,Z503⟩,⟨Z1202,(R (R Z5338 u29 29) u93 93),Z1202,Z1202⟩,⟨Z2202,Z6174,Z2202,Z2202⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7198,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),Z4769,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5503,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2440,Z6372,Z2440,Z2440⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3805,Z159,Z159⟩,⟨Z883,(R Z4948 u14 14),Z883,Z883⟩,⟨Z1770,(R Z5683 u45 45),Z1770,Z1770⟩,⟨(R u126 Z2807 126),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4086 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5220,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6020,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z2958 121),Z6880,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z543,(R (R Z4412 u29 29) u93 93),Z543,Z543⟩,⟨Z1222,(R Z5391 u45 45),Z1222,Z1222⟩,⟨Z2236,Z6224,Z2236,Z2236⟩,⟨Z3324,Z7265,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),(R Z4805 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z5527 u29 29) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z6424,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7701,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7808 u104 104),(R u65 Z21 65)⟩,⟨Z754,Z4833,Z754,Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5569 u29 29) u48 48) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6486 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3864,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z917,(R (R (R Z4977 u14 14) u29 29) u93 93),Z917,Z917⟩,⟨Z1816,Z5814,Z1816,Z1816⟩,⟨(R u63 Z2840 63),Z6739,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z5279,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2049,Z6080,Z2049,Z2049⟩,⟨(R u57 Z3034 57),Z7042,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z576,Z4614,Z576,Z576⟩,⟨Z1288,Z5431,Z1288,Z1288⟩,⟨Z2276,(R (R Z6286 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3384,(R (R Z7421 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7849 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z799,(R Z4878 u45 45),Z799,Z799⟩,⟨(R u1 Z1668 1),Z5594,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2652,Z6580,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),(R Z3976 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5026 u14 14),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1848,(R Z5848 u48 48),Z1848,Z1848⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨Z472,(R (R Z4316 u29 29) u93 93),Z472,Z472⟩,⟨(R u71 Z1171 71),Z5321,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u106 106),Z6136,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7137,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z594,Z4716,Z594,Z594⟩,⟨(R Z1363 u28 28),(R Z5482 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u110 110),Z6340,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4923 u14 14) u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1726 42),Z5640,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6640,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4042,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z5195,Z1062,Z1062⟩,⟨(R u102 Z1903 102),Z5972,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),Z6855,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,(R (R (R Z4391 u29 29) u45 45) u93 93),Z515,Z515⟩,⟨Z1206,Z5346,Z1206,Z1206⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u126 Z3301 126),Z7204,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z681,Z4775,Z681,Z681⟩,⟨(R u92 Z1430 92),(R (R Z5512 u29 29) u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2452 u127 127),Z6390,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3517,Z7615,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3826,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z887 u20 20),(R Z4953 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,Z5698,Z1782,Z1782⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6694 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4108 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R (R (R Z5227 u29 29) u45 45) u93 93),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4416 u29 29) u93 93),Z547,Z547⟩,⟨(R u84 Z1226 84),(R Z5401 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2240,Z6232,Z2240,Z2240⟩,⟨Z3333,Z7274,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4811,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R (R Z5551 u29 29) u45 45) u93 93),Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z6432 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R (R Z7716 u52 52) u116 116),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36243 ok36243)
