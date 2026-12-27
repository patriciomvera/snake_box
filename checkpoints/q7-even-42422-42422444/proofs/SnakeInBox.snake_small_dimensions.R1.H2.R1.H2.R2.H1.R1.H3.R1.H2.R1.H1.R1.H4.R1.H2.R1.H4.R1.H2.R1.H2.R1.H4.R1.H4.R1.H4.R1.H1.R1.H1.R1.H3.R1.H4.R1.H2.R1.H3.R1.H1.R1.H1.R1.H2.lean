import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117018060974129252) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 1026926274868314176) (lf 12282355879) (lf 12282355879)) (node (lf 123709085573321) (lf 693631310576697356) (lf 123709085573321) (lf 123709085573321)) (lf 1108019663920054450)) (node (node (lf 106507) (lf 10201235480) (lf 106507) (lf 106507)) (node (lf 62126769446959) (lf 1026943867054456916) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972287513) (lf 10335027226) (lf 48933972287513) (lf 48933972287513)) (lf 3326223)) (node (node (lf 12013756563) (lf 8412679162496524402732) (lf 12013756563) (lf 12013756563)) (node (lf 12953575607) (lf 131957099724906) (lf 12953575607) (lf 12953575607)) (node (lf 140752589619408) (lf 12751257662) (lf 140752589619408) (lf 140752589619408)) (lf 3260743)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (node (lf 14564270277) (lf 16443490398) (lf 14564270277) (lf 14564270277)) (lf 1062978719843958954) (lf 1053925882802143243))) (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 123158187999296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 130851279847436) (lf 5839151171) (lf 5839151171)) (lf 1117028512710705334)) (node (node (lf 11610988677) (lf 9150593950447406153752) (lf 11610988677) (lf 11610988677)) (node (lf 8855301943827497320592) (lf 16643981396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867454570648) (lf 14496235552) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211553)) (node (node (lf 47830433718291) (lf 131952938975276) (lf 47830433718291) (lf 47830433718291)) (node (lf 17181450416) (lf 16442818572) (lf 17181450416) (lf 17181450416)) (node (lf 15772442787) (lf 122059750096976) (lf 15772442787) (lf 15772442787)) (lf 3408215)) (node (node (lf 10625612834976808763408) (lf 8633977046484216512566) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 129207314800843) (lf 76974940848136) (lf 129207314800843) (lf 129207314800843)) (lf 62129856897071) (lf 1008906378532012039))) (node (node (node (lf 1409392645) (lf 7896026202248525037592) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 13422461000) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 999880487445512212) (lf 1761367) (lf 1761367)) (lf 17248952545)) (node (node (lf 1302663) (lf 7379508371979579588652) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 8781397866791225835556) (lf 794715) (lf 794715)) (lf 3309867)) (node (node (lf 18143619751945) (lf 900818887158333492) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 2007072) (lf 55531042054213) (lf 55531042054213)) (lf 13208400242012121219110) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 8486466144289054965814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129756332327052) (lf 747672307484590088) (lf 129756332327052) (lf 129756332327052)) (lf 62129856716849) (lf 125353386082388))) (node (node (node (lf 7231862348606289805445) (lf 900803493995544600) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (node (lf 135254830145746) (lf 11006148630) (lf 135254830145746) (lf 135254830145746)) (lf 3211529)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (node (lf 104465887019174) (lf 126458870415456) (lf 104465887019174) (lf 104465887019174)) (node (lf 1008928926708908190) (lf 118758396592166) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522871)) (node (node (lf 1270031589404983306) (lf 8412679166894570913844) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 98531217785703672605851654) (lf 16443064362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040049) (lf 3424633)) (node (node (lf 12148056197) (lf 8486529194683838267446) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 9127378952) (lf 16040714443) (lf 16040714443)) (lf 974947) (lf 1117010364392734806)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 1116998268757901376) (lf 11879637157) (lf 11879637157)) (node (lf 16175079633) (lf 76970511826956) (lf 16175079633) (lf 16175079633)) (lf 2023543)) (node (node (lf 1155211) (lf 8486466127796380549144) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 15033172052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 91269800181786) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 46732801122323) (lf 8412697176895033917484) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819292335) (lf 134699301470216) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 114362363281476) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013001) (lf 134703328313412) (lf 119311039013001) (lf 119311039013001)) (lf 1941739) (lf 900814492534374444))) (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 125357211287616) (lf 15772000427) (lf 15772000427)) (node (lf 14430134467) (lf 81368558338068) (lf 14430134467) (lf 14430134467)) (lf 206716307161176)) (node (node (lf 253969) (lf 8855464059666025971736) (lf 253969) (lf 253969)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 909831583300042784) (lf 1794139) (lf 1794139)) (lf 3178789)) (node (node (lf 47832447049751) (lf 8043600170231632674868) (lf 47832447049751) (lf 47832447049751)) (node (lf 5570601027) (lf 1103503963892465676) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 882809985267433534) (lf 195719848542244) (lf 195719848542244)) (lf 3342687)) (node (node (lf 87046201075363972919787536) (lf 963870381587464246) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15906513099) (lf 738665108095549448) (lf 15906513099) (lf 15906513099)) (lf 13503521126143398363182) (lf 1080963973643681803))) (node (node (node (lf 4630683653) (lf 8633895965198249279512) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 8486466154184659615816) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 84664543035414) (lf 47834326425623) (lf 47834326425623)) (lf 3187075)) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (node (lf 169328347742228) (lf 8634103167064992415834) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 114360215797796) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 10330573015638421454868) (lf 109963242962996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13490495683) (lf 1103478676735262756) (lf 13490495683) (lf 13490495683)) (lf 16040911015) (lf 3285391)) (node (node (lf 29140078338053) (lf 117659958689846) (lf 29140078338053) (lf 29140078338053)) (node (lf 6376005711) (lf 90169080578056) (lf 6376005711) (lf 6376005711)) (lf 202317723467824) (lf 128651921014868))) (node (node (node (lf 319495) (lf 8486403077401597247512) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 573462) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (node (lf 12819259563) (lf 136354475212896) (lf 12819259563) (lf 12819259563)) (node (lf 53332690018337) (lf 7674728331454972461094) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 1269907) (lf 8634058110177997701172) (lf 1269907) (lf 1269907)) (node (lf 44535120453701) (lf 1103486374122078256) (lf 44535120453701) (lf 44535120453701)) (lf 1925227) (lf 3539321)) (node (node (lf 125906229502117) (lf 8855473083357955145782) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434569) (lf 122054918258696) (lf 62127843434569) (lf 62127843434569)) (lf 679987) (lf 1053962166686400523)))) (node (node (node (node (lf 548875) (lf 16107044875) (lf 548875) (lf 548875)) (node (lf 1368201) (lf 8486466149786613104704) (lf 1368201) (lf 1368201)) (node (lf 123709085524113) (lf 90169349013516) (lf 123709085524113) (lf 123709085524113)) (lf 7986798679)) (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1117018059967332436) (lf 12953460911) (lf 12953460911)) (node (lf 123709622509721) (lf 11140382752) (lf 123709622509721) (lf 123709622509721)) (lf 3293463)) (node (node (lf 10268876947) (lf 119858310889516) (lf 10268876947) (lf 10268876947)) (node (lf 35738356162593) (lf 16442785800) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 13556596806) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 6375596055) (lf 8265006136212335362102) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 134703730999366) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 900818890580885556))) (node (node (node (lf 1335443) (lf 7896017195049270280216) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 136352327729216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981902380672499858) (lf 118757188632596) (lf 981902380672499858) (lf 981902380672499858)) (lf 1153058410315284696)) (node (node (lf 1187979) (lf 8855473066865280729112) (lf 1187979) (lf 1187979)) (node (lf 1482931) (lf 8486529212276024311894) (lf 1482931) (lf 1482931)) (node (lf 12765570287405265141786) (lf 936856480001851424) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 134701180551190) (lf 13624713411) (lf 13624713411)) (lf 15369789605) (lf 3424613)) (node (node (lf 2885984291) (lf 1035927976699134006) (lf 2885984291) (lf 2885984291)) (node (lf 15906513093) (lf 936823494652641288) (lf 15906513093) (lf 15906513093)) (lf 131407411994799) (lf 12885426187))) (node (node (node (lf 11074084997) (lf 7379562404179991855128) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 8412697192288196706376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511405016791359471638) (lf 909811792090447894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293443)) (node (node (lf 1140957193) (lf 8043600165833586163756) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 8855473103149164445786) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 8191291207615796346916) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 119307280490633) (lf 1026919677798547508) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369543813) (lf 134701180829732) (lf 15369543813) (lf 15369543813)) (lf 1892581) (lf 3457393)) (node (node (lf 11611185315) (lf 9150566945342316298294) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 7010510420318724866056) (lf 7449731147) (lf 7449731147)) (lf 141303419363537) (lf 131948912214027))) (node (node (node (lf 1122313) (lf 963853888913047576) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1035945568885194836) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 15972810774) (lf 53332287348761) (lf 53332287348761)) (lf 3260685)) (node (node (lf 936845489248239752) (lf 1026915279752036396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12752142506) (lf 128658162139236) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179345) (lf 107763548586026) (lf 123710025179345) (lf 123710025179345)) (lf 3522881)) (node (node (lf 14698111123) (lf 8412724202890844700724) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453641) (lf 1103503966308384816) (lf 44535120453641) (lf 44535120453641)) (lf 1630363545429098538) (lf 3383707)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 62127843385361) (lf 7674701293364533772296) (lf 62127843385361) (lf 62127843385361)) (lf 2007251) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715389545532692463640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 119859653066816) (lf 1450121) (lf 1450121)) (node (lf 5839167571) (lf 111060070252556) (lf 5839167571) (lf 5839167571)) (lf 16712130743)) (node (node (lf 9731940485) (lf 119856968712216) (lf 9731940485) (lf 9731940485)) (node (lf 16174686381) (lf 15435874388) (lf 16174686381) (lf 16174686381)) (node (lf 123709622395033) (lf 12751192096) (lf 123709622395033) (lf 123709622395033)) (lf 3195163)) (node (node (lf 12147957909) (lf 125355869110316) (lf 12147957909) (lf 12147957909)) (node (lf 12953567408) (lf 1103492968507588616) (lf 12953567408) (lf 12953567408)) (node (lf 15772475619) (lf 15972810822) (lf 15772475619) (lf 15772475619)) (lf 3277139)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (node (lf 15772278987) (lf 1103503968053215306) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 1116991672695062580))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1026930672914825288) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385237) (lf 7969876226739257507860) (lf 5973385237) (lf 5973385237)) (lf 17181868268)) (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 8634112172065223917654) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 936859778536783904) (lf 122060489244874) (lf 122060489244874)) (lf 3326247)) (node (node (lf 48929945346069) (lf 8412580087702768582708) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 16442245142) (lf 15235375299) (lf 15235375299)) (lf 9003074083391570215076) (lf 3359079)) (node (node (lf 11476967587) (lf 12214501430) (lf 11476967587) (lf 11476967587)) (node (lf 129756332376260) (lf 84671522357256) (lf 129756332376260) (lf 129756332376260)) (lf 1080995317913600174) (lf 13422362631))) (node (node (node (lf 13221601413) (lf 8486367048604578218008) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 9150593976835685220424) (lf 3288719399) (lf 3288719399)) (node (lf 122060287959250) (lf 4697882646) (lf 122060287959250) (lf 122060287959250)) (lf 3482023)) (node (node (lf 2214731785) (lf 8855256905078282829868) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 131956025983066) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099679) (lf 107763280150566) (lf 122610245099679) (lf 122610245099679)) (lf 3424565)) (node (node (lf 118757524668552) (lf 1116991671688134708) (lf 118757524668552) (lf 118757524668552)) (node (lf 56630151028807) (lf 1103503965503078436) (lf 56630151028807) (lf 56630151028807)) (lf 16175112393) (lf 3424627)) (node (node (lf 125906229436579) (lf 8634085132875273601078) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448523) (lf 8781397851398063046664) (lf 14027448523) (lf 14027448523)) (lf 17248952529) (lf 688139))) (node (node (node (lf 9740205143287027277830) (lf 1035911484024717336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 14362001492) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 114354578571286) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 1812127763) (lf 1116987273641623596) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 114361021104176) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260741)) (node (node (lf 1261708) (lf 123157382692916) (lf 1261708) (lf 1261708)) (node (lf 48933703852041) (lf 2007110) (lf 48933703852041) (lf 48933703852041)) (lf 129207851638955) (lf 83571944095768)) (node (node (lf 10846928735012479320070) (lf 9150485886046581620800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298454544) (lf 747674506507763724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023603) (lf 15033491552))))) (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1035933474257272896) (lf 15503646887) (lf 15503646887)) (node (lf 15101206729) (lf 747674506507845644) (lf 15101206729) (lf 15101206729)) (lf 2040053)) (node (node (lf 221195) (lf 8043744270026546003992) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 1035951066443415636) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 855768595756744730) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 14161240211) (lf 8634040091381441675308) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 136355146301546) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 114361960628286) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (node (lf 119310502109321) (lf 16443621486) (lf 119310502109321) (lf 119310502109321)) (lf 1071985919098699946) (lf 1116976279532273688))) (node (node (node (lf 1597573) (lf 8412490000317058220056) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 8486529200181396406336) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 9932292116) (lf 5839151123) (lf 5839151123)) (lf 2039929)) (node (node (lf 1155205) (lf 123155503644696) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 8412697199984778100822) (lf 1466419) (lf 1466419)) (node (lf 1117012018962432152) (lf 14898937888) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244321)) (node (node (lf 30238650343447) (lf 136350985551916) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 1103486371706159116) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 130855843250256) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)) (node (node (lf 10625756950164884619280) (lf 8855337975369133785142) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314768067) (lf 81372987424776) (lf 129207314768067) (lf 129207314768067)) (lf 61030076833871) (lf 1008906378532012043))) (node (node (node (lf 2483134469) (lf 8043600154838469885976) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 8043744296414825070664) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 7969930269934786052116) (lf 52232775721031) (lf 52232775721031)) (lf 17248952513)) (node (node (lf 1433735) (lf 810742496564248620) (lf 1433735) (lf 1433735)) (node (lf 169328347856932) (lf 136353804124246) (lf 169328347856932) (lf 169328347856932)) (node (lf 745557) (lf 104464611000356) (lf 745557) (lf 745557)) (lf 3326251)) (node (node (lf 48930482233365) (lf 8043681235024925491252) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042021381) (lf 134703328296992) (lf 55531042021381) (lf 55531042021381)) (lf 13208400238163494748198) (lf 3441003)) (node (node (lf 1351717) (lf 8634040096878999814198) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 9127067656) (lf 1695823) (lf 1695823)) (lf 202317723713616) (lf 125351037141003))) (node (node (node (lf 1105927) (lf 7896107267041817853976) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 9150639012831959007304) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 11140382742) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 5436219409) (lf 900814489111822380) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161190) (lf 9150639026026098540640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926440472734) (lf 122056931524646) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244351)) (node (node (lf 10404368998033136959498) (lf 8855401024664405458996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768226848774) (lf 1103496269324222506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1974473) (lf 3449251)) (node (node (lf 15369412773) (lf 8634103147273783115830) (lf 15369412773) (lf 15369412773)) (node (lf 16040845519) (lf 111059801817096) (lf 16040845519) (lf 16040845519)) (lf 974899) (lf 14362402902)))) (node (node (node (node (lf 155655) (lf 1080992560946429963) (lf 155655) (lf 155655)) (node (lf 1368229) (lf 12885590080) (lf 1368229) (lf 1368229)) (node (lf 15101206673) (lf 909804095509102604) (lf 15101206673) (lf 15101206673)) (lf 8121147495)) (node (node (lf 1269899) (lf 8634040080386325397528) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 1035953265466703956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426767385) (lf 10335338522) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 46732801155093) (lf 8634058105779951190060) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 1103472077786349576) (lf 12819292319) (lf 12819292319)) (node (lf 6913024035) (lf 118760409858116) (lf 6913024035) (lf 6913024035)) (lf 3195211)) (node (node (lf 4228112411) (lf 7379562420672666271798) (lf 4228112411) (lf 4228112411)) (node (lf 14027399305) (lf 1103496271069052996) (lf 14027399305) (lf 14027399305)) (lf 15906726061) (lf 94563637493771))) (node (node (node (lf 1597575) (lf 6715425574329711493144) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 126456722931776) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 738671707447132180) (lf 14430134419) (lf 14430134419)) (lf 25233924184)) (node (node (lf 385031) (lf 9150611964845915668504) (lf 385031) (lf 385031)) (node (lf 3691405347) (lf 8412724221582542372950) (lf 3691405347) (lf 3691405347)) (node (lf 6376087627) (lf 936853181466918944) (lf 6376087627) (lf 6376087627)) (lf 3195173)) (node (node (lf 84022336846697872777953286) (lf 8264961099116549947444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7674728344649111994430) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 10625756967207516176400) (lf 981884780365381686) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14027415693) (lf 9126985736) (lf 14027415693) (lf 14027415693)) (lf 132507192090831) (lf 12214255623))) (node (node (node (lf 4630814725) (lf 8855256894083166552088) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 8634040106774604464200) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 747682203089190934) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 1695919) (lf 7379517379178834346028) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 8855464095949909688410) (lf 99517816152213) (lf 99517816152213)) (node (lf 105784551419033653416149022) (lf 118758262374436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522861)) (node (node (lf 10330573011789929414664) (lf 963869282075836468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369543875) (lf 16443015204) (lf 15369543875) (lf 15369543875)) (lf 16577781927) (lf 3309935)) (node (node (lf 55528894341157) (lf 8265123229802647207990) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 7010501413119470108680) (lf 7449747535) (lf 7449747535)) (lf 17248952559) (lf 128649974677515))) (node (node (node (lf 581639) (lf 8633977029991542095896) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 981902372551442516) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603545) (lf 13959299094) (lf 48934106603545) (lf 48934106603545)) (lf 3178765)) (node (node (lf 11879456905) (lf 963864884029325356) (lf 11879456905) (lf 11879456905)) (node (lf 12819259547) (lf 8634112179761805312100) (lf 12819259547) (lf 12819259547)) (node (lf 53332689952801) (lf 8781532975879558823974) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 14698111123) (lf 8855419039062914973748) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 1103489672657010736) (lf 48933166964805) (lf 48933166964805)) (lf 61030076801067) (lf 3187075)) (node (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192783) (lf 130851011411976) (lf 62128917192783) (lf 62128917192783)) (lf 1666396739890462770) (lf 1080983764853276683)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 8855401031261475225664) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353681) (lf 91268860657676) (lf 132506252353681) (lf 132506252353681)) (lf 7986667575)) (node (node (lf 9887652990688889487364) (lf 8412697165899917639704) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 15301640276) (lf 16174686383) (lf 16174686383)) (node (lf 119311441666201) (lf 855775192826560544) (lf 119311441666201) (lf 119311441666201)) (lf 3326231)) (node (node (lf 99516071190675) (lf 8634085127377715462188) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028272) (lf 1103486371437723656) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 13959299142) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 6375858207) (lf 8412580088802280210486) (lf 6375858207) (lf 6375858207)) (node (lf 12175256455500754599946) (lf 134704670638150) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1941733) (lf 98961684070411))) (node (node (node (lf 1597587) (lf 8264952076524132401176) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 963880277192114248) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 130851816718356) (lf 5704933445) (lf 5704933445)) (lf 2105589)) (node (node (lf 1187975) (lf 9150620972045170425880) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 8634103164865969160278) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 999906875724562464) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 1253401) (lf 7379562419573154644020) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 134701985955862) (lf 14161584323) (lf 14161584323)) (lf 125909316706469) (lf 3457381)) (node (node (lf 2886000675) (lf 1053942375477051446) (lf 2886000675) (lf 2886000675)) (node (lf 14027366541) (lf 693629111553441800) (lf 14027366541) (lf 14027366541)) (lf 1080995317913796814) (lf 109960223162440))) (node (node (node (lf 13221568645) (lf 864774696976515096) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 8634058121173113978952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110882003) (lf 91262015504406) (lf 122610110882003) (lf 122610110882003)) (lf 3318163)) (node (node (lf 2214731789) (lf 8264961094718503436332) (lf 2214731789) (lf 2214731789)) (node (lf 134152566636692) (lf 126458467762266) (lf 134152566636692) (lf 134152566636692)) (node (lf 123710025162959) (lf 93469628776486) (lf 123710025162959) (lf 123710025162959)) (lf 3309873)) (node (node (lf 10268868744) (lf 1035926877187506228) (lf 10268868744) (lf 10268868744)) (node (lf 1026930679425286276) (lf 1103492970386636836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974503) (lf 3482023)) (node (node (lf 12148056227) (lf 119858981978166) (lf 12148056227) (lf 12148056227)) (node (lf 6375989319) (lf 7231871349203642138632) (lf 6375989319) (lf 6375989319)) (lf 132507191877809) (lf 136348502523988))) (node (node (node (lf 9739988966106397196292) (lf 981868287690965016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 1053959967663112276) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 107756837699606) (lf 66526426882121) (lf 66526426882121)) (lf 3293453)) (node (node (lf 1543675923) (lf 1035922479140995116) (lf 1543675923) (lf 1543675923)) (node (lf 12752142490) (lf 9150666049822886068324) (lf 12752142490) (lf 12752142490)) (node (lf 141302345490649) (lf 114360618450986) (lf 141302345490649) (lf 141302345490649)) (lf 3547567)) (node (node (lf 10403094669) (lf 8486511179185817124916) (lf 10403094669) (lf 10403094669)) (node (lf 48933166964745) (lf 1103512762401538096) (lf 48933166964745) (lf 48933166964745)) (lf 1630363545428901930) (lf 83571943604235)) (node (node (lf 30239724199971) (lf 900825484228100160) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502259728) (lf 8781532959386884407304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007219) (lf 1026943869403299936)))) (node (node (node (node (lf 1106053) (lf 7379472332187444281368) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 8412724209487914467392) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 114358605185036) (lf 6107603027) (lf 6107603027)) (lf 16577781975)) (node (node (lf 11611021453) (lf 8412724187497681911832) (lf 11611021453) (lf 11611021453)) (node (lf 12953460881) (lf 1117021358502264916) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930329) (lf 13153894432) (lf 136904298930329) (lf 136904298930329)) (lf 3244315)) (node (node (lf 99516071190661) (lf 9150638997438796218412) (lf 99516071190661) (lf 99516071190661)) (node (lf 140750441922736) (lf 1103500665089097736) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007363) (lf 114362765934666) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 35736342749209) (lf 900819986669961270) (lf 35736342749209) (lf 35736342749209)) (node (lf 14698504387) (lf 1103500669920936016) (lf 14698504387) (lf 14698504387)) (lf 62129856929895) (lf 12080021511))) (node (node (node (lf 1409359877) (lf 7084369463003828371480) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1053952271081701448) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 8191237155624174780436) (lf 48933972254741) (lf 48933972254741)) (lf 17249018097)) (node (node (lf 1302667) (lf 9150666008041444212760) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 9150621006130030886998) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 999913472794427424) (lf 122060489244826) (lf 122060489244826)) (lf 3162411)) (node (node (lf 18143619768329) (lf 8486367063997741006900) (lf 18143619768329) (lf 18143619768329)) (node (lf 1017928978064244931) (lf 134704133701654) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1892455) (lf 3408231)) (node (node (lf 11476983971) (lf 8043744286519220420662) (lf 11476983971) (lf 11476983971)) (node (lf 114362766885004) (lf 7010456377123196321800) (lf 114362766885004) (lf 114362766885004)) (lf 1080995317645164718) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 8633941001194523066392) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568621101266) (lf 111055640723478) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3514795)) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 136354072559706) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008928926708973774) (lf 11140644902) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473717)) (node (node (lf 14496768136) (lf 12080283700) (lf 14496768136) (lf 14496768136)) (node (lf 56630687899719) (lf 16443031590) (lf 56630687899719) (lf 56630687899719)) (lf 1974501) (lf 3252619)) (node (node (lf 12148121765) (lf 8855446061760190873654) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 96766150443016) (lf 14966989007) (lf 14966989007)) (lf 16174948529) (lf 1026938371845161046))) (node (node (node (lf 10268844169) (lf 1053925882802634776) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 1026940568519524436) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 122052099489814) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 10403094675) (lf 11543412780) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 131956831289446) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958062288) (lf 118759067680816) (lf 123709958062288) (lf 123709958062288)) (lf 3162439)) (node (node (lf 10335977612) (lf 8486529193584326639668) (lf 10335977612) (lf 10335977612)) (node (lf 12101460473106039095364) (lf 16443326538) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1071986469458690250) (lf 963853892201398296)) (node (node (lf 10847144907794593103878) (lf 109964048269376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448521) (lf 855760899175268364) (lf 14027448521) (lf 14027448521)) (lf 1859795) (lf 1053967664244621323))))) (node (node (node (node (node (lf 155653) (lf 15301640203) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1053947873035190336) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174948553) (lf 9395503116) (lf 16174948553) (lf 16174948553)) (lf 2007269)) (node (node (lf 352267) (lf 8265105198911463276568) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 1080987063388209236) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 909811792090497050) (lf 66526963769417) (lf 66526963769417)) (lf 3227925)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 136355548954736) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 118760007204926) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 4228128799) (lf 9150666023434607001652) (lf 4228128799) (lf 4228128799)) (node (lf 13490495625) (lf 1103489673596534846) (lf 13490495625) (lf 13490495625)) (lf 16175177963) (lf 10201653272))) (node (node (node (lf 1138823) (lf 8633850929201975492632) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 8855464081656258527296) (lf 11611234467) (lf 11611234467)) (node (lf 102157552558725185994768402) (lf 81368558256148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 206716307161176)) (node (node (lf 11610988677) (lf 8486529178191163850776) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 8634058128869695373398) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843141784) (lf 15972810784) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3277089)) (node (node (lf 47830836387863) (lf 819754093865517108) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 1103489670241091596) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 122060286967896) (lf 1876069) (lf 1876069)) (lf 3211615)) (node (node (lf 10625756967207516225560) (lf 9150485880549023481910) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 61030076833839) (lf 1026920777309929479))) (node (node (node (lf 4630618117) (lf 8264961083723387158552) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 8265105225299742343240) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 8191291198819703324692) (lf 52232775720983) (lf 52232775720983)) (lf 17248821441)) (node (node (lf 1695879) (lf 7896017206044386557996) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 123159932829786) (lf 169328347856916) (lf 169328347856916)) (node (lf 794709) (lf 107763145932836) (lf 794709) (lf 794709)) (lf 3391789)) (node (node (lf 48929945329673) (lf 8486403092794760036404) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953868501719538221060) (lf 134704133701664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040911075) (lf 3539307)) (node (node (lf 29140078338083) (lf 8855401025763917086774) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465227) (lf 855758700152094728) (lf 5436465227) (lf 5436465227)) (lf 202317723713584) (lf 125353654517844))) (node (node (node (lf 73735) (lf 8043681219631762702360) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 12751192086) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 9731940489) (lf 7896107278036934131756) (lf 9731940489) (lf 9731940489)) (node (lf 135252212596902) (lf 128657893703776) (lf 135252212596902) (lf 135252212596902)) (node (lf 1004422578034032798) (lf 130853024677926) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277119)) (node (node (lf 1302683) (lf 117659824472116) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 1103503965905731626) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2040009) (lf 3473785)) (node (node (lf 15369281669) (lf 8855464076158700388406) (lf 15369281669) (lf 15369281669)) (node (lf 1071978771065200842) (lf 114358336749576) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 811091) (lf 1026940568519524363)))) (node (node (node (node (lf 155659) (lf 15704342539) (lf 155659) (lf 155659)) (node (lf 11879637129) (lf 8265105220901695832128) (lf 11879637129) (lf 11879637129)) (node (lf 16174948497) (lf 936825693675978764) (lf 16174948497) (lf 16174948497)) (lf 8121147479)) (node (node (lf 1400971) (lf 8855401009271242670104) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678096) (lf 1053967664244621396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709622509769) (lf 114359544709146) (lf 123709622509769) (lf 123709622509769)) (lf 3227927)) (node (node (lf 10182981044251920580612) (lf 8855419034664868462636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864796144030826654) (lf 1103473177297993736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459523) (lf 122058944790596) (lf 7181459523) (lf 7181459523)) (lf 3342667)) (node (node (lf 6375596059) (lf 864791189650931766) (lf 6375596059) (lf 6375596059)) (node (lf 14564270217) (lf 1103500669115629636) (lf 14564270217) (lf 14564270217)) (lf 16175177957) (lf 981879282806915083))) (node (node (node (lf 1335435) (lf 7379508360984463310872) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 9150639008433912496192) (lf 15772016811) (lf 15772016811)) (node (lf 14698569923) (lf 91269397528596) (lf 14698569923) (lf 14698569923)) (lf 16712130777)) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (node (lf 3691405331) (lf 8634085150467459645526) (lf 3691405331) (lf 3691405331)) (node (lf 6107586635) (lf 1071961172301299744) (lf 6107586635) (lf 6107586635)) (lf 3309861)) (node (node (lf 84023517438318590189256710) (lf 8412535051706494795828) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 1103489670777962516) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 936853181466984510) (lf 195719848296484) (lf 195719848296484)) (lf 3375461)) (node (node (lf 1335331) (lf 1008906378532257846) (lf 1335331) (lf 1335331)) (node (lf 13624713357) (lf 882780298318888968) (lf 13624713357) (lf 13624713357)) (lf 132507192090799) (lf 900825483422728203))) (node (node (node (lf 9463472261) (lf 9150404799263056248856) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907620) (lf 9150548940839411433544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 10334978070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227907)) (node (node (lf 7600842271574581133446) (lf 819749695819005996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152566751396) (lf 9150612001129799385178) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025195735) (lf 130852890460196) (lf 123710025195735) (lf 123710025195735)) (lf 3178801)) (node (node (lf 10330573015638421454856) (lf 981883680853753908) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15369576645) (lf 1103486373316771876) (lf 15369576645) (lf 15369576645)) (lf 1108016365720846502) (lf 3408241)) (node (node (lf 10773348927599370608674) (lf 8412697182392592056374) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5302214727) (lf 8781388844198808289288) (lf 5302214727) (lf 5302214727)) (lf 16175194321) (lf 128652189450324))) (node (node (node (lf 1122439) (lf 9150485864056349065240) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1008923970718318676) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 14496235542) (lf 53332287348809) (lf 53332287348809)) (lf 3195149)) (node (node (lf 14026940553) (lf 981879282807242796) (lf 14026940553) (lf 14026940553)) (node (lf 12819194011) (lf 8855473108646722584676) (lf 12819194011) (lf 12819194011)) (node (lf 6510223393) (lf 936839987327451174) (lf 6510223393) (lf 6510223393)) (lf 3440961)) (node (node (lf 1794203) (lf 9150566944242804670516) (lf 1794203) (lf 1794203)) (node (lf 40136939708425) (lf 134701986136112) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459) (lf 3219847)) (node (node (lf 125906229436549) (lf 8855491097756464660534) (lf 125906229436549) (lf 125906229436549)) (node (lf 62128917192777) (lf 7231979435594699227144) (lf 62128917192777) (lf 62128917192777)) (lf 2023669) (lf 14630469639)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 117660629778496) (lf 1450149) (lf 1450149)) (node (lf 8855446076609906933904) (lf 96766418878476) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16712130791)) (node (node (lf 1206973497100812292) (lf 8634058094784834912280) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460909) (lf 1080990361923141716) (lf 12953460909) (lf 12953460909)) (node (lf 136903762043033) (lf 936839987327189024) (lf 136903762043033) (lf 136903762043033)) (lf 3490073)) (node (node (lf 12147925139) (lf 9150593961442522431532) (lf 12147925139) (lf 12147925139)) (node (lf 175926222913568) (lf 1103489669972656136) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 14496235590) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 12819095707) (lf 8486367065097252634678) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094792527882) (lf 134706147213382) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15906676909) (lf 981883680853491723))) (node (node (node (lf 1597603) (lf 8486313005409049673752) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 981894675970031688) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933397) (lf 882786895523250196) (lf 5704933397) (lf 5704933397)) (lf 2105581)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 8855464093750886432854) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 114354578571296) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 18143619768341) (lf 864790090139303988) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 2007062) (lf 15235326147) (lf 15235326147)) (lf 15906676933) (lf 3506533)) (node (node (lf 3422871587) (lf 1080963973643927606) (lf 3422871587) (lf 3422871587)) (node (lf 15906513037) (lf 6051225685288554807304) (lf 15906513037) (lf 15906513037)) (lf 1080995317913796782) (lf 1008916276754251848))) (node (node (node (lf 10000375941) (lf 7896071238244798824472) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9150566955237920948296) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 262166) (lf 135804653084887) (lf 135804653084887)) (lf 3350935)) (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9150639022727563657306) (lf 1499191) (lf 1499191)) (node (lf 123710025162911) (lf 96768163708966) (lf 123710025162911) (lf 123710025162911)) (lf 3375413)) (node (node (lf 118757524668552) (lf 1053941275965423668) (lf 118757524668552) (lf 118757524668552)) (node (lf 47833655337027) (lf 1103496268921569316) (lf 47833655337027) (lf 47833655337027)) (lf 2040039) (lf 3359091)) (node (node (lf 15369281699) (lf 8412724203990356328502) (lf 15369281699) (lf 15369281699)) (node (lf 7449731143) (lf 747672309632122888) (lf 7449731143) (lf 7449731143)) (lf 16175177937) (lf 688135))) (node (node (node (lf 79791760533807327459983364) (lf 1008889885857841176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 1080981565829988436) (lf 16040452267) (lf 16040452267)) (node (lf 48934106505241) (lf 936856480001851414) (lf 48934106505241) (lf 48934106505241)) (lf 3326221)) (node (node (lf 1812111379) (lf 1053936877918912556) (lf 1812111379) (lf 1812111379)) (node (lf 12752076954) (lf 131956697071716) (lf 12752076954) (lf 12752076954)) (node (lf 141302345490641) (lf 107763951239216) (lf 141302345490641) (lf 141302345490641)) (lf 3195205)) (node (node (lf 10335977612) (lf 8634085131775761973300) (lf 10335977612) (lf 10335977612)) (node (lf 44535120437257) (lf 16443228222) (lf 44535120437257) (lf 44535120437257)) (lf 1630361895557480490) (lf 117656804573195)) (node (node (lf 56628540137507) (lf 7896107289032050409536) (lf 56628540137507) (lf 56628540137507)) (node (lf 12396716465226540187664) (lf 1071931485487415304) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023651) (lf 1035951068658057312)))) (node (node (node (node (lf 1138821) (lf 774702704428941336) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8486511185782886891584) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 118756651761676) (lf 5704933395) (lf 5704933395)) (lf 16577781943)) (node (node (lf 1187981) (lf 8486511163792654336024) (lf 1187981) (lf 1187981)) (node (lf 16174817457) (lf 15704342612) (lf 16174817457) (lf 16174817457)) (node (lf 1117015867454570696) (lf 573472) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277083)) (node (node (lf 12147925125) (lf 128654404042796) (lf 12147925125) (lf 12147925125)) (node (lf 17181450430) (lf 134699569905676) (lf 17181450430) (lf 17181450430)) (node (lf 15504007331) (lf 118760812511306) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 53330676293663) (lf 8265042165009354391606) (lf 53330676293663) (lf 53330676293663)) (node (lf 15772246211) (lf 1103503968992739416) (lf 15772246211) (lf 15772246211)) (lf 62129856929871) (lf 12080021515))) (node (node (node (lf 2483101701) (lf 7379517368183718068248) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 1080973869248577608) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704818709) (lf 936830091722801172) (lf 5704818709) (lf 5704818709)) (lf 17249018081)) (node (node (lf 1433739) (lf 131951596797976) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (node (lf 122060489179290) (lf 1071971067906097184) (lf 122060489179290) (lf 122060489179290)) (lf 3195179)) (node (node (lf 48930482233367) (lf 9150449850652492824628) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 1103489671180615706) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3457383)) (node (node (lf 12013887651) (lf 8265105215404137693238) (lf 12013887651) (lf 12013887651)) (node (lf 129756332376204) (lf 7674539163777948139528) (lf 129756332376204) (lf 129756332376204)) (lf 1076488969238724782) (lf 13422362635))) (node (node (node (lf 13221666949) (lf 8855301930079440338968) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (node (lf 135254427492562) (lf 114354578259990) (lf 135254427492562) (lf 135254427492562)) (lf 3547567)) (node (node (lf 5435957257) (lf 864785692092792876) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 9150612004428334268512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265145767599913156766) (lf 111061815083046) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522869)) (node (node (lf 118757524668552) (lf 8043744285419708792884) (lf 118757524668552) (lf 118757524668552)) (node (lf 56630687948871) (lf 134701315047462) (lf 56630687948871) (lf 56630687948871)) (lf 2040037) (lf 3375481)) (node (node (lf 11611185285) (lf 9150593966940080570422) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 104462731952136) (lf 16040730831) (lf 16040730831)) (lf 141303419117745) (lf 1026938369496236043))) (node (node (node (lf 13490135177) (lf 1080947480969510936) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 1053962166686400596) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 999913472794427414) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 12013707411) (lf 8043744281021662281772) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 136354877866086) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668568) (lf 130853695766576) (lf 140752589668568) (lf 140752589668568)) (lf 3211591)) (node (node (lf 1212556) (lf 8855464075059188760628) (lf 1212556) (lf 1212556)) (node (lf 14027399365) (lf 16443375696) (lf 14027399365) (lf 14027399365)) (lf 1071986469458690218) (lf 1008889888475185176)) (node (node (lf 10847144912192639614982) (lf 963875879145603136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101206735) (lf 76970511745036) (lf 15101206735) (lf 15101206735)) (lf 1859763) (lf 1080989263955099748))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1080969471202066496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399313) (lf 855760899175350284) (lf 14027399313) (lf 14027399313)) (lf 2007221)) (node (node (lf 614411) (lf 8412679151501408124952) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 1117015860944044116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287234073) (lf 936833390257373210) (lf 53332287234073) (lf 53332287234073)) (lf 3277077)) (node (node (lf 29138736029715) (lf 8265123224305089069100) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115691372703) (lf 1103458883646619656) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 13153910852) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 6375612447) (lf 131953475846196) (lf 6375612447) (lf 6375612447)) (node (lf 14564335817) (lf 1103496270666399806) (lf 14564335817) (lf 14564335817)) (lf 15906726117) (lf 10200743947))) (node (node (node (lf 1204359) (lf 9150359763266782461976) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 9150611986836148224064) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698602707) (lf 9932374036) (lf 14698602707) (lf 14698602707)) (lf 25233924214)) (node (node (lf 1417357) (lf 8634103130781108699160) (lf 1417357) (lf 1417357)) (node (lf 3557187619) (lf 9150566962934502342742) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454455960) (lf 104458302767136) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3326241)) (node (node (lf 47832447000599) (lf 7896026217641687826484) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 134699570216972) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 130856380121176) (lf 195719848542276) (lf 195719848542276)) (lf 3318163)) (node (node (lf 10625756967207516225552) (lf 109963377180726) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027415749) (lf 666607516339306504) (lf 14027415749) (lf 14027415749)) (lf 110620845065368920025317422) (lf 1026920777309929483))) (node (node (node (lf 2483200005) (lf 8412535036313332006936) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 8412679177889687191624) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 8191327227616722354196) (lf 48934106488855) (lf 48934106488855)) (lf 1157561459784024256)) (node (node (lf 1433759) (lf 8855247897879028072492) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 8486529214475047567450) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 11006427172) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 48930482233353) (lf 8855337974269622157364) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953940559313576148996) (lf 134704670638112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577847527) (lf 3162479)) (node (node (lf 55528894275619) (lf 9150548930943806783542) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465223) (lf 6125057697579801018376) (lf 5436465223) (lf 5436465223)) (lf 1657386792661942320) (lf 126452897726548))) (node (node (node (lf 188423) (lf 8265042148516679974936) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 13153894422) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 11879456909) (lf 8633977040986658373676) (lf 11879456909) (lf 11879456909)) (node (lf 135252682399910) (lf 131956428636256) (lf 135252682399910) (lf 135252682399910)) (node (lf 1843297) (lf 882796791127900198) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 14698143899) (lf 8412697181293080428596) (lf 14698143899) (lf 14698143899)) (node (lf 1646665) (lf 16443113520) (lf 1646665) (lf 1646665)) (lf 1117024664420122824) (lf 3506553)) (node (node (lf 99517413499013) (lf 125356540198966) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 118756383326216) (lf 1712209) (lf 1712209)) (lf 811059) (lf 1035947770123173978)))) (node (node (node (node (lf 286731) (lf 1117024658043895920) (lf 286731) (lf 286731)) (node (lf 1450151) (lf 8412679173491640680512) (lf 1450151) (lf 1450151)) (node (lf 132506252353737) (lf 1071933684510359564) (lf 132506252353737) (lf 132506252353737)) (lf 8121147447)) (node (node (lf 1663115) (lf 9150548914451132366872) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1080989262411497556) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930391) (lf 11006148640) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 10182981059645083369476) (lf 9150566939844758159404) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 1103478674856214536) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 130855037943876) (lf 7181459491) (lf 7181459491)) (lf 3178833)) (node (node (lf 4228112407) (lf 7896071254737473241142) (lf 4228112407) (lf 4228112407)) (node (lf 972891882211803272) (lf 1103512763743715396) (lf 972891882211803272) (lf 972891882211803272)) (lf 1974509) (lf 1116987274648551468))) (node (node (node (lf 1597579) (lf 810731501447970840) (lf 1597579) (lf 1597579)) (node (lf 15771984035) (lf 128655746220096) (lf 15771984035) (lf 15771984035)) (node (lf 14698569875) (lf 114359142055956) (lf 14698569875) (lf 14698569875)) (lf 17249018073)) (node (node (lf 81605370723245044590002182) (lf 8634112137980363456536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 107756837699616) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 84023517546408279848181766) (lf 8855256909476329340980) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644359235) (lf 1103496267847827476) (lf 6644359235) (lf 6644359235)) (node (lf 15369789637) (lf 8191291225207982391364) (lf 15369789637) (lf 15369789637)) (lf 3391845)) (node (node (lf 2617548835) (lf 1026920777310175286) (lf 2617548835) (lf 2617548835)) (node (lf 15906463885) (lf 74771488489480) (lf 15906463885) (lf 15906463885)) (lf 131407411994831) (lf 1116998269764829248))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907596) (lf 117661166649416) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 855768595756695574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 1187857) (lf 7896026213243641315372) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 125358956118106) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025195727) (lf 8781532974780047196196) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 10330573015638421438472) (lf 1008905279020630068) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13490495621) (lf 1103489671851704356) (lf 13490495621) (lf 13490495621)) (lf 15504023753) (lf 3441009)) (node (node (lf 10773348923200854310916) (lf 8634058111277509328950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 91268592222216) (lf 6375989323) (lf 6375989323)) (lf 16175194289) (lf 131950455947348))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1026938369496236116) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 14898937878) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 14027202705) (lf 1008900880974118956) (lf 14027202705) (lf 14027202705)) (node (lf 12013887643) (lf 126459138850916) (lf 12013887643) (lf 12013887643)) (node (lf 53332287299617) (lf 1071947978161831974) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 14698143899) (lf 119858847760436) (lf 14698143899) (lf 14698143899)) (node (lf 48933703852103) (lf 1103496269726875696) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545429098570) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 128655075131446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750363153) (lf 855758700689211400) (lf 53331750363153) (lf 53331750363153)) (lf 2007267) (lf 14630838362)))) (node (node (node (node (lf 548899) (lf 6641602569237720039448) (lf 548899) (lf 548899)) (node (lf 1351817) (lf 8412697187890150195264) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 9395814412) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 1206988890464952330) (lf 9150566928849641881624) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879686289) (lf 1117019159478976596) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 1071947978161569824) (lf 136904298930377) (lf 136904298930377)) (lf 3162395)) (node (node (lf 10268876933) (lf 123156845821996) (lf 10268876933) (lf 10268876933)) (node (lf 141300197744817) (lf 134699301781512) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 14898937926) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 14966579355) (lf 8855301946572114755638) (lf 14966579355) (lf 14966579355)) (node (lf 14698537163) (lf 1103496271471706186) (lf 14698537163) (lf 14698537163)) (lf 1941677) (lf 1026919680147488820))) (node (node (node (lf 7158066364012550996100) (lf 8855247886883911794712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1008916274136907848) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973385285) (lf 7674728321559367811092) (lf 5973385285) (lf 5973385285)) (lf 2007277)) (node (node (lf 1433745) (lf 8855491081263790243864) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 125358687682646) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 122052099489824) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 13745439023113) (lf 7896071253637961613364) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 134703328296982) (lf 14161633475) (lf 14161633475)) (lf 15369543845) (lf 3539301)) (node (node (lf 3422904355) (lf 1116992771199762486) (lf 3422904355) (lf 3422904355)) (node (lf 15906414733) (lf 6125012661583527231496) (lf 15906414733) (lf 15906414733)) (lf 8855513644349823500462) (lf 1117002667811340360))) (node (node (node (lf 11074117765) (lf 8412580072309605793816) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621101266) (lf 104457765650454) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3449251)) (node (node (lf 5435957261) (lf 8633895976193365557292) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 128657491050586) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245099727) (lf 104464745218086) (lf 122610245099727) (lf 122610245099727)) (lf 3391797)) (node (node (lf 14496768148) (lf 1080962874132299828) (lf 14496768148) (lf 14496768148)) (node (lf 47834058006599) (lf 1103500666968145956) (lf 47834058006599) (lf 47834058006599)) (lf 1892553) (lf 3391859)) (node (node (lf 125905692565667) (lf 8486511180285328752694) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 7674593206973476683784) (lf 7449862223) (lf 7449862223)) (lf 132507057660081) (lf 1106004))) (node (node (node (lf 9740205138888510980100) (lf 1026904284635758616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 1117010363385823316) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 999906875724562454) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 5570207763) (lf 1080958476085788716) (lf 5570207763) (lf 5570207763)) (node (lf 11946770586) (lf 136354743648356) (lf 11946770586) (lf 11946770586)) (node (lf 141302345441489) (lf 11811733552) (lf 141302345441489) (lf 141302345441489)) (lf 3227973)) (node (node (lf 1261716) (lf 8855446060660679245876) (lf 1261716) (lf 1261716)) (node (lf 48933166948361) (lf 16443277380) (lf 48933166948361) (lf 48933166948361)) (lf 131407411765419) (lf 900803497418096664)) (node (node (lf 56628540203047) (lf 8265042170506912530496) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716473473078771728) (lf 76967961608204) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023635) (lf 1117015861950873696)))) (node (node (node (node (lf 1204357) (lf 7895981166252251250712) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 9150593972437638709312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 122055186694156) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 11611021453) (lf 8855446045267516456984) (lf 11611021453) (lf 11611021453)) (node (lf 16174686353) (lf 16107044948) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 13959299104) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178785)) (node (node (lf 810731505810817156) (lf 9150666019036560490540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140750441922736) (lf 1103472078054785036) (lf 140750441922736) (lf 140750441922736)) (node (lf 15772442819) (lf 118761215164496) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 35736342700049) (lf 8486403093894271664182) (lf 35736342700049) (lf 35736342700049)) (node (lf 15772377291) (lf 1103512765488545886) (lf 15772377291) (lf 15772377291)) (lf 62129856929839) (lf 963870384875814966))) (node (node (node (lf 4630585349) (lf 819738700702728216) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 1117002666804412488) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12544182333624451366932) (lf 972858889278636052) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17249018049)) (node (node (lf 1695883) (lf 136349643374616) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 9150639020528540401750) (lf 1466515) (lf 1466515)) (node (lf 120410617757850) (lf 91270471270436) (lf 120410617757850) (lf 120410617757850)) (lf 3244331)) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734143692867) (lf 134701985955872) (lf 46734143692867) (lf 46734143692867)) (lf 13208400242012121219142) (lf 3359083)) (node (node (lf 15235113123) (lf 8412679167994082541622) (lf 15235113123) (lf 15235113123)) (node (lf 129755929673868) (lf 738665108095631368) (lf 129755929673868) (lf 129755929673868)) (lf 1974385) (lf 123154362794068))) (node (node (node (lf 13221798021) (lf 9150449835259330035736) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 8634112164368642523208) (lf 3154468903) (lf 3154468903)) (node (lf 135254830153943) (lf 130849265942550) (lf 135254830153943) (lf 135254830153943)) (lf 3178761)) (node (node (lf 3288604689) (lf 7896071249239915102252) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 125359358771296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973726) (lf 114360350015526) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359031)) (node (node (lf 1269787) (lf 8265105214304626065460) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 1103503965637296166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876169) (lf 3408249)) (node (node (lf 15369347237) (lf 123157516910646) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 107761266884616) (lf 14966972619) (lf 14966972619)) (lf 9445818464107209818288) (lf 1080981567373705302))) (node (node (node (lf 7379382255801213173892) (lf 1116976278525345816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 14630469716) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865737) (lf 747682203089240090) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 14161191059) (lf 8265105209906579554348) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 9150666053121420951658) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140752589668560) (lf 107764890763326) (lf 140752589668560) (lf 140752589668560)) (lf 3227975)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 16443441240) (lf 114912455598217) (lf 114912455598217)) (lf 1071986469458493610) (lf 1026904287253135384)) (node (node (lf 12282290339) (lf 1008911876090396736) (lf 12282290339) (lf 12282290339)) (node (lf 16174948559) (lf 1071933684510277644) (lf 16174948559) (lf 16174948559)) (lf 1728691) (lf 1080989262411497483))))))
set_option maxRecDepth 524288 in
private def p24645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe0408dee8e7b097c6dc407780ca01da039c06500e501d6032807482c3020c0b041f980d207e2110c0850441058e041816286c301ac1b040938102024a1cac08707290d7e035835e86cb01ac1b2436380d60d8a0fec06903f904b6033812c825f019c097412b80ce04aa1c9c087072502560408094812f020404b47398ec61d62398c7630e611b163b786c48c9b1d6c32646858eb61a12395c76b1bed1c263b587468de71dac38446f18de61bc236ec6f30db91b2e37986ca8e3b1cac38e47338ea61cf2383c7530e0d1ca63a987328bd71dc42f547278ee21cfa38cc7710e711ba637487288e2f1ba438b46f58e4e1d2a356c7270d5910963a484248d4b1d24352464b8eda192a355c76d0de919463b686aa8bd71d542f544258e32109200cc6510031193e32780188c9b193400c464b8c9600626e4c0d900ca37226c5c0691b1538860c08e209acb02346b242d18c0e0b42118c08d046101fe036807e8a73181429c42cf8c0e0b3a169c60705a518c630186309ab3181c6ac420780de081a715c3b50c711aee35d82209c53164c31c4dc99b9201ca710c0831c41389e28f80369c4b191c31c46c98ea61b226d8c59704991af66d886bc9bc3062c6f18de10341378e0c5806905b2378a372c6e505fd388e27084e30dcf109c25f46e38e4e1b9a359c2ff0d661d6c371470d8dd21c3234bc76b0d2d377604080d50476010c04946b78032377435b4d8981e604d40954d4580a6351233ec23b01aa36220fdc06903f502be33e80ae9c4303d40b046af81a61aba70fc4990a01387607783db0199386e14880cc85270a4c06646878e921a1a6fdc311034119de0578dfb0ced386637d865e8ca7019404386531c01383e1a08a7e8cf302bc70786789b17097c6c54e17828e068a70ac0e702f1384e37e870b8eda1c2a708c08d04d60332707c76d0e160e4a706c0cd011205e2344c6890ed636826d7c0af1b5e04b237fc089077919ee05786770cf61dac3ad865f0dfe01d4004835e874b023c1d24e0b8e1e0fca704c37507e5381e2e083f48d230b643484e058cc61afa700c3c500ca0cac7004e0380ca38061b883608cab195404946818d0202ba6ffc0af0cee1dac32f80769bfb019409d812c9a8f13ac6a34dfb8ed61c3c1fa4df98cc61c4a6fbc677015d36366c681fa8dcb1b9405747578ede1d5c2f54df180ca37c26fac6630da137ce06c807980ca01e26f8c03d00e537be01c80929bdb04ec06c82590d2137ae0328da69bd30bec0d04db786220a326cfc4eb07f11a4603286910e4e1adc0fc8013000e367a348c0650cce1a446db46e58cfa1d24372469b8d1a1a6a6d1c019015e368c32546c18e4e1b0237bc75b0ded1c1637487048cab19540574de78cf202ba6a3c0af07f2351c33b4ddf9bbe0c526e4cdc903413796331866e9bc703e4095421f810a087a6f0c68d0d45377e3b086ec9bbb1c9c328465b8cb61c723b0c7630ec119fe33f80ae8e371dbc38d4d5f8aa616f235dc6bb1abe0a1a6edc9cf098626ca6eccd7b0585375e20485de9bab02440be46838d061db43304dd387ba03326e8c3e309c1373e11080af1b461af26e6c76b0d75372e3ad86b29b931a8c331c75b0cc5371e09d81a08263019c0578daf0261371619883c09b8735ec3134d7d9afa189a336c76d0cd9365e2f58d970e5936e60428069036636e411086b11b831db435e4dad80d236e2357c181015e025432ac6770ed619aa329c705015e195434046498d5e1adc32486530cbe1c0c6d64dbf8cf602ba6d6cdad00ed36f63ad86fe9b771adc39387029b7306cc0fd4db780e600140954db581260a1c6d9c66d1b631db4367468d8eb61a326d7c68d0eb619ea369c6530da536b600483609b571dac3444da980ce00f406c813b1b4f01cc6c3c0af1b0e197a34ec7490d39366e6cd86ae9b4b1dac35746998eda1a6237dc76b0df5368e3b686789b431a7c0d1468f8d1e1d2435a4d9f825601cc6cec6891b371dac32f4d998d421db43414d978ee21d526cac0891b27022c0bc4d55811e35526c8c6530d6d1d063b787409b1f03840d04d8d8d6e02bc329867e9b1706cc0fc4d89850e02bc3668d878ed619da3a8c2150641196632c87509b0b078c16646e19212130c478465d8cba1b8232dc65b0ecd360e04e83c09b03182c3124d7f8c5235f61628d7b8ebe1b5e3b786d69aeb181c6ba46578ec2195c37683129af318446bbc35b089935d615782ce9ae7180c31f86309ae304646b846df8ee21b7a6b8c60305620b3a6b7c2a5058935b609382dc8eb31d642f546958cb61a52391c7710e451c7e3b8871e9ad70bcc17a82bd04611b663b186d89ad302740bc4d67850a067c18a4d6584e208c26b1c589073e0ee26b0c2f305ee02340dc827304610b3630382cc9abf1dac3664d5d8e02356e3a4868e9ab30ac41664d57817e031401b4d5587be0e926a9c3e30199354607f84309a9f0f141fb4d4d87b610526a5c3f31a931bec6a3c76b0e1d117e13785ba88b3117c2fb845889bf13d431c44db89be032426d4d4580da03b41bf807e9a8707b40ec80369a8317c431c4d3f8c4e14a469ec75f0e5f1dbc3974d3b8bfe17dc69cc20305c934de051863508160f0402e817c820703fc08181768803100420880cc9a6b183423b86289a67183c3144d3185061722103c1bb04e2081a11ec2830479) (q (ReplayFast.packedGroup 6 0x197c37d835e8a6b00ac00d853506a53e562ca86389f2737c432f81f70e553a0e1928e829f231b541614f8f9d7e3b4a6facdf505113e2e06280c109c63e2c2704f8d8d560d127c5c42708b93e267c28f89027e051c62a4f899f0a3e1e636813b19413e16613806d1f072f9c09e8baa9eff308c7bf8ba300da3e0609a8baa9eff308c613c06d1785308e613813b0282308a613cc27026e315234ec69d02c53df609d8ca28bab031405985d49ef713143e34f7982da05da7bbc6d705893dc62b28f709eeb01b46348be10276327275ecebd05993dce03782af05c93dc6015801b0ac215741a980c5016610540368d1317ca34241b68f6f8f6613143da4f6d80da31ac5f2813b193d1df63be84c50ef13dae2ae83529e5f03140598f2e9ed31994380837106be002403a4f6784b23a2a7b2c2590ed5192632481fa9ec70c941b5835e9ec306bc7afc26703f537f61f98dfd0e253d7602680e500fd3d6e05c80b70b793d662148f578672180273fc3971cfd3d5632084090a013d4e3af872f0a4d3d4630f86009e9f179c1634f4d86823d2e28385269e933d2439485290bc2179c3138d7b058d3d2636d8765058e178c3134f47873e0efa75cceb905893d1631a839907793d0e2cd8f418a1215ba79fc597014e093a729c08f011a394a79ecd0f17d60db468c4f3b8e621d3a79cc5070a523afe75f87369e6f0224046859503d2094279ac1db04953cce047808b09793cc61958da29e5f173420a4f2d877e17562ea84149ae7123c6b94f2b98d22eac1b88c6a9e5301f40ad4f23811e02347218089005e00742c48f229e4f163431c45838b02160c2c285ba9e4b120c0858d7e9e33163c78c4f23877e0ef420183529e43183c69f4f1f8a523c7639486da9e3715b42e246f5817e02ec047808b1e26138c25e45a987a216a437a867e9e33023c0448409077935b63098d6c8a8b15143004f178a0e14a232ec60f05ba18a432e87689e2b10541de4f13811e022c3734f118c0e18e2787c4030a013c36044808b02e935ce30b8630892b185c24a8d729e1706f40df86009e1318040df82f69e0f021412b867e9e0b03e46d74f038ad208c2780cd0b06ea347a028c05100fd3bc67788a9a9dff2a8477ec4c315b53bee2618a549df314b477bcd3d0c4d3bd62138ea08a57141c2954ef39dce033404582f69de3130c56a4eef9d1e15c2776c5c51dd719643b24e819d020d7a774c56d07291a7634e8671012905860c480f902c136ce0218db29bcb37940494e31809238c2773c08d04e60332772c5890af91a0e1bb843b00ea1a0c0864ee38c961982770c0730cc219b439f4daf80ce36ba34dc18902c21a6c0964edf80be00da76ec0b9016e16e235ec257050e1af410f422184ae06c411a82209b6708ec0498db305110a362e0828c9db718643184ed986020adc1784ed7814e05f276aced50641117e1f1845e9dab38742804ed38a0a14a2768c49b09f93b3e08c82ce9d9b076c1664ecb8c7e18e2764c27306193b1e301863b1cad3b162c286389d870f8c2dd4ec18c7618e275fc6dd05853af62fe85389d770e7c7394eb98bce149a75bc2b105ed3ad619e8d629d6702040428e989d63029c0b6817a9d5f190431c4ead80fa0572207c641081e1402755c16d1d530e7c25f4ea784520bda752c64506393a8e1cf84b89d4305b425d4e9f8c860a741904e9d8c0a38a274dc5170a2a00da2b9c087010a15ca74cc283047d3a5e114857c9d2b08a41784e93837208c2748c087010a3a32747c7610e85104e1ed841301993a3628385749d1701a43818dbd1b2236fc00781fa9d13021c1e8872a9c1b35a47064dc59b8a0e92743c3611c33386403b4e858a3215ea741c03f06da0d84740ce1900e939fe26b8e7d884e12e273dc597077d39e624c84fa9cef0c440c28dc89ceb063c16c812a9ce7109c26684b89c87161c7214e71814e05e2737c03d00ed389e2908e269bc709b4150468f85b2378c34781f89cdb08645f14e6b855e0b32734c3c90e55399e01c80949ccb00e41ba8e6385ce01d2730c5890b0138f672d830c8bbb00e471e45d78bba175c31c4e5f8a0a14aa72ec0d1007201ca72dc2b705ed396618280cc9c3b09b40cc8e1c9caf163c31c4e558332354a729c5190b01394627783f29c9f0c941af4e4d8b560332725c1a31c93025433686a09c8f36341a94e4587c638ba6a9c27b1aa5390e28985808d0b1a143374e418b0a160271fcdf907e536d633186850d1a36d403a4d9f81be01046cf4e3d85ce01ca6cfc2371b3d38ee27781a29c7304b46ad864e9c6f17642ea86389c0703e47014e358cca1a940d14e33822a074c01b4e31887604326d0c72b1b4138be13d85ba9c5b0434704c6870c9d381606d82370e7d380e26081629b1701dc6cd8d8a9bfb198c03b46d58bd61b526fbc32506c137be02080929bdb162431c4dbb8a6e0d4a6dcc66300e536de2c5824e8d77021411a81b10d7536d60868467025936a670280769b3f088436086730125363619a83330c01362613d830c8ee30354021823b0ed90b9e330866d01290b8617085f905cd1dbe6dd83608d77095c35d476d810236d233ec0810cf9195604086548ed701a46c64653879a194a324c06b0c911d8e0c18da88eb7037470447598792367a3aac25b1b6d1d4e0c18d888e97060c6fe4749830637b23a3c3c71c05) (ReplayFast.packedGroup 6 0x1dd606c85c68e931d241b3848f02623dd47978d111a311d2624783750262344a374c2d90e91171e09d880e891f04c40068d06883b1d943154131801a0db47cd837106da0b6c1e9800d0a6a0d9c06280b300de01b40318c670322112c6088cd90262105479785db1e7a33d429e80db1ece1c1a098c06f19b2112c0c883d308c6018c204841d1936124424d80d90fbe1dd461487e1026218ac77585c6883b1dec0c8846309ce123c3c187790c561d7c38d843f083a106c09684cb0dd21a4a32dc1af03f10dee32d862a801b00341b3802b00360d4c29a8ba5018a02cc1bd4ba587622e94596c4f70c71003603682db06ce01bc0318b2d07a630d45f28c6b19be06442258dbb19923db464f803d01b201cc32f86fb1b5604bc3a5800d002a3e4c1b24c3585b62cb41b3801b00da14d4263802706e22e8c5d58dbb08962f0c27587f909fe18bc61d811f094630d41664c3b89221f8a596c2db1a263274275806d17c23dd45968c9c986b17fc2fc846098570dcc1b58bde98530f4c031819108961dd4383c0db04b21cac6d7865f000a01ca2eac64509f914d616d84c708b201b429a8be117562f9c0ad8fb9178514d6263845900da14d468a8c69088a04fc0ad877a8a6b131c22c806d06e631b4225815b1f0e1dea27ac3711a3d0cb61bc8d1285b71c1c19685d505b60dc41b98d1f06ce0db41b9853509ea342c1d88638901f38d40394535974a2e3216dc32d1a2a1c1c16d832d0baa13d41b3806d06ee341c0ad85348f5f203c14187ae89eb30a41b883731a4a13d468f4c299a2a345c1bc84f51a25175619685d500da2f845f3836f17c91756383832d0baa01b427a8be117562f9c5e1815b1f0a3ee46b9878308fe1de2367c6510d9d309658b836b1629307e3078ba79b8635ba5d2c02b003618141a945d580da2fa2196c70700da175419685dd89e22fa2196c5d500da2fa438385d50bba0d9c03684f3174a0da4588832d17bd14d629a8fb6974b17540368be48fef05b415b82f28bbb01b45f085d58e0e17541b68375067a30442788d168bab1c1c2ea83670056006c2ee84f109e61fdc1a985350c0a18e2596c36701b20dc463481831b7630e466347f79f3234223facc9f06e232723f9ccaf06e232c22eecca31a2e1fcc1b383710fea343406c83b30bba307a3fac0d91a5e31f40c18dbb187233423f9c3670056006c3f983530c0a164c31c84f709e61fd409d8c7b06e231f23faccbb06e232da3f9c7f306e23eac63947f38fe631d409d8cb08fe713c463b813b19651efe68484f11a191c1e2ea87f886f7156c20a432f8ebe1b5c6b742db85b601b45d3832f187a03745d28c250baa0d9c6148183027636ec61c8c2a865f01b416d8ba718820cbc2788c3f06ee30dc61a432f8baa0b6c1f38367018a02cc7b587f7082a156c2a987f30fea0cbc23f87be865f3dac3fb860b0c4a1d94383837b06821efa16dc2db06da0d9c1978c3b165a3ec261dc371185d0cbe1b382db06da0dcc1b8832e987338d46f84c37876605f2197cb2d065e311c6228c3b09ee0cb2197cb2d065e30dc621853509e618e2197cb2d09ea13c461c832d8a6a18e216dc06d174504c629e82671b7e36f41b28015065e0cb409882db05ae3ef63128fbb8bd61d727dcc13d088e1dea7bdc7011b7a356c6df800d0259175627385d500da2f841f785d506ce0314059806f00da2f945e784151e5e3dec5f54fb7804e006c788811e9ef714f42a98f7a8d5f020c357469184ca1a427dac6430c713ece36b82c8965b00ac00d860506a62cb27d8c0c501663eb27d7c18318fd369e01c8da69f5b38dc20a45d586ce3dac2ea8133090e129c7c34f9b98ce04ec64d45d587de0d9c7b580c5016601bc03680630baa056c3c18773090a34546368ce11a3e32841b68183082a036468585bf0b9a0e9c6938d1d04ce14f42d445d58baa0d9c7b5849c9a2301bc031836d007e336c6348c9d04ce03640c180730cbe1984744866d1a220eac04a8c169823344c3ccc36d1a1117561f7836700de00ac00d84411f360db42ea8b7d1a42337c6358c9f1a12115422980d903060d4c6dd852f199218046f8865f1b561d2c09780f905b232341758d028bab0db41b380c5016610542ea8c110f3136ee015801b1b751e661b380c5016610541b684410056006c3cc80c501661054037806319b2319c64d8f2f0bb603640c18d0f19ea01cc1ea82670a7a198c6df8f679ece00441b24c11807200f46088b770bb218e2608c02b00360d4c1d9853718213e6e68980c5016610545bc8e3687df0d9c7b5806f00da00ac00d83ef1f362de45f08cdb18d2345c1bc8f991a2a129c24e83530266110422a8453193a14bc29b81830c02331c6f8865f1b561d2c09780f905b2322c1758d009f5704ec6574fa99ea618aa7d3c39f0af53e9625b84e09f43165c05383c09f370fb47cd8fa09f4706bc7b24fa1898a1f3a7cdc36906e201b47cd8bde9f3f0cac1c94f0583123c127cdc02b00360d9c3ccc55b06a51e3e3c78799039620027b8c1cb0a591a1604a868502193dbe133825917d6173c5ed4f6b9ee23dbc1b3806d0056006c7cd8be11ed63e627cdc36700da00ac00d837106d23e6a7cecf9917c13dbe2b28f6e9d0f005c0038e869f373dac5ef4ba5974a0dc41ba8c34974b01b45d3836917493dfe0368f7e9f330dc41ba8d069f2f))) (q (ReplayFast.packedGroup 6 0x3d342b189488e4f1cb43938e8d043a310a3cbc2b70f2e05b462182f304e60c2c779cd691de51dce14e877285270a7c1494fb98c16189a7dbc1cb1f670a941614f57866e3d5a555c46908f62aaa7d8cd410975148e15b830105e50b1e78e82c686730ce42914fab85f20c4a7d2c42f02e212ea3dac00d0f693e4e1528dd88c2b18542a64ecb9d9618a27c3cd7b0c550f661d283d907813e16064830c9edf00343dd4f6d801a1eda7b4c0330046047a203c40701993d9e7d0827d07ce30f2797c02b1e5d3d7e301863d0c713d4e21480369bbf377c3124f3d8532094a797c0c5074914d6284860b0a693c1e6ec862a9e073d641d24f018e9a170a770c46f090a28ca765cfb30ebd3b0601b82bf1d0f10ac300467781c619da732cf0117cd392e3018ec09c6b190427f4e338bda18e270bce11063d37f63018eca9b77029c0b681789b73166c54c4dad86b614fa6cfc1b90a713626312860d12c935ce1a783c08dbb1b74162432f865e34ca6b2c35103d614e26afc2a50e721d0a6a9c35107812e965d2886708ce2212526c3411df11ece00687b288cb11e423d8465149934be5d2887f08de21c2692c29704a5344613a8d5e9a1b09d42dc4cf18c1e24c2668c0dd1bf932ee0f08e328edb03543b647bf81ba1efa16dc0d305b532de06e8f68851b038c1464cb381b2385a347c2650d1d32c612b8d9e8ca703743294c118c1a304259cc08916711a4e2c58692995f035c04a469b81f21a6a651c0d71cc91d6607087588eab037c3aa4753878a1d4a384c1970e1131f60cc8d888e7f034439f4c7b85620bc263bc63d1ae5311e08c8d7480af015c0f746498a7a1922622c16d0979310e0b684bb0bfe0bda620c3e304ea0332120c1cb04811e563ca84c30f2530fe3a286cb047d19ee33d800300223a0200fc01f00660d4a61ec5c91dd618aa61dc5ff05c930d615882f298570f8413a85770b6d1926743864898531c4c7034c2787c606642704c1188d210642284c0598462f9a5edc6110c1a2bf25d2cc231756308c09e8bc2972b29842cd8a649723187c172474980721d225aec52d1e76171259cc06d01ca354a3dfc37909de0fe23bec1af04ca07e23bdc6011b1a147628e80368ee7190c2ef4753864e0e4a0ddc1bb1ac91d260688ee08e130f7c7d245b58b12147c1ce857a8b6716cc06585b48d2708a4126464d8ca21ac2238c46b08e211dc54345dd80a60e1403f45a78c1614147a986268a6b3eec31343ef8a7a3d7a1abc5f10bda11821aac5b90a990b6e0208e4a83e7195c31540b388c21272057c18301be36ba031c21f0d823c1a006c00d020a3dfc1ab806d015e2f9429a83c7001a2eac079810500c6054c5e18773030603841f780b30d1a1d4c09683551b421dcc0368bab01e601bc5e7806304b207cc5ed864d008e08545e440b380da2eac0c186a3034502be036835700de2f3c29a800d020a0b6c6158bdf17ce0c942d386931ab6054c5e18773015e13c43a48be8815f01b45d581830a6a01bc5e78367018a02cc03184151e5e3dbc2ed8f3d17b60f5406f80ae8b4f01b41ab853505b630ac5f3800d175603cc082836702a62f0c0c1812d0882169c7b584a485b700340368357175601bc5e7853500c60ecc5d083a717c60f341958bc300820204079818305b6034c337866b0d1a193439581f30255169e0368357175614d4006810502a62f0c7dc877b17ce112c2ee435786ae0364068853506da169c60283b31935169e1ab80d90fe90d5e006803b00e6169c32f8dab0cc2003401d853506e60414037806d00c6054c3b983570efa32846368ce1074e1d4c0c180f31a3a0f34195870886af01b4006810502a61dcc32f8dab0cc214d41b8803b00de018c64f8c6b19be1d4c0c180f3025a0d541ab87098e12192a3bec06d001a04140a9877d0cca1a9427384f10f7e3154637818703451efe036800d020a054c3b9865f1b5614d407987bf1946203e0c8844b02591efe00680f30cbe36ac330803b0a6a01bc031874b0ea6060c1aa844b06ae192c671870983e61caa2d3c65f1b5614d41b8836d06e600346858c6701e6169c3df8c9b08961d2a2d3c53506da01bc66c83711a12199c369865f0e1236941b380c5018602cc0368029082a3cbc2df85db1e7a33d41ea853d04ba0a246d685a704663c0c67846918ab6191a342c283062914d629a8c9c8b8f063c34845358a6a0364006803b0d0a0fbc2e38c6887df139c1f747e183063722342c6851a25171e0c185c68eeb12dc1de470783061dd2342c685030631a2342c535001a1a143f08707020a05f2383c0c501660d9c20a814100c60ecc1d58e370c062ce45c48b9106ee021c5c9849d0bb617342208b6d172a0f4438347e1818a02cc1b3841500de2d7471b46858a6a00340a080d900761a146dc86a28d0b139c29a800d028203640d1453580da2f821f7c4eb07dd123e02082db81a60252098c04101a61a12006c0c505b602cc1b3800d082a04c40368b111c6d0036098800d00da2f845ef836917c90b6e16d8131184d0b6e2478131001a14d416d806d16222f845ef8369064a2f943a487e10fbe2e823f0c67501a6011404a474980da2f845d5844b07a60314061870506ca14ec29e874917d51f7e27b8e2a8f070da45d847498b9a16ea247c13100de01b45e74131891e00fc09882db0e92139c64e818718d2) (q (ReplayFast.packedGroup 6 0x1e5a6a9c47b08fe120c4334d2f9dde189a4e5c4c3098a272a348c60b0a123eec6c041598abe1a4478a8d690c0a164c7da81591146362477a84271cfe136425f84150736354c69783031ede03326a9c5930146354a1ecc5930046028c1a883d89e2b05b46c44ee19f86256a6c4cfc91fa5296623e848114b135e65448485148127764ee8479134935de23d847f14b50dee1bd843e9aa335444ff4d2f85e60bd401282bd1a5d355e08f81769aa312144f9494d935a11fc4ce4797914221b423c887e82b3164c0ac879702da3014271894d072e12fc2ff82f70bee0f8c2fd81bb0a9a0d345228417067a131c6a889791aae13144ac4d579b121d744c0894912ca1c7c6bc4d51948a354455084c515d13546315875f0eba1b5c38d871f02ee0414162843f0bc6290453c8d771531301605d8ff0929b0f6c1cb83b88f2f164c3cb8c449147022404780b1017e3c522a5c4c1129911c6284859b1abd0d56006877682b305641a6849d06961a4477083551aa211c2012c08b004a4032238c3510696405c23888731fc2401c0b4806d02b6047a238c2bf023e355c23883190432056a238c303060a0bac706846580da056a1aac1591dc218142c986911f6a0d3424e815706a90f9680082f086ab0d3423285370a5e3c3426d849d06a20d2c0bb901502fa05940b4809d075a0ecc7ae8c0511460d542fc85470a960f94238877b8052070411580cc86ab18147fa877b1aae01bc0618354914718847fa84718f0a401a232c8a308ca402443f847114ed3b863488ed99db206ec5d24d2fa01e401a522c8a308ca3b8455048a3914629b45438473146d228e574846908fe2912348c6911d3921ce045802d1fc105662af81588a2b0e1c0ad446d854a14d20acc4db20260564451851508ca402453b846d147d145626d901302b234bc01985930a2a14e40118217023e21ca797c60f0c1627aa697c8a309b6404c0ac859307b20224051809d1eba3cbc8038031023e3fcc2328d2e9fe7164c1ec80890146136c809809d1e5e401c0ac8031023e3d74439c8a3093a30144394897912e130c43f4873898a130443948a389b6404c0ac85931fe600cc0118515023e14e410b88a2974b0c0417048a3893a228c8028ba5150d228e60288a29fe7164c1ec8089014602747978d9f200d3cbe0628f2f082a0ee26cfc51703aa14e20acc49d0b26056428a8539042e056a0acce9d0c8e12742c983d90112028c04e90151fe60ee420a80c50196401c8008d9f0a2e0bdc29c8173042e05627f9c59307b23fcc05180891e5e401c80bcff50aa2188280ac1030861404e2c986050c7638dc1dc47b58f6a13143d94ff781763fda808c5090b3615c2807c0c30461403617982f5011a4002805c08b011a0bd2804c48908de12144315007a00200dc0b48fe0a00b401423b848b1489401643384731109400e05c84dca0030af415f80369fff183c306898e9ffb0fb46984aff95fe0a0c48d4ffb8506233a1ecc3d9077d3fe614183129fef065c7f84ff58c0a0af428b86009fe73b641808d9f04d60c627f8c0c7033235aa376c61905c70adc17182f08d8f1b1c376831305f20bc40be821d012208fa6eac2830d8e375412146c98d921bbc1894fef820a05da7a4c1cb1fce10f47a44fed95ca131454e4feb8b3217127b8c4c5098229f279dcf711e7634c23bdc037057a1dea7f4c60f13dd3e1e7c382c89fcf072c77c8f711fcb178c75f490f921e3edc4e84fdf8bf617dc7ef4fe392de13044bc4fe185ee0bcc13982309fbf08142a64fdd8bfa0bc27edcd3d0c493f6630d86009faf244c2954fa381be3e8a7e5c603056e18643004d9f9b3e08c24d5c9ab098226b232bc6570c4d18ee7e78fcb0c763f4e7e98a7e9fab3bdc7a54fd389822a227e8c10b1d95367e28b8d9e9f973f2c7e7c4091c693f3602f83529f7b0a947de4405880a3e827e5c63b1f93130c7e3c4c515893f0e261896e8c77163c31d4f1f856e3b64180861905c706ec1714f1d86163b9a725c61905c5357e1ad84731abe18a238cc7190eb9357e3b287330a7d2b8e0e5850515bb3c7c7d946d98a0a182c69f463b9b761e5c36c863b1f811b6636c8a9d072236ec36c895b072e023c0b68ef5188612ec10e84170bfe0bcc1398231005235a4066830b15262a8453c89b90a0e3a343068d5e955b1d7c36b82c30bce34fa4ecc29d0635244e78e82c88db3156c36c479782da12ec2fd85ff1ac21c9e29c83ad02f11b667e187270db2392c2628ae28db31c9c1cb8dbb07221e5c0b68c431c9612ec10e85ff1d1a0bcc3a182730db208c40148d691dce0c2c4c484c513ba3edc48a47979c96131456e4727872e36ec39387971f862bc40b68ef5188612ec2ff82f304e608c40148d691dce0c2c489846908f62ab2489c4c5122627647e2c1cb1f273e4c6994fbf839637661528dd90c5125d62628a1a8f2f1c9c6dd8fc3072e023c1c8879702da310c25d821d0bfe3a341798743098a09cc36c8231005235a40bb80cd020a0c2c16482c503960a94469479782da3bd462184bb0bfe2aac1798273046200a46b480cd061605dc08284c5065e2752393c72702da12ec2f886390c8213144ba4727872e0e4439387971f7e3f0e3208fc182da3ec27dfc4c512563bd4621895f043a11a4747ce8d1d1e34ca3cbc16d097617c431c8641098a25c2393c7970e4e) (ReplayFast.packedGroup 6 0x23b631e84971e1d221631e90448f9b02e427247c982da0bcc18183050a9721cc0ac816d1fc235a401480cd072e133c622452b93a22b9c487451d8806387a0ddc40b07fa03320acc1bb02b22b7c26281bb02b22a4a163c46f14dd06ee28e8ae50a3a2a24295854b206214740dd82b705461f240e58f21135a10dc21c82c68f9306ec2ff816d097e40bc78985f90a96118c7508f8b2062147439c8a6c8a9714ac818851d03760adc48b81cb1f26277a295c51d03760ac44bc4523939e3f14485451d8a3a06ec2ff90310a46122423d887b0f9a1f247b8816d0e7212fa291c1bb056e40c428e8fe90a4613144d98fbf11e90b1e0e582c70a5514767fa816d037617fc25f851d1dea3c4c81885f90a46152c231848908f63e2c39c88808a970adc2a58615898a23ea2a5c1cb098a3e4c4dc452383760ac4823451d8a3a06ec2ff902f2062141c15b852320a21304476441b883623ea291c4c12096414c47e451d837617fc81782b10a95146e7f2852885eb186c30081bf8a3614720ddc1bf15ca3e442918463037640c40df82f5207222147948a448a473e440dd9039205e105c81881bf02da148c2838dd91f7a277a0ddc1bf15120bd48188dd9058206fc0b684d71ac20bcc17b8fd31c4a0c240dd8aaf148a01f410d85630c292abe48b8aaf039618347f7504182da0bca26bc4d7209929b64778483104122164428a6d08ee21d27f8c60f1fe137666ec84a91f2306fc5444dd9837e25e48038ac4883b107429448fd8396376482048ed91da234447e84191f79276632189d89de7072c2838f9089af05b477a82f31fc2136426b830900523bca829c46f08f629aa828c46f08f623aa7f7cfef1d9541360b6904d1de9389617a816d205e3b242f88c05097a05e431d83af1c493afe75f852aa09f0a0c69884ed06291b560e582a50da940e6439816d1ac23f8417b81bb2071413626c8ec8a097183430789baa093074c0f08036837f13140df441b9222106c4648fbd11b540f64e9860f208634fa0dfc1bf1fe93fc68218d3c837f2a7428381bf206221cc0b6852305ee35847f089b9037640e48178a79082e11bc7de8e8f859a256a0dfcff5206213140b682f71fc206fc01481bb043a0bcc6b08873141623ec54e8e8f13720c2c6ac895b03963f7c54f8d690b1e1dec1cb83ff097e31141dc85f71caa0cf42a685a715313a3e54e816d05ee087443982d51d923fc477a84bd14f20e442378e8ea07305b417b81bf05e60c1477a84d71ad21dea81bcd6b0186015639c8054a067163c1e05031a0620bd45745031898a40c2803c16d200d40c617a8aa0a03b178c79c4fdfa06608f27ebc4c312151076394841c9e43141c790406384ae018a7dec60f1f793f2621b84391fad38560e5860d1a7d34f63128d3d1e2d221624184691109185670a82a085eb185417a815915bd185617a861515c93e461528f90920f241c26188ee9ed7082c172461585ea1854544cac509862a226abc1cb054a107c36ac6130daa3eca573c613054a1b523a2c0a302f9185630a8ef51ed6180c213816d0c2e3c2415f82b109ae136471180550c06109c0b686171e123c4c39cc16d073640c4800461582da141c17a87451e3e4074763902f082e17ec2ff8d6910e60bcc17b8fe1060a0c0c10e81bb005203341cb8c4507c61854573903d13be2abc4bc87390e851d166ab816d05ea40bc2fd85ff1d8e21cc17982f71fc2358410e81bb04e635a43a28d6b0ef60e5c62283e31fbe2b9c81e891715c21d0c0e587311da52b9e7e48ae68e8b05b481785ff05ee08744398d5705ea3fc40bc84bd01220e4474687450d96090448b4d5785ea355c6b8897895932b242618a8c9c2f0a9408582c485eb3fd481c82f51c2e056481b4e179c2e40e478f9049098224444e981cb054a3e3c2aa8ad28e730a943098738a093385c81c902f0bf617fc0b68fe100520bdc0dd82f3060a35a47738397188a0f8c30a8f1f098a23ec4dc8ae31531385e70b9047898a256a70bd01d02da3fd217ac63f02da3c4c77a84d709b23dac6b480cd0606385c17a50458ea20b32821c1c30599410626289aaa07f130426288eca07340e47fa503d8a0e15c2819d0331e2d40e60b686032072185c7898427097e3dac1cd8f09200240ee05181789e133c247f0503982da40bc2fb85ff05ee06ec81c8c0505ca3b2281cc16d205e17fc6ab8d7105ee08740ac817901223fb481b816d097a0e442628e8d0e8a1b2c4ad824111f540de2628a929aaf05b481785ff1fc200846b0842f1ab2355a81ac5f70c6a18c2819c6cb0e6d40c608b80a302f540ae0b6902aa05f05b425f8ea1072e3014271502d82da0ac4815c8731d923fc425e9029875e05e2813cacb09862a3a528ca51098628e2812c2a52047072c79c4f018b363c022a5c4c50a953f4e7e98fe0a0430084018811ea03f0f7c26e440787f6101a785cfe105ee00c401a84311e154076158900680ab05dc0bc8055023d11c63068470a03702e42714487890e28fa377c6590ddd0cee214833aa0330ac476741598aba05646c2c2b11b09405e2148600a02b05cc1685013820a0b3a807c391067a0ee2803cd6105993fd626084c514fd3b2617b8ec905e53fce14185c49fa700840188d569f93166c5704fbb84d60bc26b5c30d1ad53c563b287330a813bbe14186569b030d2c29c4a5994b2)))) (q (q (ReplayFast.packedGroup 6 0x11cc471452b8a5611fc2348a4a8a5728ec2398a7288eb27cc23989fc883f107c23f84691485107e535847314690ea611e86cb083e05644c4846302b214ac1d486350c66015426f8c3f0bfe3a821d4c52b02b211d42018f6d0d9217fc2f98959075218e2364c15914da1bb2295cb030a0e1b242958aa080ab05b42918ec90bfe25640478d6b01860152291c159180a13ea23ac4630a02056220fc41f02b21b2c11e847511ea148c47e8fd68a47107c11e86cb08ea23d4481856508ce239a23ac15908ea23f439688c3119a0a94518447582b218f423a856511f623947688ff7121d11d60ac8f5f130a40aa20fc1590d9608f420f88fd08ea25740ac88fd1f86072c7e44475923e2a7220fc1590c7a3d7c365823d08c6107c23a856514ee3b447fb890f206a248a23ac41f0aca11d415190231292119c4b24475883e15940ac863d1ebe180c2918a6d02ca243c2618a5708ce1204441441f953a107c151902312b5107e2b28a9d02b218f47af86030a4629b40b28a7f12b6243c2838a3314f2107c23a86d5107d29de639888b08ce21aa365c23d175a29dc3658aae94ef0ac42318a771d9e223a61fc15902da40ac0bc84df0756311253bc15915ca0ff415886071ebe18f4816852309fa0594272488f94ee30fc44748e591ca207c233881a91cb120423588e498e712042358a4a987f12042358a4e94ef29dc43f8475147d223e4368467111d2eb611e846302b2100c5728ae78d962622572c2b102b2140427d86351fee3b240b684e501960f7c572901507792b961868e9318f525a663a8bad06e231ca309c21d0c2525660b684be8e6b06ec39a491d82b2234631e8eda8c270e442ba456f816e02d4186452382b23b24602891c8837141c2b7440f881e056211ec5231db2106c0ac85230c8a08f43098d5711a217fc2f98639124625a2468cd570f9225a2309c41b0a460ac43e486c68837056429186450c2617cc31c82b7056217fc283823d124623444ac841a95af00a411846138a46184c3e4823d1db2234439687c91db223444acc4c313a63f144b748d18a0e234420d492986020c72468c9b91f8a256a309d0070a46184c11e47238986274a309c61309863b64283903c8c273b647f889b88a4708f430982b1056e1c8c4ac852311a2130c61f48d189862552391c7230c260adc15882a3047a2b5c46884c31251234681184c30a0e23443078fbd08663f52494c5071252183c6998fd50ebe10cc3ab4ad792b2184a485c12718d91c8e309823d05622b9a309c613047a2b5c54e8b5d0e46242a56bc61315ca1c8c3968ae5098608f4309872316ba141c56b896e95cb184c5ae88fb15ca08f24b4c4c30a47148c4b44d5792aa30fe47a8fc513652d760ac8aff8c82181c72b496d89862b62309c613047a25b457f890b0e5a141c56b8fc295ff2a74573c8fb15cb141c56b895a921b130c486496b898625aa485c4c312d23d244854ad7839610724b6c23d0c2625b256ad049059925b636385072086107248ec96d02f1184e11e816d05e60bdc139821d02b2152c2688c4502f20e44048862b0ebe1d04746891d0d8a08fc5808283145d103e3208e56857f1264207423d847a184c15f4aaf9542056447e8efc954f123478742bf82b20afc4c4c8fd1dfd25b631c83b509fd0afe2f985ff02b225b4322863912463bfa02ac2b1057e17fc0b68055097d25b615b82b113122a844ac852b0a0e2c0a4acc2b705620afc2ff815902da3a8425f84d1011e40da295c4c3154e106429546c992da130c4ac461382b2184c47e86c702b223f415882a30aca28c47e184c30d9128c64ad8a2d9e72072c47d46138c262a74518895d89862b5a476c4c312d1184e0ac82b705620a8c5578a2d0986184c47686c99222072c3648a568c2723b4283895d1252250c20c86131b2e3d32557c2b70562247c47d4a898b3636b2519c5071466355c4cd4a3182b228b67af89858bfe248e0b69029097d247e4ad9025137123f62668ef4847b08f436588fc9237247c0e5898491fb23f455090391df923f655084d78986135c56d488586822d7239ac4fb0a02134c31a86331e060ef2398c6410a011cb626189108d9731dc0ac46c986823afa11ec23d0d921f2477f46c98d962a6c51684c315aa1c8c57f891b02da0bcc17b82f9043a05e404886c9047d1c8e2c781590c8205b437680291fc11b2e0ac881315421b2c320858f0dda3bf238ec3df1b891bb60b68fc105e60bdc6b484cf09a23b9a365c92314622c141418efd096305640b682f305ee0874139854b09a231140bc8391012230fc746423d82b208f478f87c909621b1e56b84c3153912c647684b1098623ec53c89b9083e184c779888512b512c64e98a571552244453f861306823d3420c87351de61c744b79013087d08f636384c3153a130c0ac8f5f14da18f4763860310e6282c47d8a790fae2a7c141841f11da290439889b90c321bb4184830b1e1606ec0af84ff098e23f478b872d0e6e1cbc39186cb0e9a12c478d823c8e63184c779895b1ae2220409390431e2e1cb439a872f0e621c7c34a874d1baa1144698810506e2052a363c1591ebe29b47638aa915ae244453f8a1915b2106414188ed14ae0d047a687350e621c7421f81050d8d29b60b6902b05e6274618489cf8616152a487c63d1da2126c27283fd0a0123f60e181cb1d1d) (q (ReplayFast.packedGroup 6 0x1d2745c6990d411af60d882350d793a1e2c785891db93a062b28f5c9cf718f42804e3b81c238ea72cc04f023d394674583610022005c3b54e3d86de3942715c06700d20b7a712cf5d04352ab60858f768a372ab42f0851a955b2ab43134df581b637d403b4e1f878a0fd270ac05f03dd24563d7811e90430acc01b8113059d1c96392882108f6207223ec8f9122a11f441347258912120c47744cb8996058c34c87249bfb16246fe4e0783c639aa6ffc05f134937be50d8dd9898a28026eac22d044605626e2c0e31c0d36d60328dfe9b5b0f4c7b14271811a09c40664d79879a0cac1af4d7781ea06040b14cb389d2061c659468380761a0a6b8c32506d610ec1a24d6b8aee34326b2c0db00ed07de0fb854098df047c7bf4be998de3df45f44d5787aa06bc3b7444d883211326a8c5651edd350e3fc84c50fa532de3eb8caf898a1fe263aceeb0c4d31ce0378c3f8bfa17d41724c399dc601da611c61d1ee530162c58e968d6f06bc35b877c97b718fc18e428d84ba0a32557c135155d2eb60538e7a9747191427f4b918b2e359259cc19916712b9e2c48f4695cb034c6f74139827236d22d4c0870b512b5e0338f7a8edf14f43b783ee955f060c4aa4a8786ea00fc03a4a778d6a1994039800703f51d2e09d8cb706e2356c3a58015000a3a02536c0831e0929ae027807e94b3163c2ef4a538b2e18e2521c089011e0efa430c08b011e12fa15cc2b910c10096045808d017602f471e8024945f2b0c5348467154125365158509145d145e28b81d503fe0702439c94d10e528ee02e811e82f705ac088817a946f00dc0b4900c946b0adc5c849238c3e405a26bcbdb09ad07b60f68922946716b413585de88eb11d4234847f13e928c66118bc31f022e8a516c08b011a0bda4d2c08f1349287e0cc82f29413109c7a8426b84d609bc2be49f9808a32ba4eec2b1059d2696198803692ab03cc096494d929a12144aa47cd816a1f322dec27b0b7926261578f508feb1fd45e1498582ce12ea4aac99b133a11ec4d249239a860acc08a82ce8f77061c27587ba90cf402480248618c3e3a1a15ac115006d0ace15982b5006d0ae615c82bb006d1e5e3cb8861091228da3cbc48308f6219a243ca590f2e121c543442b8c3e10ac15d86008f9f1f3c48ecd771af1240e05383bc91db2f9c3a48c1c912b0464169487393ba26da23cc87313f2282423c8a1e90e7354423f847b13ed1f3e5348aa108f22ba23e4cd0519f60c4465047bb81c230e233dc06b0cf51ebe07e80ff0c011c760cb81788a4703ec0bc44d78c162af2258c58b0452029c0ef825085c70c0c72c405582b208f423180550c8a140420184b105c623f426b852308fe2a72291ca3b0986294a26bc15908c6191427e85231fee140420183fd0816365426b847f12b61ecc0dd83030e3a0a8c51644d782b2118c32284fd1fee14041fe840b1b2a135c38e872d8bfe17e422e471d863e0bc41358ad71c21148e15881590c8a411226bc40306061eec0dd42e385c60562258c159047a0154573815908c60b8e32284fd1fee14041fe84e502da1f240bc85f31c55015611e846302b23d5411e846300aa148c1718903047a015417184d7153a12c423185230f5e23b2258c463153a120c2918c4709862252171c055096208f426b82e311f6118c291872c85c7118c29182e30e3a3f0c3d7c4371fcd1cd62618a188e3b118c2918c4711050b8e171850712b6072c80e8d3e85c7187c29182b710e6056438e87cf05c51c7615b8a0b20860a0c78b8fdf0e6e08743788fab18f5135e39a823d00aa12c430f82b702b2135c231871c8e6b08f402a84b10c3e118c0ac8aa10e3b18f431844b1847a118c02a852302b21c7425889030e6a3bc4365852b0806147473c86351fee13941ef83b9067a1ebc7f388ec8f5f3f9c4aa44b1847a015438e84630a4612c43d7890591f611a448247af8f5e130c2348aa88f5f141c4ad8e1514f112c611e805508c6148c25887af15b6130c47c47af88c62472258c055047a1cd425846cb8d9611a4241888a8a470adc0ac816d0a4635a417b8fe105e60ff40148f1c8963118c5508efd056e05640b684b10a4635a417b82f30f5e0ff478e471d988e1c742a5c54b08d2120c448491f88ee21f22a5c88108ee29e2291c16d05ee3f84291822b0a951cd611e8463123a015238ec46302b2234438e8aa085c70b3416782e31ac20c2c18481730e691c7638e815911a23bf238ec2b7200d0ea638e83bc80ab08f41d48055103d240e7eb88f4903f1cb447d405588c601521d4c81f075208f4231805512061b1a487c4031cf1240e481891f08fe252481289a680ab05640b6817900aa0ed41d58959188a17c426f490382b2118c2018055123e130c4e9902512dd2396417848b1281230e21b8fd49107120c26188989037220c23f84831035220e471848b1039207e15883a9047a207c767887190e211fc241886e90e329042458880903f056411e83a9103e23f41588463080613ec5538ff70c6a3b247678871153a120c45c48718806220c24188710986210a441c9b9080621c630785071a7e3f540e1833d05a205cc1e0481f82b20ac42318ae508063b3c376c6ed103e218e23f848b10e1207e3768a410906218a376c46908e6290236ac6d508d2120c40f46d591d611dc40e46cb94e611dc43d46c991d6) (ReplayFast.packedGroup 6 0xeb468547478a7a3d8435c87050e8e08645f35059832a3b9a82bc3170c71355625b8d54987717dc61d4f9d9f3a344a82ac59308060d341dc4a358c7e28d2829c38b070a3e82140c2810b4217127f8c27d07ce17227e4ca5302b1052609381489e4f18147934ed58c8a3b547524f9588060ee2776ceed0c4d368e1f185b8824b04cc8254121824a04846d14f6d8c0a3e5279ec47712153c861a9805907792c0e57e8b050b362c0a632cc6517b93ba66528c7102762faa743c59307360d2c1df4da7810201940688da6930b0f747e444d989b226122c0c5810af6390613a85ba90c711cc4314dcf810a373a02ec05d06a5379676e80d11bc9070611781c09b2705b47f04d3b9922318c09d8bce946b0b342fc86308b0f161c7f8477583963cf2294c1cb0e5e1b5c790852889c740c42fd8ea88827389c7204205946a18cc31b84131b2609ec0cc8179040a05f404583e309c61dd438483bd01de0c823bac6050c6618dc30381bb154e3db482583c089c7022c0cc84e30f9a06ec3ba4a358826364c0bc820502da309c7438d988b7b191414d8320882732dc1028645082639142e783208827155c7b74205833205e40b683e309ca081463e861f056e01bc172429f87c6391469d85bc840b09ec0cc817902da309c1f184e502fa05a404582051c8a16f432084131d8a16143038f6d14760f02102cd931d0e09ec0cc817902da309c63e83e309ca05f4176816901160a7c28c858103760f0402e89a5040a28d23a5c3c70e953b6e0c181a2853f09ec0cc817902da309c6c983e309ca05f40b4808b1db63abc20986071eda396414f80f09b27364c72a47e182761f821e8c3d11dd1412e02e8f6906a506fe08e8115037d3e5e02c8e469b33191431c4143828638ec6cc8e308d0703d43414e1986da38627a9d007078e3e5a70cce191af13cc60438f3081ff03fc7a950499d3607a481e4d3b8c823b1230dc61b1a753e9e2c48fa6a08b1484818469d808a034c34e4fa982a23df27a7c58b0452094279ec72f0dae3d3c29441e7823a079a726c59103ba3cf2707c5ad1c992b1615982d08c13041476b45e18c1a182c3078609158a2aa44e98ad30bc222642488d3b9a7611722f0d0490c162b4c2ab9045159e178452b8e0f1f51052631581490d2a1d9a824c48314fd411e23f8a7ea08b182c2a88ad29507076c73541e783ce0b4a44ec89d1505407e20183c09c97065c80f431b8c7e0c6c7254c559db23152821c59b0b8540f62ca8538880b0cf4202503982223b5a81bc5071f7934d61528aad0ebe34d2271c19909c540d62c582290b0140c61cf8e60a05f16242cb81589207165c481500581be4012816c5931ebd174e13785d3054139a60708e689dd30c9c774502b80b22692814c5b30b760f842c0472583061c9280ec46f08f627f280bc27d01e1404e38983f2a01300fc1ba88748f2f095c3cb500786e221d2802c25d1b7d37de1e383691bed3fc628985389fdf061418881a89ba703bc6e94fe987b613c426e4d9d9b3a04b27f3c2d903f13f962c48e849a8f061c6a34cd1807e33427efc3cb04d236fa7edc3d50a7a0d8271ec3c71c79374e1378dd29faf03640a3807495af2b5c1af4e4f86d2393a7e9c53b0b753f262e984149b3b367403c436388960d8a7e2c3c5064e0e5233bc5c10ced351e1e48d469f83061412d872a9dbf02141308dbe9b3707e46cd80789aa7363476f4013802607e243ac0dd00ed1e5e11a8288866f0f7c19b473d846a1cf22a2c0e3079617041fb44878a8e1512242c4870f2e354c245848510e9371e2418489150131566508bc3027e3152392c0d91b8d11f6392847c9f373e6c5ef412f8306111c0974f299e522e6a7b9cf7304a13efe0d7868e9f5703741bc83f91bf201d27c8c33106a536be6d78ad71f1f00541af4f8b85ee06541784f839256234c0e589d495bf131456f4f8189c21bd40664f7d81da29aa010c021006a0d4a3e2c08f011a39023bfc77f09061f127bdc5191cc13dce00e802d053207ba632cc9902763192798c3cd1e61228e2c988a3069a290a72dc08d0116396a321c6431e21160e05f80bd011e02342c14eb7811a022c75b473783b6225236ecf4b1faa1cdc2f186dc9ee33f6c7a54e43811a023c7214f6d8c6612442804f638c0a17bc2f686030ace083c2a64f5187320ee27a4c3e11c5d3d1e30286030406159a79cc54d0acd19ee1e3867a9e530dc45c942c381ba036c5b741b5835e06d41614dc38c1e370c7d94f218bce0b0a6cbcd970a4d3c7e0e58f8e8637083c18d4f1d835e3c6e12c81fa9e1f19b42474f0b878e0fca543c0dd150d3c16319819909f93c0e5bb836b16f12a0e541848910f1227623d84831139227e23d8483113d35c624188869a5f01246b844b38a12166c6974337866e12cc1d24eff8396146a6f8c0db1be10ae615c8036988b0e7c6224efd87c60f7c7424a1f832e287a779c0651de53bd615382c49de7019c0358bae9de313ac0d347718622096c3b84029806a00b4014802107c93bae7a6847f1fb53b8e1f18eda9b8b0f2c6e24abb8d6219b46ee4a9788120ee2459cabb116611ac54b464987aa192276ec0d100ed1a060c280e10d011dbe1ea876e98eb31d42e44edb84f616e276ccf83028e04ec6364ed181f204b2763c71707e53afe29b8e14989f06146274e9786560f341b04e8f8072))) (q (q (ReplayFast.packedGroup 6 0x3482440ff801a03fa17ac00d05e906fe00681be991f00347074c73801a40aa637c00d1aa531460068dfe95ab00346e94a89801a3a6a51bc00d1f0126de0068ec0934b003470d43e5801a0f92410c00d1041204e0068a36900700344d241ed801a07b2171c00d05c50ace00682b2837700340dd4739801a1ce2203c00d080d200600690008ffb003480647e3801a38423edc00d1dcd1f4e0068e0c8f8f003472a47c1801a3872066c00d019910060068400806f003401b47b7873a01723daca531bda01523d9c6071d891e460e18f168f1f087413e8f3e8f13070c44a42518b2e029c1284785801a3aa40b88ea3073e161417684130afe3954206809981320ef23bbc2291fba40d2135c26b01ce0a823bacf211ac51bbe37782ed1d511d461f18e228ddf16241cf90310afe146472246e58e9a3fca0f3c00d1c4d047e0f3811e88cb003456a43558d0a1bbc7f9409b8136310215ac58b0c71047e0068c431d4208946db406d830a3bb463a826907960384372401b801a047415a400d801a01b46ac400d801a32dc00d83551f121e12006c00d196e006c82e8355023e1dda060c36d19d101be2848a8880db030400d802b8c7e1d42013c38118a9006e037801b08ca08540368c61179204ec647401b8036070c6ac401b88ca006c015802718dd190e322850088cb00ac3c2429f84ce26da0a4c3251aad031623b8148805732dc628802b018a1194231878900de190c082829f0eea1eca3c4c6250c1a1f8a3bac0c1053a19143af87650e5e1c6c32c8775087e179420c85270fb61e3c71447758eca19643af80c1052a1ed41a087910eea1e223dac0c1053a19143c786390b26200a3c7c27d0c0a3d8c7f587fc818b01b4062849102b5031665780c50f6500ae03780c118a208546a18645053e1edc3e9806f01820a54015801b1d3a20043c7835306823312037cc730f6a01b4409806f195e157c2ab821b0f821f1c0e186d88f6b1ed4639c1ab0181190e03681528357191419041238246064c32e41a58b1e190a054c1ab01520692632c36d1969314603680c286ab126c232411f8266009c00d811f06a9308e2cd8ff2911f369432f8d64900f021c0418c508fdf182c3f747f9853217da3f7c59b1dd91f9e2cc8ff28faf189c3cfc75f0dae1de63048d6e8bef029c2cb8252886305b476440c1818217dc3bc8431196d17de0608785098a1fe4218cf6f053f126423240c580da3b42061c11902a50306060813300da009c00d811f146103063eb806d018a2fa40998c551eea01bc69d86071aa2030c060843118ca0c3461d8c731846223c40384a10a7a0a7c774443185f2130c3f7841785624102062d05f026601b462a8d51098e418425090631c6a1f9c26180c51d421fba062c06d18aa118c3cf86290ebe1c6c7bf8105018a030c0158027082e10c421f833d0bee358c2dc45f78bf617dc7ba806f00da34ec2a68ee90a7a201a831c13300da31546a890610942100c7b747e7898e3dd4037806d1a7603141708c3b184638bc75084c31dd214f43f3506180da31547b7848d195d417e6a8881286ab01b40a98a3106a9417624b8cb69b2f141420c86110682365a82dc3e718e93c562828f14a0a30cf421f4faf8bfe36dc77dc22f05ed3a1617786008f3f1834307879e9bbf082c79c414f833e377c06d814e91ff16741f485c291df414447f846911dd32ee01980271aea32ec7354c158c6613e206bc0d71836038c60a40d781aa035c67c4daf8c660c8256bcefb147d00466d7801115ad1dee1e5877a939318344e442b992460ae26dbc42f085a00da6cec597203d320e1e585c107f1315e74285808ae3189c3af87411dda08d42b846bd8c16166c7dc84b30db23bb43b286bd0cb2038c2e144b38c1612ca627c3110d75312e62581810312314a625cfaf189531262c58521044e15f209fc13f1b39062e0c581890306063c641418b989206040c58c569893313c6244c41845236da09bc1371b4d247e234891e938f023462049b781a219224b2c0b50192105222dc42708b521364b2846912b511ae4db846b109a11a4420446b88d6120c4e349b7907e26a423b89b69fcf40047644fc9807603640a080729f53021412b8dbe9a4f03bc20a419d9a4e332c68f8d15033a3382709cdb31c2635e27cfc33d1eef077c81e4edd80fa3b46249815a8bc7178c7bb4e858b623a120eec1d103ba00da747c0d90b8d39d6079813084c309941308cd29c9f0a3c14b8f809393183c4e4454583021512725cded1f9137de1328fe686c70f4c1b1412f827a04ba6d9c3cd1f3d261607789849b5b0f1c7274d6b89ce178268ec5971e21174e07785d2952f163c54b4d0b81a23a3a67dc0391db90f861f08d6a8887110c6d6427180de09c2012c02f0049135e31184d698530e247d4477b81be30a2172c2bd0ef504e6079813885770aec1724739811e1ce2519c60d1abd262606a8db2804b0074012488f8c0e26223a3c58514651bb6376888e8da312dc725454581a6068a146c1891da1004e3468dcb002639d20cec28d033a3072146c1af07de369432f8043200e2f9c55d821919f506760d783ef0d721c1429e8df71a1606741d68d1c833b06bc1f786b90a7a416c6e586d10e2e099c1ea832b0e8e33ec071828d0a8a1dac0ce8ca0a0b706bc1f786b90e0a14f40408087183a34741d58d1f1bee) (ReplayFast.packedGroup 6 0x21547608936850f076c6d841cd8a1207dc259859b0fde410c0d8857101c60a1c36781cc90bb158c2af8e5510ba283c35e8a1290bb157c31184a11e7a1f7642e86bd10ad168e3ee8624833f049c062814b0336067c6da435d8a12168c1ae853e83ef14242d281f6987318943b386950eba1c7c09380c508a2052c0cf83251871292612589a292c715cc7a54947867a184a460c8c11846251a462c6590e66258c61188c4920324046118ab490d320244a288690c9629223c7c4b30f1e1fba325c75f0dae1d747d9864b1add34e61268253040e3892463c779130520c641b806f10612316462806f118d092e28484b30b361fbc10e854104fa092c0f88e248b63188c2d84c8381c6320a692c0e11c79272e07089ca8e9703643a54caf881240ca090c06702411ade03486b69873019461c44cb80d63cc20c6c18d09950b9601682e4827300ec09c4adf86e23d4a502c03f1c311a0e01e8e76828b051434149ed81be3f02459c1871cd1222644488b28c93099c32449cb830e3bc246bcf37195d0f9680583e480df184403741ed83da3c92304c4170aa2182446b485b940a2ab442d48d78c561d7c3a0872f130619344bf48878c561f763af87410e5e19362838f4b1e2e15ce19e81c30c25041e4f18eff11ad003e29d800f038a0a943b486f10eba1b7c3b286590ebe1b140838573115a192e02386df054a38ac7c445739d661ffa083c8870fba2ad447f8d671fe61a142cf819b026a1dac16f400f90462404023875d0dbe0a94715875f0e82041c093864b05be003c2b98f610c9a073a309c2510c262eb24dec9830c561d7c36b872f1f0e0cbc16281c313c627b42f3823d0a4e0cf47b385f6882f105c4d5c1db1ab1219e2cb809f1a4917ae13e905a882f15442a9841680c30d3c0518060882f4064431841710ce17aa446c215035517ae446823d15e910ce2838fd5086617aa433c4170c4605642ab88fd0b62219c11e90269233012c325486788fe122c43e44a5894a293c2348a40882f105c431c2af0c3b187469c4417a032105a3c8c79111291296239847f14f1105e0df8557094a188c2d888630946383c20b406d80da0c4a252c1bf0aae188c2d88867094a2724312875f0e5e17547f68f4d13722724312875f0e5e3d3453c8f3d1101175656f8a92837f3adc0df4417882e08f44f34417847a104630786250ed21bc448c8a931452130c1418417159d0ace4e589aa80630acc01844018c8a12342ea850109aa134c208840105c60a4418f497d937a25f27c9c9d5098a26ba7c4c1070c971b7c0938d6d05be06bc13281fb0d62192c28684210bd5276e43c82a51012183c4448f93065e18a4023875f0eba1b7c7158a71020e049c6b682df035e09940fd86b10c9614342108756882f105c189482193b613144da4031904200c42324f8190163a443ff491f8c8a1472446c91f14ea120c44649bd93ca2a3c4548d3515692116422847b091220fa4d6cf81137a26b27c0c47b08de26a27bfc4991d5924ae495847b1249257e23d846912bd16e61ee85b89eeb09646fa4dd582d200da63dcc3518f605946ea80cc937b11a44de4e4d81423932555c16f155612f42ff8a1e955705bc25f49cd939a26ba163caab058d3b563058ed4908b211424189ac9edf2a4c24188ac9b8f2a6424188b495c32a6423d8ae093af275c23d89b09137371c44d4ee79e4a07840e98ee69ae7028c6b949df93be11ec4dc4f25859a0b4c08e82b29dcf006c15982ce9dab183430789c09da3078c44a4ec988e611fc5374609854a183c3048d7e9d83183c1528f248e73256439c904c950b122c23f8876939b130c4e64907a07e241a44fc2950355079644f8a85091221f20eac1e503aa00da758c01b1ae93a8e302851308550c1e18382e09ae3183453c440da03a283423489fe87ff10341ff80cc954729bc2618aa29287250c6b88a6e9d4328042618a1691132224538847710f1222624184691111226e44d847b10ed3a6e14c82291e7d25ce4b984c512a5395650e84c51405276618089d889b3109c26c4e4f816a02e42704a81816a406a163c2c71501389e112824c9c470c2418580cc9c3b31ac09d8be4948f0ee47cb83bc9473291c2348a38905b120c23f882c9443282c2628a2092e325c44178477129525c62348483106125064a089709c230664066497792ae13144bb4a5b86920ee24a1c47708d221da4a0c4c512a1017e20485f712063e8402f8f90837f277415882cd03a6078430381bf01fe3f6217ac42905e91a4e4a084c31285105e17c84168b63047c52e89a70c1e16c44a482a51dfe23a428d8d7d03860a543498a651faa10f452045b18c0e297408f8a41098a296c32287b4823f269c52e85b10ebe1b5c520811f12923bfc6b784c311d204147588a56823f290401282b10986295c0b68417023e41347648e110332311411e411f82da0ac420b811f03323b2222dc4cd08b526764cd84c51339386e08c8156863f191418f4e118dda04640bb4e0f9b2a32de65b85d48b63189c30789a68b5f16bc2d880cc9c1b00f43834dff9fe23e826e9cf5d02f936de0ca84ff076a05e26abc19502ed354e825817c934b0a6c4d2400d801a3eba4e3c00d138d0ae600682b883bb00340ee4d51801a393a6a1c00d1fcd33a60069058996f003476a4293801a0a4a209c00d08252b160068ac4995f)) (q (ReplayFast.packedGroup 6 0x183403641f7818a188c03184a316fe103a0cfc925135e3bfc46640c58c561d7c3a0872f0c46018c251800f0b6203147a6892d108e26fc0858aad0c1a3b2c61885e70386412c30940c5935224944d7860d0189048e20c860f05ad003e0078d85001e043e20b81230c46018c2b3400f8c46018c25181b7001e1544091810f033e07dc15689811a661d9439988311e7a2312156cd330ebe1b5c1528d6f1c2e10d434888b483ef34cc3b286590ebe1b5c30788690a1223047de84351add067e3118063094606dc0078d330ed21bc411981df014e17dc13e8219062a3b64476400f8c46018c0db8123021e34cc3af86d70c1e159c2d88eeb033e25fc7d9800f1add067e09180630c4618242b341238c46018c2518b7f081e188c03184a30ab62dfc7268e371f423e44481410f836e34cc3b286590c46018c251819f082e07dc0878f3d02450aae1608a9e850b076c3fc419f80c606dc0fb82ab1a661d9432c860f050a067c2a882ad05831424611859b11c6357c475419f847a067a142c06303ee0aac69987650e66183c142855103be092c156c9db12a50aae31184a310fa3cf453a428580c634cc3af87410e5e19340cf41f780c6156c0a5819f8c46128c43b8f3d14dd018e2b181b7033e105c03181f70abe3b5431287650cb208f41424287938a270461188ce850b279446a8c2313c107de0cf8563082e3b54312875f0e82018c0ed855f04a207d410e89e5202227820cfc063036e18ac3af871b0e82158c0cf8841124e26a44e2810b0986178c6bf8ecb1376179c2f482a3038610fc820833d05f2184c7fd8656833f1834031819f105607dc2af884683ef18ac3af874103ea3bfc40c419f8abe067c20c860d0ac606dc31587690de2018c0fb805513ca1e9c3d288d500db1a14141806c83ef18ac3af87410e36029c26281f5125a275408590511b3907d669e85070ae63dc20cfc60d00c62494062855f135d0316315875f0e8234f42838f711dfe070c19e86131199018e0318891036e018c06284170ac6157c69987650cb2052c55a8ab10f1e24020a5cd330ebe1d0430781f4821f29d45388c2309661fbc08788ea818b018c699875f0dae183c0628e170296157c4b0414b8e8207d2062c0631a661d7c3a086d712963ecc062855f14dd03160e1860f0a0e3dc477f833d0c2623aa031c1b71a661d9432c80c5082e018c2b181230832157c699875f0e82183c0a581f51149052e69987650cb214d4151814b1152308c25987ef1046087413e81db1e6a405417b414b8a1234cc3af87410c1e067c69e412390f221f461184b30fde2074087c21d04fa0a1a031c563021e03141b3855f036e34cc3ae871f024e304420c84170ebe183c031880903ee048c15682ab029604144ee414b8832049c69987670d2a1d7c38d860f087e052c01f8c388247183c0938d330eba1c7c22783d30dbe1d9432c875f1ada1d5c16f812305f61434287876f1ca20a142e241f78e822bb40facd3d0a0e067e7b8814d8ae608f2031c60f036e34cc3b287330ebe1d040fb80631f022bd430781271a661d7438f8419089e30441e987670d2a3dc41a1843d033d043e0db80c5082e0d9c2b1855f021e34cc3af860f029a202454582b11a7a141c7b881c30eae012c16882ad0556041461c414d8c1e049c699875d0e3e113c22883d30ece1a543b2873303ee018c29a87d1151e0a8c69e8f710386012c1688105033d043e1608d330eba1b7c30785e9084638ac0878809151634f448c8f70821f018c547860f024e34cc3ae86df0bd20b7c0fa87650e660d746b682fb1c56108421187670d2a1d7c3a08d3d1ee23a44025819f0c9e1a1c08740c5836e031420c8563029a155c2af81cd1a661d9432c846d20860f9c224446d906a40dc45244499a661d9432c875f0e8214246118f431f7a0e444818816839b22c42368836829b158c06281b70aae34cc3af86d71c2e0d9c2af8f3d07020e1c0a680630d9e25ea0a6c6cf12f903162ab81b71a661d94399875f0e821b5c30783670ac6031443c887d105e14240fb859b1e861fbc1528fb31ade3ef42a0853f050a06bc02384230892132c17e865c818b34cc3078a9f00c62024325895280c7049c69987670d2a1d9432c87330c1e14240fb835d184612cc2cd87ef20861504142806903ea018c10f819b0d7e03140a68663007621d20dbcfff0c4a1d7c39781b7039a26344c58f4d132615444c5898f1ffe18943b28733132a01bc2ad8996839b188c7ff86250ebe06dc251872f039a15442d885711e7a27f47a68a0e8ae3214c7a68856839b188c7ff86250ebe06dc25187650cb21ccc39786bd13ea27f45088f4d141e15c416081e30ab6284c0e68cca8d7b3ffc31281b70eba1c7c3b287330d7a214c42c885108320b5e284853506b6150c16b8c108d7b06dc31184a31e7912ae5018a0700de27ca0dbc5570956263c4c6841906ce3ffc31287650cb21ccc4ca850906ba14d42b189970966166c3f7904304ae06dc2a080e303f21ae438b84c507e512ae2ab83671ffe18943b286590e661d7c3a0856310ba139c2558a11142614242cd8f430fde410c29f83c51af2038c6a544ab90ba158c7ff855f0956215451144ab8c4a1d7438f875f0e821f740938a2509663d0c10e86bd1402106422784c7188612ac50b4a25944a21567b8833d08061b3e7d0823c8ae3) (ReplayFast.packedGroup 6 0x189c3af87411d22141c3ae86df0dae0a946b781c71f7a0714715810f0842108c716423f81223fcc141856b047d04a617e812905b90ca63a0861285270a4c2ef4123806a0a640ee85911c4d041e007832f1da2003c083832f0652157c23a81231ef21cd2091c60f0c4a1d7438f87650e661d7c36b81051ade24dc49981230aa224ea194ced113fa183c194855b08ea18943b287330aa212aa194c60f1efe0ca449a432f801e041c197840d0c1e3dfc23a86250ebe1cbc2d88f4d1451103608281190c1e189c3af86d7081a35bc219893908d208f2206c60f0dae1d046b78939126e11a40fa432f820e003c1978f7f1dae280423a823c865f183c0828119174e24d2083c40d020e10fc19789ff141a183c31289f70eba1c7c3b287330246154450e432f801e10341978ed702b110fe2af8106829b3b440074107820e183c20686250ebe1d043978a1b0a0e3d2c0a68f16820f183c206800f087e041c6ec443f9bde048630786250ebe1d0436b81f5098a0482197c10502320cbc2628934820f18943af872f0f21003e08388b9001e120c0838a9c887b260c194c105174d041e0078329087a20fc23f883d108a188c23584630986210c2668106887b003c24183291371109636e8930865310f4194800f084a056421f888108fe130c2af88fd10c910fe0078329087a0564212860f0c4e1d7c397843f086e130c7a588fd112510fe194843d00aa21da212c00f087e10944a1443f8652015221ec00f0906122c520855f001e0ca42418055152510ce49b88df204a283a212c6230abe1bb2208c60f0c4e1d7c36b8d6f1b861d7436f82a51c5603da194c00f08220ca4440855f08fe21ba194c411065222b2208c00f0916120c208855f14811046007848315260ca6307835c81ef011c313875f0e82141c7488fd5038e1d5c07b83291c1238c2207c82f08f620ca1aec6270ebe1d042838fd50ae634fa1a1c60f0fad0b7e17e8da085af1ee47638680855b129c22e428582d2355c6a142639f42200c481406d9bfe17da007c06d001e27ba125c33d020a3ae2031c9b5202226c2007c06d001e018c47e87231371018e0318158839b18ac3af872f1f26067c78b806f898a3e0a031c06d0c561d94399806300de077c2a8855f13e23cbc12589ea80df01bc007806d110e23f44e6406f80da098c315875f0466188c037852503be16542a8855f1a72129c13e8ccb0432083c5f38ce1007a06bc0e786a91b4a07f43be860b0cad01be3a0872f0c9a3e4a031c2990ab6018c2b1805e80c7156c7c9850700c61072036c06f001e01b40ac8a9d11fa2572036c9ab00d906de1928ade80db01bc03640638386154c031406f80de361413181b700de0a142a8860f0c4a1d9432c875f0dae073415682d71302308c46442d7854a35bc70b84350a6a22d2156c8fb18462a620e6c9871ade2a7c70b843503990a1630781b70c4a1d94399875f0dae01bc0ef85510abe1de4307898704962602131c00f144207de50588fd0e6906de2ad806f80de098c0db828503ee104457a41f78c1e18943af86d703ed098e0378b5d04c50a16037823c84c701bc0db860f0c4a1d7c36b823d03ed01be0378263082e0a1457a878f15dd0a161428262850f188c2b3426380de34cc3af86d7036e07de4bf8e1711590716699875d0c1e0712031c56300c507161528432836f2a4c11e806f1525053e4a38f4a821f3edc0874121940223747db8934821f012c74885070c1e0a946b781c71f7a38ac19480f70032193c3608425095a106c7468263043d01be30785a280c70a642c88d38801f018c00789ee80c7003c560800f00c6188c2af84a31e7a22e2031c00f00c608f4578406380c6105c007806f153a043c55c8a4b02422aca087c00f00c6105c0378a9d021e21ac45788a702430d042d3410f80de188c251890a80df003c560800f1172049c0378c6c820f100c27d406f8c4612842cb80a70702407a031c00f1306018c0378107136621244e1810b0c1a10646ed8d7f06f6164c151833d02da367c7f04107801e260c03780630c1e0a94312875f0eca1d743b486d710b6196436f871f0de238ac083855b0aa2043c70b886b0f02222c45788b7104a0d6c14086851a623fcc22684c5030e0f2c1f88da0821f188c251887b1e7a29ca083c55f00c501be007806f13dd031632881ce80c7003c4c18063020e260c30786250ebe1b5c11e8a8d1c2e229a031c00f1306018c03789b31092042c4de406f801e01b6315875f0dae231a031c00f1306158c2a98ed50c4a1d7c38d80631366268442489c313c6042c20c8341087d018e2b185530b220a640078983054a3c1c0e18d38801f018c6c2800e80c7043c007c00f00c606dc31587650cb201b42a8855b1daa03140fb8287055a01bc497884b02423f42037c62b0eca1ccc03789ea8243106431587670d2a1d7438f87650e661d7c38d892f10961ea44f488d9021614241ae8a3306b607140e4814f087e1694608833f02410ab64cf88cb1846268a0fbc5511daa156c292862b0eca1ccc0ef859503ee271412589c083ef18ac3b287331daa07dc31184a3199608cc69c8219041e2f9c670803d035e073c3548da503fa196c28485a5146507de524899e818b266c4d489b108e226d2036c1b70c561da4378875f0e5e003c03180c5033e07dc2d88f4d12fa1e9c4df87a511aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18d46ca8ee7069a0ee47d0839d02b10d362b38d951dce19144b28d5903b6056431a839d0b6a0efc04e85ae865f383c3038e4a865b2fbc1b48bf085a3152410d412182420b42163c2c7179d05ee4b4817b0f062eba16fc35306620ef216ec5b110d90b4668a84f517cd0b1e66d837119bd0b06814857c855718fc1904239997e304c11c8cd2847f08640d541cd8a562afc54d846714c5030606081cc83ef164c1a58ebc83eb188c20b856683d321fc26288a083b3314419881d906a507365eb8bd306d22f52060c0c106ea0dc467340c1818233b20cfcb9514cd05ee1ba836d18f1044e7ce81130f322f920a6cd231a3615b4679412182422f941b78be082430dcc196411b835e2aec78d41139f320da45ef40f78c3e124422d406f8e32189a031c7cd09f500c639787411e96403c20d4019959e130c549400f801e00644f7400f80621544031806f001e006408984e702663cbc313875f0eca1da436286590de2046a031c0310aa201bc00780f71dae045c0888d95003212440908113006204cc03141218abe00c2031ca89014e08cc79786270ebe1d047bb834b006e075c12885f7043a086403188ed08fe269a07bc0310032003c07b81131392189c3b486f10eca19643af86c500de003c27380190266046e4cc89f111b63acc1418ff31a621a14189859f0b3a03840c287ab1b41044e2ad803081ef029c76b8179020a044408b8d95151226e426180f702da26ea07bc46908323e7c1bd4031801e01bc07b80310922386a018c01913ce00c407bc0f70032279a07bc01900de01542cb80a71dae04144dc842506820cf480f89a68063003c01885070f1234fa037c06f0032188c089887301ee153c2ac89d710421e3c3f78283119a1314469411380de00640078159056604cc2ad80a711463a1c08981eb03ae05ec01b41138ab6208431587690de21d9432c85f700da09f41a68c3d0b8a26741f483f10b3e0fb44c887a30f420c541898109830a3682037c01913be003c00c806f1f26141c3c4841c80df006408481131f2624ac0cf806f0a35044e08480190399042600c800f02120acc16e89ac821318ac3af87410e5e3e4c2838963083903de4c8847b131900c620b8ed48033003c0188ed10032260c152860f1afa04147bc86c680630424018801913060a943078d7d020a3de402a8ac880630064307800f0e6e10f476b4019801e046c76880190242003c018811301ee04cc16e84e7029a25b42618911047e25ba0a6c4e7153e256c11f88fa824300c40ac411b801e406407b80310226046c261800f026600640ac84e705ba01544848967047e2b2a08dc00f026603dc089803102b2139c02a88f112a208fc54740318236003c018800f00320b7430786270ebe1b5c3bc8ee08237003c39b860f0c4e1d7c36b877906ba25fa089c55b001e00641638019001e183c313875f0dae0aac3bc835d0e6e250207bc113029a03da089c0f70032003c08c81130922055a089c00f01ee183c313875f0e5e1e446f740319e6e048408d811311ae0d2c018412183d2165c16881210bfa3602090c1e91e6e0b4456285fd172103de07b860f0c4e1d7c50586d7127e35bc21c84351f7a15444a640f781ee24fc4708eff145103de00c81f70c460b0407b86471ed903de07b80a70c1e282c5148eeb1faa16c419e8d9c81ef003c30781330c4e1d7c3a080f712ea230c0fa40f7926a0a9430786270eba1b7c715875f0dae24d450089ff1afa3ecc07b812085bb109c39c42c18582006400782c785560562160c55b0032003c30782ab0c4e1d7c6f787410e5e188c0fa8f4b080a11e2155c4911ea90a162c8808d01123dcc12741c59a7e070c7ea833d0c4e0ca43af414b952611a455b410f81c20fca00cc01902134064007410790260a1401b40198032213430781070c4e1d7c36b8d6f020a0064087800f0266052c3bc81c509ce3dfc21c8108838b188c2af8a448213042411f86c8821329d42398a3c80330714273810f0c1e041c31387690de21d9432c800f026600642ad855f0212261c464879b0f3a25243428ff3050634c447f859f0626038416f4109821e00642ad8551130e1e3c4c04019838a003c08784e70a4a183c08386270ebe1b5c09982a51ade052c1558109086a130c7de85350a1a143c2a8860f0c4e1d7c36b8d6f020a370c023875d0dbe0a94715880900321ab40e7823f1ef22b42155c14b001e071430786270ebe1b5c6b781051efe043c27385510c1e041c313875f0dae1de43b28659001e04cc15582c1047e23ca155c6270eca19641558a94847f183c313875d0dbe0a9471587690de21d9432c875f0d8a3acc3428ff3050634c4070859f0b3a0b7c32b41c58296043c0e2815912ee1e3c2a889728297156c087c00f021e052c42641c792be252c237894e8297183c313875f0dae04cc2088d6f058e04147bf8ec91471043e087814b12fd04a614c805e821f003c0e3860f020e189c3af86d71ade04147bf8133021e0a9427387650cb21b1416e85b10ef204a426184351f7a3de40be8acb047e2422094c60f0c4e1d7436f8e2b0ed21bc43b286590f8629bc4788a8f02521a147f98d3111fe03842cf8da085bb003c30786270ebe1b5c6b781050266043c1528a93098610d429a8f790aa62b1a0e3c14b1282071630786270ebe1b5c3bc8158821f183c69e8f710096) (q (ReplayFast.packedGroup 6 0x103c2418489129d0fc61cf8fa7188a05b4555875082cf16241cf8fa702ce16bc2c04167873e059c25e42af855e2e4a15dc89f0a4a0aec231864308060f962d8847f063f256c77f88fa857708f418f86450b1235041f2862b0ebe14a475282bb103d0f9632285891a820c7c75282bb1dc10c7e7e784090b1e365414e8773063e1f1c04e820486eb0dd44bc43bb8776204a063c0c7019a066427e846109450eee11783e4859b183c1668cf08063166401842cd9dfe236a0d2c39f206a1ddc2fd82cc818f1614063827303490dd677f891686bb20b4472434d8932056a091c6d512863bfc4b8402d805a048a009c2d900250ce61c18dd2865b03846a342dd9b2a10020f4c63503d10b363c282bb8dde3112009c26500250ac60c0869c855f0db45c642ab8c1e26e2114c58b045230147c585af058108fe7698ae083ff17d415d8a88838307fc0e041f786fa0e0427c41e592d6255a0f0c1af15760fba05ac0b52005076e28c854c806717ec2bd40198032218c01941d382a20b4200cc01900660abc30c8f6b1cd5006e1a98a42803300643038eb7056200cc5418e071cd6074c0f0801b057232ec0f381e4823f06ec1de401b806635d454182b11d6e181c00d8aff0b1e395c77381590b6a0e742d585d1077a05cc04e811e803700cc73581e103a6381c54182b11d6e006400d86071d9e32ec77381db03cb01546c982aa83b716246f681e70b6a0e740fb86470b020f8c1ee84a309f500664d58d850031045601e9006803300642a9803303b6187c00c858f055e181c6ba81151b2a11942b18f110bb23d6452341db8032188c0ed84631eaa158c52241db8032188c80c81e509463d540ed8033055e0b340e185d509ae0cb20f2c5630031076e00c8eb70c0e395c77385cb0b690696647857c823f388c179411d85ba1f1207fc0370746104a00cc033055e187401980192032152c08e82af0c0e35d408a82cd03a6069407f889b150a1dfc773811f14a103fe019801920320abc16681c301fd06960e1861f0c46118c5048f1318de0ce473981e5090a227411f81db0e5e3fb41f38f00823b006401982af0c0e3adc6ac81d303c240642a581a50a3e3b9a00cc033055e187401982af059a074c0e18d75023a045400d86071d6e3ac41a6823d1b2600621a6c62303ce0c0c15c84d70c4a1d7c3b28659069a409c75086e10fce16d21a6c72f0a5a0cf46f6839d0b12191c1dc83fd0b010cb63128d3d0ebe1cbc7698af885c30f8c2c042dd8bf62182165c7f306ea3192150ce7f073e16020fbc3050c8e37b20f1c0a7069236720dfc2f11f160c320aec0ef1bc63eec150406380a601fa019c2e115fe0b8430380331d6e0ac46ac89dd1dce3b34031856502ba18847ab8d8d037e35840b981f6837f3adc77382e1060a018a0aecd5905c2018c75b8ee7023f12340ae406380660ac46ac81d305c2078c766860700c6364c2b3863d0f6a0062031c2e10c0e018c31e8dec80c735640f185670067006c0df8555056235647668ecf03a600cc0078d93065900ce75b8ee70b6a006c0df82e10aaa35641588ecd1d9e15444ee8eb71dce0c0c08f81c30b320c1425182cb18aa00cc7be8062859722ec455887f104e217c16582dc865b155c10b84a318aa225a182c3490b120e747ca411f837e27241588ecf1ab2070c2a885550036155c10b84a3023e31544408a4d11590b8675b82b11dce3b340ac82e10b690c0e0b6842d074612fa17ac0cb1f090b86170856105623b340ac89dd1d6e006c303855505a60bd41798c7b02e60f747a28e4a85eb38bc13d8f8485c30ac4766801b0c0e0b842e5832c85c3191c72542d3816e02e42dd426f84de0a820aec40302b90b3e54f8db915390b2e14188848413287c27d415d8692076a00dc15d003507de20183ba8037277400d8d5906020c6410482e083b7085c1c741a58b060ae207fc6d91b8d006e6ac8d9503a6006c0fb81a5059603fc1a6802b0c0e0c642b283030c4236347ab902f080e0ee207fcd5903b636540e9801b03c203fc0ac82cf07462562167cd5903b636540e9801b02b207dc01582cf08b237442da42cf82b2147c1c0839d06750ab62cd8aee85572b342618a90847f226c769889c83ef05941828c3483db2ba456d84c9158506962ab802a8187243447b40519e5e189a015c02b047e030a019c05100fe013c169402b818600ac10b889480573654773802300663a7c061802b1eba01fc05b829b06420c6431a8d5902f2076c0ac81bf05da079c16040c381863a9432286071b3207a406181ab1d4a09b40158d950b7a033426981bb1745030e6ca80c303da078c0fb40c3834a030c167811d022a0d346ca802b0556181c2b382f51dcd030e06185f90bfe0d3401582ab05590d3610a8d58865f31ac68182d919bd0cb63d9815883b30764196836d06ea34b20eccd2b17da0dc46944119903623e42408826805700ac08c82190555046601581191c1e06ac109889509450466015849d065e046408a811d1efa3d7403f829b064218d41e083bd03b23562197c02b02fa07d60ab8f5c83d306646db402b8056030c24f815d911a3562015c15d005628d20aec32f1d3e383c0ae85370696228c792415d82ba383c1978e9f0ace36547738c5503d20ccc30385b50562121a0f4c1f503d10cbe197859303c63af20aec11902b90cbe74f832f0c8a) (ReplayFast.packedGroup 6 0x6720b3c2d304dd05565e28c071926329c14f8cac805b00b401b405b80b607ba083c615122d031e15b81c08187175c1de402f814a0d3c6ce401d8432085c2fb401b803a00bc00d407b8b2e074462886ff03b9018606182bb001e018403d80c70b9a3e9c2f78e36818f0064030807b08120d22059c589073a296a03dc2bb00320554311800f00c202cc2b1852500f619042c485531d5e17cc2f78b7f0e8e06fc103822f018e008c7b485b5073a07bc2e78a970672086a063c589018e028c08340c78b123abc32085ef0be238cc78c83530776360c17a80c682ab02cc03082bb001e149432084ff057e3c642c48eaf083a10140f285f30bde101c04e81c6816702cc00c84010576188c0598155094e2dfc030800f0a4a37b42e585b502ce06761a9805d0e8902ce0598155123902ce0ce81550166018415d800f0b121494202816706a600bc2da839d0852172c1de8ec51c6602742f98457038f287c647419d80c202cc0e3821704222dfc0ce85cb0f69071e03082bb001e0554059813300321494202816706a600d42da830303de172c26d8ec5173a2d5c5cd8b470f762c6a0b3c01902cd02ce0aa8d95080a018415d800f0c46127400c85890a4a059c1a985b5073a10a42e583bd1c661ed404e85f3191e287c05941678576003c6b1834882ab158c030412380323e840538ed7083605e2030c2bb001e018405382a080f7206c77f835c80c3055400c80610a4a01ec09182bb001e3aec441831e82ab018403d852502aa100c2d8847f00320c7a0aac07b003214941f2806100f6118c20282bb001e0c146ca84fb00fa05540f385890aae071c1cc82ec82ab04440aa4103844e094203dc07b0187029c15d82a1001d01ee15d86230032074c5bf800f00c2040c0b38589059a18a43b2865900f6137c0ed8c45018501ee15d800f020614940e981e500f631b20f2c589077a0f043db817c80f7006403d81d31942018429281030b620b342738f5d1cca2f9c19e8e0d1df1074e15d80190a4a040c2d88623001e018403d816709460b3431487650cb23aec06181d303b714642c48e5307ce170c2cc8fe51dca0eac116817902ca06ea0e9c5891ca60064083809d01463d74089904b06a605dc2da81650b5d059e2928566820f354c1e041038aae040c030840306ce139c27d8d1f194203846368d1503060f1c1f987150d4a068c0d38ed9042e084410c819d1c8a1f22081c62300c2123431081070576003c791830500f600642c481670c66074c05183bb10020bd4300810305d9074e80f817d069e24520b3c06108060aec00784e70b12059c31c416b8b120ef42bd8e61013a271a0b3c36716fa2d045bc8b3501c20f1c0c183f30e2a1a940d1813b071a2c42083c0610576003c7918403060a162428185fd0a4218ac3af872f0a4e0cf480f83b9014615e401b816905ed01ee03082bb001e14940b5807b073e3c8c181810707fa102c0e985191fca059c26885ae83a714941434107873e16243ba407b80f60aec00780190a4a05ac2d881e5018618ac3b2865907ce170c2cc8fe5075618ac3af872f02fa041418f834106f61794293407b820e0064292816b0576003c03081e501860b3428c85891ca613ec77e840503a6135403d85b51dca0d4c6c1822d019901ee2c48e530b3216bc776809d00f6405a0e9c061020e079415d800f0b1213ec77e8019059a13940cb8177020a082415182e0820f0aec007806103ca0064061862b0eca196428c810707ce0ff420584f70b8616647f28ee507561624719817903b60594138410782d6079415d800f0a3216247298107080a0aec00c8525001e0b3428c85891ca60cf41a98ef90b6a0e740e183bd013a09ac2d7816503a605da083c4050a4a16c415d800f0b120ee46c18399073a044c10b821102a205dc0b282e5020d079629286230ace05ae03082bb001e100c73c8f23080a07942c4839f099e13441de809d019a315c2fd81e702d63aa20f2c557047d030e0618eff03c908fe030862b0ebe1cbc20282bb001e3c8c2018e7900fa1264182823f09a60acc176c1e7080e38bc1dd42e19afa3f0c18f42b382223ab211fc589071e0cf42938503038e0e641d6871d09c9071e170857a80c3006403082bb06ea029c311800f047e0e7c5738903038e0df419d423f85660dd4176823e8567018415d83750c460acc19dc4a716fe191c52942b38aae0dd415981c308450ace1b380a7046610448298ccb183a2f9c0218de480c30fc403081c78576188c00782ed0c4e08fc0e3839f1e2639fc26c8e7d0dce35440b585f70f9e0cec0ee42a1988208547a7423f8c4e0acc3cf8fe2838f1d7c36b81c70ef226b2030c3f1123a01f42ab82bb059a0d24209875f0dae1094007839f0dce05ac37a8ef7123a08fc15081c300c2079a212c1c7135a3edc47743f182660aec311864706ea08cc0538a5316fe2c843a484251621045e75585fb07e1018608b8060884b054476b44238db2146c4b94421880a10742034349920e3bfc7f142bb80320aea19dc39d0692147c19d441d82d204440bb42a18b120a8220dc0fb1475105e0708de0882718ac31382ed8c1e277a15dc2bb014e05e420982ed052a3cfa209c40f057510461c083871f41103e14a831885770aec1bac375098a0c7a206c03d1b91101e2da8ee5045e00da202c1170e891006311847d1dfe))) (q (q (ReplayFast.packedGroup 6 0x67672e86610cda03b45e780e9182600e40c4c0cf0129054e0b98152820f041c6c482330315041e0c481068317045c0ac41899b7636220bdcfa1033a240a081c17b03163b5c73880fb0116181408181d706962eb41778f5682073b5c73880fb0206022c6dd83d9151206220c5c17b1ce2022c76b80fb0bea2e440ef8189a07a0d2c1128036820706242898b911c86075c081803683130d2c0e8417f844a08bc02a417b83be0942094c55b0ac604a20b8c223049d03fe0b880fe82ab0c0420741218b6609e410382c081bb0f6c70840c182a228ea054c60b1e2a3ee2009c291053a03041b380dd002608643fa40138432004c18080c1053a0a4414d836701ba083c16381211de6044c0098317033204cc1878d95134a1f1c0a983c302aa3d8c1338e2920ae01741db825f02f2020406982eb1b1a18b422a8621093a14ec27380a91b421a940c18a771755004e14e829101820d9c06e8133061e05ec1e183e30026019406c817f030a06846e4869f00061cac134815482ff004c14e829101820d9c06e82a11a05004e5ee817b061e004c1f1818901c204cc0c28d8f0d3e3bcc5f58be302fe3a220c4c29d052203041b380dd17c905fe1338269041e2f420bdc29d05220a6c060836701ba0c747528a37032e056c31f849d088204cc135869b1e5505566918beb06e2346206ec3db01ba3a9469340c185360a4414e80c101ba3a946a6807d0a2903760cc83750f81030606e80c104322f0a06ec0c101ba08645f041499672081206ec0dd01820a4414e814902aa058610c8beb0a7a083c5e74155853a0a4406e8149018204cc1878e970e021c0c3528d9102c205546c7416197ca348c106821319be3d846644155830608645d5414988be14ec74b86fd0e160f341958da3022315a41ca40dd8182004c73640c1822201c400981530182036406880dd03b232e4606808902e6269464383e3196a32f419581490dfa1a640b041499fb6083c64a40c180e2054c099829b00f2198433680c10292055404581730f8e05ec7338c090c92083c6014155829204cc03c86610cda197c0bf818b031205520c5ce671801062634b816082ff0524060813300f219a438b865f0d2e0444009829b011226943e383c302fe32e46428c5b07e60624701417f852a0c5c09980790cbe1bcc37d829d193a32941958e97072a15a42cd8a670a3a05620a4c13300f21994352830f03421c940c08c4d026601e433286a5061e1c9406086610cda01c40a9829b011605cc3e38e6717fe2ff4324820f17f1030609980790cca1a94330866d00e2054c088829b05220c3c7528a3707c603040c5817302921c940c28e6717f505260a4818f02ab399c5fb414980e2083c0aa40c18522044414d8ea5146e0f8c1e1813300f2199435286610cda197c37986fb00e2054c0328013061e0684060817302f605246548ca71d120cac74b85a5072905ee7338c0e829301941348da71d12302a060c133061e0a44088829b1d4a28dc1f180130182083c1044111802604cc18780c902fe06640cb811100f2199435281a119320c3c03c86650d4a068432f86fb0cc60194148829d0292316c4038c5d18b23f7c74b8fd318bd052618780790cca1a940d0865f0d2e058464040c18182044606c80dd193d030603c86650cc61a940d08c9904ca171c62d82ed18b1004e099829d061e023c1ef89a502fe06640cb8ea517b605e40bb903b075a0eac088801300e2056c10a820f060e03040bd84930aae136c22f839b006e06b40a48209051a171c661840d19310a3606c831b01ba1a3c64342098412036406e8c948413019403c86650cc61a940d08c93192a31fc1048c968293076403c86650d4a05240d08c5283b3036406e8c5c829331c46308c690292319a0bdc0c1093a11040ec817b18d6318c63480dd04ca19ea0bdc17b19b632443a58cde83b3330c01e835c82f70b644d340c180e20b2c060817b1d1e0762009c219061e023c1ef89a502fe06640cb8ea502f20eac1078133073a0ee45d5828d17662eec5db8d8f00261a8a146c28d1b1e2f147df8bc087732f5c5f88bb11f7e2ef21cec08f07be26941878199032e05e41d5820f02662f9410a8bcb178e2ea45da8417177d0a3635086990d461a3407c828d02c611041c7c4a909b50dd604580bf0fa50d766808cff036e340a1a4c3010632083c5d2433b86920cea1a7c1990fb50d261a8858707b10cee2c98a891b02204a19cc5290dc907ae313860b14c1075e0f581d7006d0c6e06e80d919550c1629e83d51ec90bb60358087079a36fa172c2590cb5089e113817c85c3117422c84271c9d0b7e15d800e837306e400c81ee859b045c0b5c589073e3aac6228aab0be217ec26f816a80631024320858f0062177a15fc1cb1cbd0ace3228e9c85430dc4680429f894a28ba14bc3c50eb50a1e6d586fb08960f4c7c7880e84e300fc03a8a8701b23252137c43109c909ae5dc8c8d06e2322a12fcc1717420dc460d423f87ae0f5468b422990de22d41ad8890844f148c72c420981063f7a0f2ce0d166906ce1d084b880d301a40d9825f1b9d07761ff83bc83b716440538409080a0b7c65740a1813e03c204dc2b71d2a3a9c18480a104520a5c04d40a18a3e05a40f381dd01423d3a0e9c2b706020c6a0e8c39d1759071e053890309f612dc0bc41bf91d2072c4a4419d8662) (ReplayFast.packedGroup 6 0x60c0388d3b00ca000c0748cdf019e336c1e3825f01ce335405c86631f52334c0de80c1010e020c66e8c89020231ca060c00300e2324466d825f01ce33540328c63030603a466f83c7019e34ec05c86631f52334c06082e919ad03060388c9119b6097c0738cd501d2337c1e38d3b00ca27b432f80c0822b337404389ec81fb000c2fe85f90bfe2d6c11b80fc8013045466d800919b20394609804501d2337c2208dad0dfa19b411741158882002466c80e919be2f3c66d803f036d00260748cdf00120f1c66d40fd9d0a334a060cbcf017308346f94009888203a466f80c119c2318c00480b919b6083406780eb070633546488183002209740ce40b9800634ec05c8c908183118c3968002817304d4616800d803203f40604009979e32441338cda800703a466f8189182606e466c8003078a0892001c1d919c200245e78c9101d2337c277820d019e000c71f8fd6800700140018441192200245e781d919c208340678c63030604fa001c1d919c200245e78189182632440a380e919be13bc0738cd500ca08340678cdb078e0034672825d0b82320c7d5870f000600ec3958c2d030205cc644400d83b233840048bcf1922051c1068df301d2337c66d83c70312304c0dc8cd900b207646708009179e32440a384ef01ce335408a80cf16b6199433486a50e2e1efc2df800d1fde335a006c0b901621f347178ee3090e12d400641b983b233840048bcf0312304c6488147037204520c4c18919210a361e28cdc831300245e7803903b233841068fd70cc219b40c4426b827a318a004ccdb01d2337c1e38c9103b233841068d250e261c446de866d045e00241af844718c508be07281891825076608a8cdb045e304c135828d19b203a466f80eb19aa08341488ce51b8a1c4433681d8852301ac0748cdf078e0a6c66b820d019e0a4461387cd09ce11041f98d491b590a6e64880eb19aa02044f6866b03b10a460748cdf078e01ac10684a90536322425b8cdd1c261104148429b808a32440758cd50d5e096c0a48cd6851b09ac1c180eb19aa08bc60980e919be336c106828d197e377433a87171b8a06760ce8ce4851b09ac1178c1319b604545ad828d052303a466f83c7041a033c54087cd09ce12a41f987110d321c2c33681891b66001466e84b71912312c0b1428d8706014c22a84530c0214cc723426b845e304c5e7820d019e33ec01c82e684bf304c5e780e919be0f1c10680cf04be1c4c1f980e909da337a117c20d01ca2f3c6488d3b1be603a466f8cdb078e0834067865f0cd21c5c11783f484cf11043a58c62845f1bec08a80e51a7606e466c8c9101ce33545e780e919be336c1e3806b041a16fc2e08ce50702082466b8e450a763804112c3ad19b9082617c831113da0c643d641b99922039c66a80e5179e03a466f8cdb078e01ac10680cf017202dc01f8e8300ea14ec32f86690cc61bcc38b81b90b7e17046728e450b6e335c2b481851dbe3f14669857719b906e60748cdf0df636b42208c9101ce33541e3806b041a033c5ad8e1f07f2337427386d11912020c0c089ed200a3ea466b8ce50412334a08ac11519c603a466f84eb192104566718cdb022a304c648808100d603a466f83c9041a033c11281b901d2337c1e4820d04ce2f3c0758cd504ae334c11787130e2236f4336826b19ba35e413cc44b18c509ae06780b70aee377465f8e930466025a133c0e919be0f2410680cf2026097e038820d04cd06e667281b919aa03ac5e78c9100d608340748cdf04be09ac3ac871304cf198c133426b81d2337c1e4820d019e1684809820d1b7a0d8c631425f992202040748cdf0792083406782259166382a0dcc08100d603a466f820d04ba17041968c90822b336c0358ce3041a03a466f80e719aa32441128cdd010e0454672825d0b820cb208ac0e5179e03a466f8ce3041a06e408a8cd883730f24668411599ba021c648818701ce33540728bcf00d603a466f820d022a334c12b865304be0cb208ac05919ba03945e780e919be09ac08a82490a6e06e208acbcf022a32fa135c0e919be0f2410680cf0cbe19a437d87171c020fe412fc53b0b7e0b4a112c25f0cd21c5c10680e919be0f24112425f81ca2f3c0748cdf075a097a133cd3b1a15097e8048cd8845f08340748cdf044b033c1f9406780ce318a106c36701d2337c06782c719b603ac072806b078e0da466a8c131922336404081d90cda0674672825d03bf379c0e8c18318c506760758cd500d603a466f83c719220394609808103b219ac4f68cd70cea1c5c37980cf033a338c0e88cdd065636cc1ca84a90ad2309c77184e70b7e353a0e8c0eb19aa32440728c13010227b466b8b5b0662082466981df03a106760758cd501ca304c0748cdf1922076433a8717078e033c275818707ee16fc0ce42098aee0ba419b84871eb5077e0218dcd010203a466f80b904ae088435788b30ad2322467184b7074907666ee81d1842e32fa0cec0e919be0f1c03581d119ba014c0728c13010232440758cd5019e085c65f8043047606743358092833b033c5ad89ed0e56335c12b8cd318560ba42a3819c83a3039460980eb19aa03a466f83c700d6033c05c832b042e32fc0218ddd047619ac32a86f304ae0e5466985691a1906762a88e4681d303a40768c13179e07440ce41d786e6336a0e8c0ed1a75)) (q (ReplayFast.packedGroup 6 0x336c03583cd00ea020c66f813f058e03841b48c1303a2336410c821719aa32fc63180f30182335c59c8ce504ba1704057835b0b510306070801119ba021c06883ed013b1d544f686cc8107338c041800116b60f6c2788fac80eb338c0028c2d0006037404e8bcf0076036403a86610cda03041d980f88183000c0028c2d19c602745e7803b01b201d433487170cbe1a5c66d8cdf027e304c63181830182065c7108c88818302240088cdd079a0cac37d836100d6021c000872b04aa03341f18ce50b420fd204ec0dd013a020c08780c1021e04fc6098cdf03a202740088cdd19b60f340358087025632240cb813d07c633940a1825d0ced04f604480e10022337419583cd00d6021c00084dd019a12a412a86788257057c0028176821f037407ec01119ba0ecc09e8c1281bb020c0088cdd19b60cac1e6810f06c205240b180dd01b2037c66a898502c103760b1801119ba336c1e6832b013a052407e86a10d160014616806b010e000c00081d11bce095463180f3025605cc04480dd1bd2335a0b9c00102c60f6c008808302923cb20b1c01119ba336c1e6832b013a052407e8711021e0d84035808719be038470f81df0b7e14ec12a85a11d8633920a4c01119ba336c1e6800309ce13c466f80e107e61c543528edb18c5043e04e801119ba336c19583cd0dfa36f438980fd09ce13c40878cde81fb1c2c0088cdd071e0e4a04eccdb0022337400280fd1859020e66d801119ba001461683670702027404180fd888235e40b18c62813b0e0466c801119ba000c27384f119be02d41c68bce81070e1c66c801119ba000c66f838d179e2a1c32f86f3071e1d4a008c0111826324409f80fd0139004666d800502ee020c0b983ab19be052466c8369078e324407083af013a023c001800116b6065c06682550c7213cc368844118c6060c00840838756337c64880e10006020a0b9c3ab19be3244070800307be020e6718083030e13ac0d141639aba2aba041ccdb0d3e020c0018ce3050e318a041c149010633620a4c3ad0292304a04ec17319be33840b18c13075a3364002809d185905d637b87131a4905ce0b183ab1825058e6708005185a000c648813f074e336421d8e7518c505261d3813e828f2f3c0a1c21919a904fe66f8005185a000c6488c63030613b416d413d800a30b40018c630306123c16d866b0de613046d98cda822b00146168aaf1e1e1a2a07ec3a7075603f466c8c130cde19c434686a5027a0454644413d800a30b400180f50a8a13041584115800a30b408a8197096e3fa4220812d955e318a08accdb000a30b40018ce3030e09e44aa8c62820300147e48c2c81fb001461683ab01f3123c60940eb81be37ea074c001011a1f1c6718005185a000c1ee8c9119d2037c0c38c89095e068c7458d7681a3000c3b88311182606a41d681150d3d030666f821919aa038c10b8cbf00a6336c1e384e7149e09e467180c101a203a429d855106a60c8c1f98d4906c103a627383c719aa03a42df8e4519ae390466a80e3197e0f1c66981b1046a0fcc12d87111b82087a074c0e307f21c5435280b881a3335466f8ce50b82299c3208a588183335466f83e319ca170412e8a671312190460983b70bbd02e600180b918c502d65438df9052d027663180f31922060c0a140978806041a00ac03f1fad0016001801519b2025c66f8005182632440b98c890302041c27380e103461a9c38b80831e16336a04bc01519b200146098c9102e632240c0810709ce000c5ad8097179e00fc06c81a30d46198c03a83770fbe338204bc005182605cc64481071852338463180f909ce2d6c1d583b519ba137c67184af088a0f3c0c64015800a304c1d98005182632440b98c890302041c273800319be03840d186a30cc600545e782c71be5005666f8cdb078e324408384e700060384000809719c20dbc00a4095875a0a341f94005800a2f3c648809519be0b1c04e4095992200145e780b519b2041c5ad809519c20ec45964095807203445ad83b1012a137c3388ce30d4a32ca00acc6303063b6c22380150d3d001666d80b519b2318c001810709ce03046488edb0d4219b4351868d0306000404b8ce1088e04b4002809481cf339412e8cd4816b02d4060c0d3192102d60838c63008a139c00180b481733b6c64840b59922392476d40158df636ac1af80150259027607080030072398a04bc1510bb9020e1b48cda801b3e3433040039922318c0998135185a000c5e7804f000204f4670838d00fd000e0388d3a8003020c0018ce3192203a466f84eb07920834067808107e61c4438787150cda1a944e580950002010c01c88b3197e2f3c1098cd504fe025a001c00d00060026072817880070034644800319b2002464881d1041a03a40678bcf1a7609c432f86650d2e1a940d184e7016a12a40b180f918c500360018cd901d2337c0068bcf1a76328c041c09d182500360018cd91922074410680e919be033c07580e519aa304c02289f901fa19c433986750d4a1b4c38b8dc519ca052466b831104b6069c14583eb00ce1952001c0031922074410680e919be033c0418bcf01d6039466a8c13010202e4670838319b601ac1e3800d185a05d402080fd012619ac104872b19ae09741028ce4817302e464881d101d2337c71d86a70e2e349466d40b984d63242041cc9118c6) (ReplayFast.packedGroup 6 0x20e2018c2990061027e41486030c7a294a04ac56114cd024e48982be802b0b3400a408d86660d4a045c521018d020e3de808a80bf040c02f407786ce0462026c49b1c1d005e4d38a5d002e1574046835106960adc2ad810314ce013456b80770a2e154410e808314c901de5168dd51fc1013608182b71b26410428b822b139d005e52e855b14ba269c04680930a221574533819f0b6614c404a801704222fac6878ccd01b6012c03b86610d560d1c1928d18802f297400b809f000233341728abb1842022402681fe813f2f345f98bd905ca012c35886ab068e0c945fa401781b6005c6758cc1009601dc33086ab068e0c94677401784b20264667803f002e359204cc03d111e0b9204aca5d0a2217143a7876103d629a2049ca5d0b26156c29c8551042a082c10b819f0b6600045f58cfd1a1e00fc6b28259002f197c3308da50d5607e400b8346811b1574083808d147e130c0b58a54811b390c28982b70c0a0234527861f1d46248c0ea81c10b0e0d444db408d8692156c2588a6709ce110430686270eca1da432c86f10f7a27ec474829f1a620a0c3428ff303e60f2c134808b81c20b5a041c4b314c101b6036806f84963b5a024c91b15e501061a482ba805b0124016806f008101d631c85f305e101be2c7839f023a138c822857f01fe05bc2d68c8f07fe0262020c0410b1e00b4788863b096e395c2f982f6805b163c020839f005a01bc31c8fb1072e17cc7f0822b011a287c1ff858f1a220a4a037c4b70c72181c31d40418b1e18e42f88958805b163c0168041155601247938d1d050a0a640378253049a027c11189c707fe177a037c0410b1e012431c8f271a3a0a14555802d00de088c12481dc80df0a642f982850b1e093c178809f0f8e177c033c409020d01263208106808300b425b8e70805b3ccc0208fa51e6612e42f8842d0092029401640499556163c1de80c302e20ffa020c1a5003218ea01dc58d0c0a3ed2011cf5d044d00562c986050206062c6cc800f056e00464e887f6801b102c6c1400b8c1601bc2a04005806a008c0f7400381b6088401e8da88003324463180010016337c27580e1030e000c3448005185a03cc0058003101e336a000c0010016061c0088cdd000a30b466d800d05da1a3413c812c801b036406f81468003000466d82790015000663180ab04aa004466e80fd19b20c9c0028c2d0092002c1e78187010e000c0798aaf1c721a2c3858015179e0454609803b19aa0034000403b835a004466e8213197e06c46698247022208c2000c00b00223374000825b04ae097466b8cd319ca03a41ee84e709d210541c48ce0802b356c3328100801b176c2e680e68017004466e800b079a336a005c07519c2002c0eb8bcf001a04fc0418c12801b01d4670800b03ae2f3c002800d016a3362006c07519c2002c1b58cda8017002c672800d19ae061403a8ce119c6004466e8087000a30b40008041179e00ec06c8fd7012a198433282610cda1a944e380150172065c60984ef1912337c0a283b319b101060068cd7015e019c020825b028501060058ce5001a335c03a8ce1030a004466e80870e561a7c6df86f7000636840758e3b09ce335466f898506fe024c66c4015830a00146168003027e2b9407581a10466335418785d28017003466b818500ea33840088cdd010e001461682690016336400a8c130082034c09f808b012a2f3c05ac1571a89025603280948117001461680151826034c0068cd704d2061403a8ce100223374043808b179e01946df813918c5022e1b380050016336403a800100a6055c03f40158016336403a8ce1002a022c0418bce81170de404540959b0e3f5a00ac00b19b2003466b826900ea338466d806b002a022e1d98cde802b004466e808701c213bc04a86808017003466b8269030a01d4670801119ba021c0028c2d000610ec00a8bcf0116002c0988c13016a004466e8327000a30b40248003068a1be4343810c8117004466e808700ea33840068cd7030a09a400a8bcf000a30b404580b51826034c7878de6816b0d9c03a800503e9022e0088cdd010e01d4670800d19ae06141348015179e022c057c0df0285024e0088cdd064e0014616843b00920d12045c01119ba021c0c28269064e0014616843b009236fc37b8344802b01941bb80d91b0e0052006c07519c2004466e8005185a024c66c804908760c9c0458bcf06ee003400a408b800a30b403a8ce10126336421d8ce3000600040578ce516721f1c609808b026203d464440af800a024c6718199000202bc1ed87db016a3c343e040b580223374669856d19b2335410b8cbf04421b0c38683d08127338c0578093179e066400083db0fb6334c0088217043232fc66a80b519ca173413d85b91ef6391205ac1b1002233740028c2d0ada32c41d98c12812701d467081d701b20014616803b19c6066400080af07b61f6c669807519c23f5c330866d0766304c0498e050472085466a40af80ea33840088cdd000a30b40018cdf027e03842778c13015e2f3c01d80b506f23f5c66c8669012b1c5c04a40af80ea338466f8005185a336c0578cd902ea34ba057c385043201d409f8c1319c6337c670808319b6000404487c719ca004466e8cd50b821dec5338dbd0ac235e422087311489020e002836703e901d6671801119ba021c0028c2d0006)))) (q (q (ReplayFast.packedGroup 6 0x413281af03f61ac4336873e821f17bc2f68ad50a99043605585f30c3904262d98b03170502ae30186050156159c3198aa7020d0406588813b168103fe2488cb681fb2bc42cd8af4816b2bac1568aec8157086458885db0ac602965be806d002d0256588808396fa01b61b88b78802f01b400b8f5f020d01b607f80b5002e02542cb88e900da27ec14180ab0a520ce4375874d0d0a0c4c69882690796020a036c597014a005c015806d1bfa260a036c06d002e1554052859314ba37f44d088e715c6297a05ac59314b90296036802b014a29744a489a7054a408c2cb88e8814b157400b406d83a6005e00c8017129100c6052823c802f29a4018801714ba0b7c07a875f0e5e29947a5833d0a0e006428d80b5037d00c600c894914d2005c01885b101ea1d9432c8a5d14ce1d7c36b872f1dfe146c0e1806d11d100c600b8a5d14d201845348017020e03f452e803110de076c47440fd81ea1d7c00c858514ba041c294869308120e7c1818774802f03f416a8525002d03fe00c894881fb156c07e8a6701fe29a408389a709ce0a0c30786271dda31d43b483cb0de21a147fc82fb010503fe4748a690032269c1a1894881fb041c15989fa805305f40bb8f79012205a474c8243043a070c014833a81f30af477d40f78a7a0002009c0130641014607a80508023062c0b5801081eb18ac07a84a50c4e18343058557157903d6313860b0c5603dc07a8ae081ef18ac231861a81eb189c305862b1b8e2a6407b80e189860202068c1850796038417f86e301a102762f786051e7100ee01d809c81d700ec18240e980763e8a073c03b13d9037601d88b281a700ec6f540d1807619fa060c03b0ed5017e01d87628063030401881cb00be23a2018c0310aa600644a284090b4e3ad434940318aa6030400c81eb0ebe06fc0188a64818300644a48133148221c40858f86810f13c4083408583962b72040c08515b602042b28a56810b02140408a57010e157c5674087810e3bfc4884087810e040c5674087810e055415d408181822b6c06980c115b615540608adb01a2274c04081d314310346569801912de0a9404380c115b6034424a8aa91b2e29fa060c0c115b2037450c855b01d1030606e8a190182154407440c195a6030431587690de21d9432c80dd1432034409987ed01ce244408180e981022b3a073c03b05063ff46988685050207cc07083e9021103761a482bb01ce2b3a068c03b01a22b6c00c889912de030453f810b01ba286404084c5159e3b042f0855b02063b2c3148d7f15b224443b285e70bd20aa40e482830aa21ccc1bd8c7503e62b4c19f83690d6e150a06ec01912de226408580d115b60304315875f0dae3f1c00c896f0c8a24a46b789d281a3006444c896f01a22aa453f841901ba28642aa8ad301d22ab415281d313a503a6308835b01821c8422881270692274a06ec08101a7157456740d198ee041a060c0c1159e411c2ae8ada8183118c06080879432020604080870ac22b6a043c0190102041c4b78eff0252244202fc29900bd020600c808115b62b644b7803b0a36070c77f89110fda041c7fa8d6b0bee189c13e876918ea195c77686f107ce09a41e5831501c2061409181331b41021600c896e8103180c083863d0f6901061db8179083605f201dc0d100761d7c313860b101218ac3ec847f0aae1ef201dc7d9098600ec3f88041010e02041cf80a7183100ee06e86c50102021440280d3100a1b1401d8081010a03a41208e9900321e54016898681d3130c3c682cd0081037606880f5010200ec36280851d32156c40840d38f16090406940418082034401d830f001e203474887430ec2189c31580a5020e1f6426184831ad603dc3c34041901a034402087430ec2189c31588050c162024068854f0f7a11fc3ec404181ba010440440dd810e02142848574807703a406887b1057600ec068805100831544402403b8f6203ac01d8041005a034406e89d9057503763f284c30f85010606880410ffd00ee3af87410076037440582b30fa2130c08b87ea81bb021c04285750a120372075c7b101d2034415d875f01d620143a0808520220372075c0d1057603ac3fd87cb09861fa400a80d081eb1e2c26180150f1903ae06882bb01d60b3407387e481d7130c2c487c30c0a366408340e986921ec2073c2b3020d03762a8880881a700643c940d1902a041c31e8603205a1ed440240c7894e12145bf407f8b1e375a004c00900fd030e67b8d0106223272060ce0f020d02e6132818f05b21acc6fb40a58a9602e454e8463020e029405c8f5514f21834313875f0e821294201891f001e311c0e380c3109a241477f814a817311fc2348a4f0abe052c231810708d211fc52784030c86003c5608439086e1b7405c854a814b0294060841f0abe2a8c2348a7a81830294252810708c63d5426180c11ae2189a060c0c10986041c3af87410296030e82a854f07222a641678f408183130c3118a8d0abe0732052c1070c460b7c05281cd0d96311c4c18eff0182130c47a8597014e100c1d48e7881832a942348a7c814b041c0528437098635ac7ea40a58a0e029453c860d038902d60e18328814b029400c80b4814b0b7c23b860d0c4e1d7c3978905014a3bfc05ccc47109902d64a58eff11d502be78b8982815714a4375874d209d029678b80190396) (q (ReplayFast.packedGroup 6 0x3c7459080ef0d720eac192836b0e0a2dec5bf83cd09e203241b2400588122de40368003000a0e3400b8b6716fa038c2df84e70c0a18dc03583c706d22ddc02983531c6a2d0419883f7077a1c3c59c80e716e900165be8b7f16f20dbc0024003800e158c00140079622005c00d80d5002e009c003800300da180c0058b6b171213c406d85cd093a129c5c78441026609741ea8b3714da2cf4003802d02a62c92016c63701221c241df401b96f2181431b801b00ca005c001806d0c660dc4016840900fe2d1401f8f21172e00d419183cd00762d54021813b167500ee01a8b4500da2dbc00380030b7e18143038e15014200ec3e38b8680872d140368b6f0586019400380030b7e37c401d865f0cce2e1c37986d30f8e09ec1ca8797014215a41188b62807f2d140368b6f000e181419883ad00ba3f340788b2f16aa1f1c0a08683170d00b6016801706e22df2016c00707b6000c2f9802d143e1382013cf03055d001e0018067000e000c2b1801706ae00fc79486330c06009a01fc3570006158c00386330c062c6c013c4ff0939002e5c48b8b06e22c52003c463009100162b180168007009c32f80050006002c0218b11000e005c2ab8b7d0b822e0c000825900ca2d0406e8b811c8a2dd43748b34804f00140218b1100da005c5be82c300f240240138b76800f01b40028b110586010c00b800b000618143018607130e086c0e185570002096401f813300f2001c32f8f751b4a014201fc6070c062d044c3803f022222fc6e1884a807f181c4c382d50132181401f851b15e900fe3018b04800f181c4c3825900f2199c36982890cbe36943028007007e00f478d8d9b1f661b6c39482bf15e90146119805115e62bf402b8505035a02146cd40519b8607e40288d7b0369012660a810680872c440028082801701b45b34003800a2df4105806d000a2c4416180430c0a180c2b383670016081c5b38b4b16c2017c0018b83007315a42d9400b8c0a180c2b3836703e201b41008b67169639bc33487170072002c11a8b61020e139c6418b831c820f0c1f9400b9cde19a438b86610ca2197c37d803d00da2d9c03a803d00da2d9c2f786370b822e0c81483e116f62de4700800b0152142c0e740398c0a180c2b38367169639bc33487170cbe1bcc37d803d00da2d9c10085ef0c6618dc0388569058200e403a85c1170639041f083e3018e2dec5bc8b811f8a35e45bb844103ee07b201cc6050c06181c119834900720a0c02440398c0a180c3038039144d01d66fa80ad07e9015e30286370c0e385402b83c080e3180c084404396220014021405f807a181c2e0898704ba18146fa8d65039619a45478717098a320a021c557014900160838403008600143028603002e017c2b3853b00e22c6c6128b0b00da2c3c30286370766006c58381071bba0ff4205866f1e0a372c0668f1d04ee2c32038c00500be005c03a807716fd017e038805f098e2c44002806d16962d045b38b83007a03640c3825d047e025406940718086001403683dd05a238ba02fc04300e2017c021800500da181430180b7019609ec1398277082a13c42b38b5916e22d7c5cf8b650a76046c39e8b290ada0eac5cc4071800a01b47a3821a80bf01b46d78b8103320c32021cb1100860e1c04b804300e200140368017015604cc168805f01ab0db45bc405f80da017c5b680d51711017e03680ff16d22cfc5b98b3307aa09a402f40ff80ca37c432f80d5170a2d0c5c783d501cd03561d98df10cc219b401e8ddd164639dc58e40ab8c06129c25184f106ad025e0218005169a0e1c00b8b5106da2d3c1d383b316a62c7c1e68b3100da2d2412d86050c0e063c09b8da7024a2caa021c0710aae001400b807516fe005c002806d00ee2c3c5898b1704b601ac1b58b15074e0ecc58c8b07079a010c06a823b0caa06145844077802e01b4301863706ee0dcc5c48b6d0766094c593823b0e9204cc03b407596162d441b98b5680e3181430180970acd00e60e5893c800b082c0388b77162201940368b6701b61814303800104b20df47e68b79074e03bc0028b7b007208cc1e687490caa2d040cd876c80e32c44038820b000201b45b380db170618142f785ed0c06377c5bc83670c9101c6036820b16ce2c440008b7901b600fc1b680171aca155c1c3865f16fe1bec2218b811c8a2dd40388c2b16c2362c16c8b3480e32dfc588806d16ce036c5bd8a05088e2cd2036c0ab16f201d400b837116fa01d400b836d00e201b404a874901df2ddc1d98b2080db08cc03680ef01fe01d431985db1ec6174c1ee82e3063901b65be821900ea01b400b40ff80ea181431b801a80eb01d403e834d020d03265c0844b166901d61b386030aae083c10c8215168200045888b4b01b206bc01e8e6f0cbe369403a8095117d01d65888b4100ea09f426b8b350fc237dc32b40c78be206ca055c219162102560808b3480eb083c10c80ab0aae005c03a80bf0192043c04a407580ea031c6ca89a4818f02ac2ab80170432043403a80bb018e03fc4b28094818f02ac2ab8219018e139c10a8b4b162207945a040c78c06031a088c13b1669043614e80758156154c2f9807502ba02ac2ab801704320252036c06d162101d603a810d022206641ab4111851e0c3203ac0ab16ea08cc319863700ea09141238b210432083c5888b4b0a76) (ReplayFast.packedGroup 6 0xbc6178009003215740108ed718d63afc0c18cc905b6383460d8e8117c900c60178dd3005900be00c8d1300d600bc684802d1eba29ac10b82191836084464f8c6b019e332403d8cf9008a00040c182590236005c32a402f9476412c002862d0a5e015a004cc9f1c3a00142b2801900ea30bc02781331cb203ec004402b998e33140368bc88053159400240278aba0012012c00b1039008e5ee8d0500c2340200ec0c300ba1f2200dc555000900562b080048027008c0834011821601da002c01100360012008c635010a162400a40058056001404780b1017602f405f8025009a017c51b4005800a03e40148011004e01fa008c03f0091001604280050bf617f42fa8052800b004400e8005009a01242ff807905e50016008801d010a00140098ff7207600bc17b8031100100be6b480310fb61ff2002c0850bfe0bdc6b08fe102fe1c9c002401d805e010a008c08502b2004401d804d00920f8c0194011810a056401480f902f205dc81d8813100200dc17b8011004e10741a78a8100920074072857900ae115462a4029805200d402440859ce200ac00dc4c30035010e021804d80560132011c023035502065d58c6d00c231a2011c29500461914033801480cb343c0368d188047159400c81ab1d4a008c032407d80da32743838c6880f7306c67c823b199101d66358135193d01be2b782f50829005e1ac801680db0db400b406186e6005a02ec36b002d01561ad8016809b12f40404049897e0202021c397010100fe1cf808080770e84040403587460202018c39b010100be2678080805705b40404029885a0202013c42f010100160028af6803b001445f401b800a2a8200ac00500aa3a7457b401389760202008cfa50101003e07e80b4801b0adc0244005800a040c0074005802200344568011001e0014006810715263dbc08584c3007602047c381c30fee219c12885f7061200c2008c00f0206041c00980f50ebe1b5c00280110592041476b800e8023004c07a875f0dae004400a801b001e021407a875f0dae006c16a800f0466001400686230252159c29d8203000206d40fe86b10ca2073c01e801d17cd006e099800f04660014006836700fa12647bf8ca117ce04146f982c91dea198401e80c4802b003423f80171dba052a009c00f0026041c0179039003500460078103001a2a4a007c10700220054007401191f6003c2ad8a9f0faa164c02f8a0b00220b5407a87650ed219643788ff31a621a147fc826901a100462af8028801f003454981070022004c00782dd123e001400688ad13ce34d455b400f820e36540088013000a0034007803b083a243c2018405004e079c63e8420802300440828042802303d43af86d7000a0b1415184c300220202002c019000a256c00ac4c3002a0202002c00d0009009e2c48d7301660eea00dc40303c6006c03d8fa0803700ac128400d804e018407a875f0dae1cbc006806f003500c615b8e5b0b2e091c018830b007d00c63f18397023d006e0068107025200c401380610a36070c00d80f50eca196412885f7001a165c13e824707820f9c2e48b008063018407a875f0e82141c00680270a36070c397814e8057029c0bc8597080639e40f183bd04c635542bb8c48804f006403080f50ebe1cbc00d80af03861d044c1800d0a0e053a00dc061001a396c74d809a801b041c02a80310056018407a875f0e5e0064292861f006a162472d82b7001a009c1fe801b073201d201ac071056e396c19e852d0a4e070c281808b00ba01b451d80a31a6e30dc7a28026806300c416680190102130c18f402b80c200ac623831e805700ac02a4023802e365402680351d4a06ac0f48023022609b40dd4085800e13dc0bd408388ce005a03fd03b006d01e617b8d69069d01de0e580928007000c15a40758006291a038c0030f6901b600182b880cf000c6f640658006415a02fc0031b310176001842a80af000c3d7405380063c22028c00309bd01260018600807f05bc17940298052004c0838003001e164c6cc402980260b3404084c300921d7c36280190206390c01f8a9f11f6256c4dc8c1f0c1e041c08282b314163bbc14182f9005101261558626807f156c009c061002600fa021cf7901c100fe0078a9300570b3407040138056004c15d803b93ce22b47608a92806b000c0208d9880270aec74f89e715ea183c009402b80560aec4bf402d8226005a009c1070c8a06ac00985eb09fd009e15b8e2305e20bcc11681650199006e1fd8f5080170d0400b40078006294a002c01912fd000e001800700fa002c23180050bda180c2f8855704222e0c5bc845d01ee2222003c01700160014001806d17062d9c12e801b16fa2de41b58007042e16fc5a5898901dd006e00b800b06de2de2005cb7f00160014001806d0c6618dc1c68007010e177a003c005000617b430180068017002c001838b0c0a180c00d8567000a18cc036807f020d006e29d8003042e0014036821116962e0c59a8b8116ce00041eb819101d22d02005c00500da18cc31b85df000617b43018b7f071a001e108809c800b041c005806d16ce001c5be80e3000a000c30286030ace084410b853b00022d2c5bc8259035e0f1c0608b4103062cd2005c007000618cc1c68500800f100c001800500da2d9c3028603002e085c2b38b4b16f2084429d80010236))) (q (q (ReplayFast.packedGroup 5 0xf42d980311dd10016000803b0032408401e80391072001c002805b0056072c4564013807e000401d803d1f3608a4683400d800200f40164009800200f401d8f5d0032089a000c029008e0134000801b002e000401a80330106013a000c0150002011400480130072007c01f80530bf20032000c04500120054000803f006e0b846a6845880030114004802301da005402b8d4d0002007402c83b100a1016667f8cf50622326a02bc053020d008e0ad80010045014e01c84fc8047006c0618c550451000610c820f02b63154011808100020b64427404f80aa3452006c199001901161f38045020d013601f8106808f011c0834013802601ba002c09f000901267af8004808f234400240459cf60012021cfcb000900fe63b8004807b125c002403b8936001201cc63d000900de30b8004806b004c50a40338026282a017c013127d0086009883a803f18c40024017802628aa006c01305ea09ba004c0050aca002410b80050012005c00c862f0aba00b401080071c2900260028561000a0034017855519922f9401e801f035e002464f402f8432005c0178c6b02a230bc0798cc9008e327c0c1801f1a3600340d78cf904b2037c2658d1280132f9468d8d1306560f3400480d900e6197c6d286f307de0e5401c8d22803f344c664800d035e006c00f8cf918d6327c0c180df01d6348c2d98f49185615a46818c4f19e5007e0098d13001208645f2802d075a306c3a48e5d0466197c0b38da507de348a006c00104220014664801700122f94316820f0aaa157467c8df10cbe1984379866d1a2600b400f80211bba306c0448059075a0edc01b808d1a360c8c19a83cd072a003409082070299005e0028555002d00c6007800b059d005e68f8d1300c201745f28d09043233e400b8211042e0eb40008cc91a3600cc01a82e50062340c13d82731a4633cc0a6853d0e7900d66898d1f00c22f9410882171992017468483ad1a3600cc00081af043233e464f80df000231ac197818304f603ac6914033802600cc16a83cd1a3e01845f2821919f2000412c8009193e037c635832f088e29b41868195191900ce68f806117ca086467c800105ca1ad46ad8c9f025e31aa018c2590062037c64f40319b960bb40c28c9e802f001468f806117ca158410c80d7183633e40358217199201ec108800104b206bc08d8abb0cb60fbc00b8d230b6615a4018827504f633cc681806905fa1aea018c01305aa000412c85bb1d860bd46908d03032619f41888c9e805f00140178d1f0036344c030805d17ca34247ae80630432306c2b08211042e0b4c67c800119920784691402f800a041c01884e7193e) (ReplayFast.packedGroup 3 0x1a004c1070066009c00d803f000200f42318a79153e2a4c47d8a9900aa184414185050a523c7c37587210e7617a415383130a8602e422840059876000e08380010006006401d80410091000e01c8007000200ec00480031462009c4568001007600640048003146220e400d8015001a0f9c01e8013000a206441f802100163cea009c001007600f443e800b00250016000803b0012000c518801b116a00240018a310036000401d8019107200f40098ae30049000e000801b0012009c00a800d09e200fc01e803b0072139c00c9021002600145f480170006016c015804b00fa2f845d5844b156e002c53c40178002)) (q (ReplayFast.packedGroup 2 0x1c0048107004e006c000803b0032003457d88bd15ea24840088986801b041c01c801b001a019c2d9400d800e00240838027003600fc000803b007a0064009800d1a1e2fac8258d19186608a40858141005e0d544644013820e00e4033400d820e00e4013801b00e2003a004c01912b60024003c1070072) (ReplayFast.packedGroup 1 0xa8003000208440028c3f008500060838009000200e401e80070016019c19e8107004e006c000803d0b66003c0328bea800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24645 : (runProg 6 (evenMask 217) (s24645,get4 s24645 0) p24645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h75 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),(R Z5611 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2061,(R Z6917 u80 80),Z2061,Z2061⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,(R Z5768 u106 106),Z1191,Z1191⟩,⟨Z2257,(R (R (R Z7297 u28 28) u80 80) u92 92),Z2257,Z2257⟩,Z3390⟩,⟨⟨(R u65 Z430 65),Z5279,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1580 93),(R (R Z5870 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R (R Z7734 u28 28) u92 92) u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R (R Z5411 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1858 116),(R (R Z6558 u28 28) u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2770 u125 125),Z4035⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5637 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u57 Z2097 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u78 Z290 78),Z4887,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1232,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1232,Z1232⟩,⟨(R Z2291 u106 106),(R (R (R Z7449 u28 28) u80 80) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3470⟩,⟨⟨Z497,(R (R Z5311 u63 63) u127 127),Z497,Z497⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R Z6062 u28 28) u92 92),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2551 121),(R (R Z7760 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3718⟩,⟨⟨(R Z779 u14 14),Z5450,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1911,(R (R Z6721 u28 28) u92 92),Z1911,Z1911⟩,Z2832,Z4341⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4804,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,(R Z7155 u99 99),Z2189,Z2189⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z327 71),Z5196,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,(R (R Z5813 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7500,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3524⟩,⟨⟨Z557,(R Z5353 u106 106),Z557,Z557⟩,⟨Z1726,(R (R (R Z6310 u28 28) u80 80) u92 92),Z1726,Z1726⟩,(R Z2635 u52 52),Z3803⟩,⟨⟨Z859,Z5476,Z859,Z859⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6780 u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2888,(R Z4566 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4839 u106 106),Z87,Z87⟩,⟨(R u7 Z1143 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R (R Z7205 u28 28) u75 75) u92 92),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3352⟩,⟨⟨(R u7 Z343 7),(R (R Z5246 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5846 u63 63) u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2451 u127 127),(R (R Z7593 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3579⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5384,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1788,(R (R Z6454 u28 28) u92 92),Z1788,Z1788⟩,(R u116 (R u84 Z2710 84) 116),Z3860⟩,⟨⟨(R u84 Z904 84),Z5494,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4707 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R Z5615 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z2070 102),(R (R Z6939 u80 80) u99 99),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4871,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2261,(R (R Z7322 u28 28) u92 92),Z2261,Z2261⟩,Z3422⟩,⟨⟨Z450,Z5286,Z450,Z450⟩,⟨(R u93 Z1590 93),(R Z5970 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2518 57),(R (R Z7743 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R (R Z5417 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1862,(R Z6602 u99 99),Z1862,Z1862⟩,(R u126 (R u102 Z2806 102) 126),Z4206⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4783 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1058 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2123 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4891,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),(R (R Z5795 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z7455 u80 80),Z2295,Z2295⟩,Z3488⟩,⟨⟨Z512,Z5319,Z512,Z512⟩,⟨(R u1 Z1668 1),Z6090,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7769 u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z783,(R Z5464 u106 106),Z783,Z783⟩,⟨(R u102 Z1953 102),(R Z6750 u75 75),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R Z2850 u63 63),Z4359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4809,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5675,Z1108,Z1108⟩,⟨Z2204,(R (R Z7173 u75 75) u80 80),Z2204,Z2204⟩,Z3318⟩,⟨⟨(R u71 Z331 71),(R (R Z5207 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5824,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R (R Z7526 u28 28) u92 92),Z2402,Z2402⟩,Z3531⟩,⟨⟨(R Z569 u28 28),(R (R Z5362 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1739 102),Z6358,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u116 Z2646 116),Z3823⟩,⟨⟨Z881,(R (R Z5480 u63 63) u127 127),Z881,Z881⟩,⟨(R u7 Z1986 7),(R (R Z6796 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R (R (R (R Z7250 u28 28) u75 75) u92 92) u99 99),Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u71 Z364 71),(R (R Z5257 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1484 93),(R (R Z5852 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2461,Z7607,Z2461,Z2461⟩,Z3613⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z5393,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1819,Z6498,Z1819,Z1819⟩,Z2719,Z3864⟩,⟨⟨Z908,Z5500,Z908,Z908⟩,⟨Z2036,(R (R Z6845 u28 28) u92 92),Z2036,Z2036⟩,(R u57 Z2947 57),Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4727 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5620,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2074,(R (R Z6949 u28 28) u92 92),Z2074,Z2074⟩,(R u57 Z3032 57)⟩,⟨⟨Z247,(R (R Z4875 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1213 84),(R Z5777 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2275,(R (R (R Z7413 u28 28) u80 80) u92 92),Z2275,Z2275⟩,Z3428⟩,⟨⟨(R u78 Z467 78),(R (R Z5291 u63 63) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1614,(R (R Z5990 u28 28) u92 92),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),Z5436,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z6630 u99 99),Z1871,Z1871⟩,(R u126 Z2813 126),Z4266⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4790,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R (R Z5652 u63 63) u127 127),Z1072,Z1072⟩,⟨(R Z2131 u106 106),(R (R Z7133 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z318 71),Z4895,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5802,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2321 u61 61),(R Z7463 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨Z519,(R (R Z5326 u63 63) u127 127),Z519,Z519⟩,⟨(R u65 Z1692 65),(R Z6178 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2590 116),Z3778⟩,⟨⟨(R u1 Z817 1),(R Z5468 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1962 102),(R Z6759 u75 75),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2864,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),Z5681,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2213,(R Z7182 u75 75),Z2213,Z2213⟩,Z3325⟩,⟨⟨(R u7 Z335 7),Z5214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z5829,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2431,Z7558,Z2431,Z2431⟩,Z3547⟩,⟨⟨Z587,(R Z5376 u106 106),Z587,Z587⟩,⟨(R u102 Z1757 102),(R Z6374 u99 99),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u116 (R u84 Z2696 84) 116),Z3829⟩,⟨⟨(R u84 Z891 84),Z5486,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1993 7),Z6809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2912,(R Z4579 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4859 u106 106),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5756 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,(R (R (R Z7256 u28 28) u75 75) u92 92),Z2249,Z2249⟩,Z3376⟩,⟨⟨(R Z386 u80 80),(R Z5271 u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5859 u63 63) u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2485,(R (R Z7644 u28 28) u92 92),Z2485,Z2485⟩,Z3619⟩,⟨⟨(R u93 Z644 93),Z5397,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1825,Z6522,Z1825,Z1825⟩,(R (R Z2741 u54 54) u61 61),Z3881⟩,⟨⟨Z917,(R (R Z5507 u63 63) u127 127),Z917,Z917⟩,⟨Z2049,Z6851,Z2049,Z2049⟩,(R u121 Z2952 121),(R (R Z4647 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5631 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2086 57),(R (R Z6995 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u102 Z286 102),(R (R Z4882 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1221 84),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2286,(R (R (R Z7444 u28 28) u80 80) u92 92),Z2286,Z2286⟩,Z3443⟩,⟨⟨(R u78 Z478 78),(R (R Z5302 u63 63) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6006,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2544 121),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3703⟩,⟨⟨(R u71 Z751 71),(R (R Z5442 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1900 102),Z6662,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2825,Z4306⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4798 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5666 u106 106),Z1082,Z1082⟩,⟨(R u46 Z2149 46),Z7148,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4900 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5807,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7474 u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z550,Z5346,Z550,Z550⟩,⟨(R u65 Z1704 65),(R (R Z6206 u75 75) u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2611,Z3784⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6769 u28 28) u92 92),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R Z2875 u127 127),(R (R Z4509 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5691,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R (R Z7195 u75 75) u80 80) u99 99),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3335⟩,⟨⟨(R u7 Z339 7),Z5219,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5836 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2440,(R (R Z7589 u28 28) u92 92),Z2440,Z2440⟩,Z3566⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5380 u106 106),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1771,Z6390,Z1771,Z1771⟩,(R u116 Z2704 116),Z3837⟩,⟨⟨Z899,Z5490,Z899,Z899⟩,⟨(R u71 Z2007 71),Z6817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2921 116),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4863 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R (R Z7273 u75 75) u99 99),Z2253,Z2253⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R Z5275 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R (R Z5865 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2501 u110 110),(R (R Z7692 u28 28) u92 92),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3637⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R Z5402 u63 63) u127 127),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1836,(R (R (R Z6542 u28 28) u92 92) u99 99),Z1836,Z1836⟩,Z2764,(R Z4010 u106 106)⟩,⟨⟨(R Z938 u20 20),Z5596,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2055,(R Z6904 u75 75),Z2055,Z2055⟩,(R u121 Z2957 121),(R (R Z4670 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4690 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5612 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z2067 102),(R Z6933 u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5769 u106 106),Z1197,Z1197⟩,⟨Z2258,(R Z7298 u80 80),Z2258,Z2258⟩,Z3413⟩,⟨⟨(R u65 Z431 65),Z5281,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1581 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2507,(R (R Z7736 u28 28) u92 92),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R (R Z5414 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1859,(R (R Z6566 u28 28) u92 92),Z1859,Z1859⟩,(R Z2771 u125 125),Z4042⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1051 93),Z5638,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2099 57),(R (R (R Z7043 u28 28) u75 75) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3071⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4888 u63 63) u127 127),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1235,Z5790,Z1235,Z1235⟩,⟨(R Z2292 u106 106),(R (R (R Z7450 u28 28) u80 80) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3471⟩,⟨⟨Z499,(R (R Z5312 u63 63) u127 127),Z499,Z499⟩,⟨Z1659,Z6066,Z1659,Z1659⟩,⟨Z2556,(R (R Z7762 u28 28) u92 92),Z2556,Z2556⟩,Z3733⟩,⟨⟨(R Z780 u14 14),Z5451,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1914,(R (R Z6738 u28 28) u92 92),Z1914,Z1914⟩,Z2837,Z4343⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5672,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,Z7163,Z2194,Z2194⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z328 71),(R Z5198 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5816 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7522 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3525⟩,⟨⟨Z559,Z5355,Z559,Z559⟩,⟨Z1732,(R Z6318 u80 80),Z1732,Z1732⟩,(R Z2637 u52 52),Z3805⟩,⟨⟨Z864,Z5477,Z864,Z864⟩,⟨Z1977,(R (R (R Z6783 u28 28) u80 80) u92 92),Z1977,Z1977⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4567 u106 106)⟩⟩,⟨⟨⟨Z88,Z4840,Z88,Z88⟩,⟨(R u7 Z1145 7),Z5703,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R (R (R Z7217 u28 28) u75 75) u92 92),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u7 Z344 7),(R Z5248 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u92 92),Z5848,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2452 u127 127),(R (R Z7594 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3609⟩,⟨⟨(R Z621 u14 14),Z5387,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1790,Z6474,Z1790,Z1790⟩,(R u116 (R u84 Z2711 84) 116),Z3861⟩,⟨⟨(R u84 Z905 84),Z5495,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2023 71),(R (R Z6842 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2941 57),(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4711,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z2071 102),(R Z6940 u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4872,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R Z5774 u106 106),Z1206,Z1206⟩,⟨Z2262,(R (R (R Z7355 u28 28) u92 92) u99 99),Z2262,Z2262⟩,Z3424⟩,⟨⟨Z456,Z5288,Z456,Z456⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2522 57),(R (R Z7744 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z5431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1863 116),Z6610,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z2807 126),(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1060 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2125 121),(R Z7088 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z312 7),Z4892,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1250 57),Z5796,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2297 46),(R Z7456 u80 80),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3489⟩,⟨⟨Z514,Z5320,Z514,Z514⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7771,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z784 u14 14),(R Z5465 u106 106),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u102 Z1954 102),(R (R (R Z6754 u28 28) u75 75) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2854,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),Z5676,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,(R Z7175 u75 75),Z2207,Z2207⟩,Z3319⟩,⟨⟨(R u71 Z332 71),Z5210,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,Z5825,Z1322,Z1322⟩,⟨Z2423,(R (R Z7527 u28 28) u92 92),Z2423,Z2423⟩,Z3534⟩,⟨⟨(R Z570 u28 28),(R Z5373 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u102 Z1744 102),(R (R Z6362 u28 28) u92 92),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 Z2648 116),Z3824⟩,⟨⟨Z882,Z5481,Z882,Z882⟩,⟨(R u7 Z1987 7),Z6797,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2909 116),(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5753 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2246,(R (R (R Z7252 u28 28) u75 75) u92 92),Z2246,Z2246⟩,Z3372⟩,⟨⟨(R u71 Z366 71),(R Z5268 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1485 93),Z5853,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2463,Z7611,Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u78 Z632 78),Z5394,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1820,Z6502,Z1820,Z1820⟩,Z2732,Z3866⟩,⟨⟨Z909,(R (R Z5502 u63 63) u127 127),Z909,Z909⟩,⟨Z2038,(R (R Z6847 u28 28) u92 92),Z2038,Z2038⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4730 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z5622,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2076,(R (R Z6961 u28 28) u92 92),Z2076,Z2076⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z268 u14 14),Z4877,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1215 84),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2277,(R Z7414 u80 80),Z2277,Z2277⟩,Z3430⟩,⟨⟨Z469,Z5294,Z469,Z469⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5994,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),Z5437,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1893 u38 38),(R Z6638 u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5663 u106 106),Z1076,Z1076⟩,⟨(R u46 Z2141 46),(R (R Z7136 u28 28) u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z319 71),Z4896,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z5803,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,(R Z7465 u80 80),Z2332,Z2332⟩,Z3501⟩,⟨⟨Z546,Z5340,Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z6190 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596,Z3780⟩,⟨⟨(R u1 Z823 1),(R Z5469 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1963 102),(R Z6764 u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2872 u127 127),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4828 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),Z5683,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2216,(R (R Z7189 u75 75) u80 80),Z2216,Z2216⟩,Z3326⟩,⟨⟨(R u7 Z336 7),Z5215,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5831 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2432,(R (R Z7568 u28 28) u92 92),Z2432,Z2432⟩,Z3550⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R Z5377 u106 106),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R Z1762 u106 106),Z6378,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u116 (R u84 Z2699 84) 116),Z3830⟩,⟨⟨(R u84 Z892 84),(R (R Z5487 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1995 7),Z6810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2914,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4860 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5757 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R (R Z7265 u75 75) u99 99),Z2250,Z2250⟩,Z3378⟩,⟨⟨(R u1 Z389 1),(R Z5272 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5860,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2486,(R (R Z7647 u28 28) u92 92),Z2486,Z2486⟩,Z3620⟩,⟨⟨(R u78 Z683 78),Z5398,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1827,Z6530,Z1827,Z1827⟩,(R (R Z2743 u54 54) u61 61),Z3895⟩,⟨⟨Z928,(R Z5588 u106 106),Z928,Z928⟩,⟨(R Z2052 u38 38),Z6862,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2953 121),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4772,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5632,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2089 57),(R (R Z6996 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u78 Z287 78),Z4883,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1225 84),(R Z5784 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2287,(R (R (R Z7445 u28 28) u80 80) u92 92),Z2287,Z2287⟩,Z3445⟩,⟨⟨Z480,Z5308,Z480,Z480⟩,⟨(R (R Z1654 u92 92) u94 94),Z6014,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z7754 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z764,(R Z5444 u106 106),Z764,Z764⟩,⟨(R u102 Z1902 102),Z6674,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2826,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5668 u106 106),Z1088,Z1088⟩,⟨Z2151,Z7149,Z2151,Z2151⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z324 71),Z4901,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5809,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7480 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z551,Z5347,Z551,Z551⟩,⟨(R Z1706 u99 99),(R Z6214 u75 75),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2613,Z3786⟩,⟨⟨(R u65 Z849 65),Z5473,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6770,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z2876 u127 127),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4834,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u75 75),(R (R Z7196 u75 75) u80 80),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3337⟩,⟨⟨(R u7 Z340 7),(R (R Z5221 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R Z5837 u63 63) u127 127),Z1361,Z1361⟩,⟨(R Z2448 u127 127),(R (R (R Z7590 u28 28) u92 92) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3568⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z5381 u63 63) u106 106) u127 127),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨Z1773,(R (R Z6410 u28 28) u92 92),Z1773,Z1773⟩,(R u116 (R u84 Z2705 84) 116),Z3854⟩,⟨⟨(R u84 Z901 84),Z5491,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),(R (R Z6829 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u116 Z2923 116),Z4598⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4864 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1175 71),(R Z5762 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R (R Z7275 u75 75) u99 99),Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R (R Z5867 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z7693 u28 28) u92 92),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3642⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5403,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1839 u52 52),(R (R Z6546 u28 28) u92 92),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2766 u125 125),Z4014⟩,⟨⟨(R Z940 u20 20),(R (R Z5597 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z2057 102),(R Z6908 u75 75),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u121 Z2961 121),Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4691 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5613 u106 106),Z958,Z958⟩,⟨(R u102 Z2068 102),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4869,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,(R Z5771 u106 106),Z1202,Z1202⟩,⟨Z2259,(R Z7301 u80 80),Z2259,Z2259⟩,Z3415⟩,⟨⟨Z440,(R (R Z5284 u63 63) u127 127),Z440,Z440⟩,⟨(R u93 Z1582 93),(R (R Z5872 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2509 57),(R (R Z7737 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),Z5415,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1860 116),Z6570,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z2800 126),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1054 93),Z5640,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2105,(R (R Z7046 u75 75) u99 99),Z2105,Z2105⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 Z292 102),Z4889,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1239 57),Z5792,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2293,(R (R (R Z7452 u28 28) u80 80) u92 92),Z2293,Z2293⟩,Z3472⟩,⟨⟨Z500,(R Z5317 u106 106),Z500,Z500⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z7763 u28 28) u92 92),Z2560,Z2560⟩,Z3752⟩,⟨⟨(R Z781 u14 14),Z5452,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1923,Z6740,Z1923,Z1923⟩,Z2838,Z4345⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z5673,Z1103,Z1103⟩,⟨Z2196,Z7164,Z2196,Z2196⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z329 71),Z5199,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5822 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z7523 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3528⟩,⟨⟨Z561,Z5358,Z561,Z561⟩,⟨(R Z1734 u38 38),(R Z6330 u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2640 116),Z3809⟩,⟨⟨Z869,Z5478,Z869,Z869⟩,⟨(R u7 Z1981 7),(R Z6784 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5704 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,(R (R (R Z7248 u28 28) u75 75) u92 92),Z2243,Z2243⟩,Z3355⟩,⟨⟨(R u71 Z361 71),Z5249,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5849 u63 63) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2453 u127 127),(R (R Z7596 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3610⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z5389 u63 63) u127 127),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1791,Z6482,Z1791,Z1791⟩,(R u116 (R u84 Z2712 84) 116),Z3862⟩,⟨⟨(R u84 Z906 84),Z5496,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2024 u99 99),(R (R Z6843 u28 28) u92 92),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u57 Z2945 57),Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4719 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),Z5618,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z2072 102),(R Z6941 u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5775 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2273,(R (R Z7357 u28 28) u92 92),Z2273,Z2273⟩,Z3425⟩,⟨⟨(R Z462 u14 14),Z5289,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1604 u127 127),Z5978,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z7745 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5433 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1864 116),Z6614,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z2809 126),Z4223⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1064 93),Z5648,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2126 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z316 7),(R (R Z4893 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1251 57),Z5798,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2300 46),(R Z7460 u80 80),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3495⟩,⟨⟨Z515,Z5321,Z515,Z515⟩,⟨(R u1 Z1674 1),Z6138,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7777 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨Z811,(R Z5466 u106 106),Z811,Z811⟩,⟨(R u102 Z1957 102),(R Z6756 u75 75),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2855,Z4423⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),Z5678,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,(R (R (R Z7178 u28 28) u75 75) u92 92),Z2210,Z2210⟩,Z3321⟩,⟨⟨(R u71 Z333 71),(R Z5212 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5826,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2428,(R (R Z7530 u28 28) u92 92),Z2428,Z2428⟩,Z3545⟩,⟨⟨(R Z571 u28 28),(R Z5374 u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u102 Z1750 102),Z6366,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2665 u99 99),Z3827⟩,⟨⟨(R Z886 u20 20),Z5482,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1990 7),Z6805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2910 116),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5754 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R (R (R Z7253 u28 28) u75 75) u92 92),Z2247,Z2247⟩,Z3373⟩,⟨⟨(R u71 Z367 71),(R Z5269 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1487 93),Z5854,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 Z2469 46),(R Z7613 u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3616⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z5395,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1822,(R Z6506 u99 99),Z1822,Z1822⟩,Z2735,Z3868⟩,⟨⟨Z910,Z5503,Z910,Z910⟩,⟨Z2047,Z6848,Z2047,Z2047⟩,(R u121 Z2949 121),(R (R Z4645 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4731 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5624 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2081,(R (R Z6982 u28 28) u92 92),Z2081,Z2081⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4879,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1219 84),(R Z5780 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2278,(R Z7418 u80 80),Z2278,Z2278⟩,Z3437⟩,⟨⟨(R u78 Z472 78),Z5296,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R u71 Z745 71),Z5438,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u38 38),(R Z6650 u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z2816 126),Z4283⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z5664 u106 106),Z1077,Z1077⟩,⟨(R u46 Z2143 46),(R Z7145 u99 99),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4897 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),Z5804,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R (R Z7469 u80 80) u99 99),Z2334,Z2334⟩,Z3503⟩,⟨⟨Z547,(R Z5342 u106 106),Z547,Z547⟩,⟨(R u65 Z1695 65),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2598 116),Z3782⟩,⟨⟨(R u1 Z825 1),(R Z5470 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1966 102),Z6765,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2873 u127 127),Z4486⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5685,Z1129,Z1129⟩,⟨Z2221,(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),Z2221,Z2221⟩,Z3328⟩,⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5833,Z1341,Z1341⟩,⟨Z2434,(R (R Z7578 u28 28) u92 92),Z2434,Z2434⟩,Z3563⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5378 u106 106),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨Z1767,Z6382,Z1767,Z1767⟩,(R u116 (R u84 Z2701 84) 116),Z3833⟩,⟨⟨(R u84 Z894 84),Z5488,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1996 7),(R Z6811 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z2916 116),(R (R (R Z4585 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4861 u106 106),Z163,Z163⟩,⟨(R u71 Z1171 71),(R Z5758 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2251,(R Z7267 u75 75),Z2251,Z2251⟩,Z3380⟩,⟨⟨(R u1 Z392 1),(R Z5273 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5861 u63 63) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2488,(R (R Z7689 u28 28) u92 92),Z2488,Z2488⟩,Z3633⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5399,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1831,(R (R Z6534 u28 28) u92 92),Z1831,Z1831⟩,(R (R Z2744 u54 54) u61 61),Z3939⟩,⟨⟨Z932,Z5589,Z932,Z932⟩,⟨(R Z2053 u38 38),(R Z6868 u99 99),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2955 121),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4774 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5633,Z1023,Z1023⟩,⟨(R u57 Z2093 57),(R (R Z6997 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4884,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1226 84),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2289 u106 106),(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3446⟩,⟨⟨(R u78 Z483 78),(R (R Z5309 u63 63) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z6042 u80 80),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z7755 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨Z768,Z5447,Z768,Z768⟩,⟨(R u102 Z1903 102),Z6690,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2828,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5669 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),(R Z7153 u99 99),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4902 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5810 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7482 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z553,Z5350,Z553,Z553⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,Z2632,Z3789⟩,⟨⟨(R u65 Z854 65),Z5474,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6774,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R Z2877 u127 127),(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z7197 u75 75) u80 80),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3339⟩,⟨⟨(R u7 Z341 7),(R Z5237 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5841,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2449,(R (R Z7591 u28 28) u92 92),Z2449,Z2449⟩,Z3570⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5382,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1782,(R Z6422 u99 99),Z1782,Z1782⟩,(R u116 (R u84 Z2707 84) 116),Z3858⟩,⟨⟨(R u84 Z902 84),Z5492,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),(R (R Z6839 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2924,Z4599⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4865 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1182,(R Z5764 u106 106),Z1182,Z1182⟩,⟨Z2255,(R Z7284 u75 75),Z2255,Z2255⟩,Z3386⟩,⟨⟨(R u65 Z421 65),Z5277,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1559,(R (R Z5868 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z7696 u28 28) u92 92),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3644⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z5405,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u116 Z1856 116),(R (R Z6550 u28 28) u92 92),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2767 u125 125),Z4022⟩,⟨⟨(R Z941 u20 20),(R Z5608 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z2058 102),(R (R Z6910 u75 75) u99 99),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z2962 121),Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4706 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5614 u106 106),Z969,Z969⟩,⟨(R u102 Z2069 102),(R Z6937 u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4870,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5772 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2260,(R Z7302 u80 80),Z2260,Z2260⟩,Z3417⟩,⟨⟨Z443,Z5285,Z443,Z443⟩,⟨Z1585,Z5954,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R u7 Z714 7),(R (R Z5416 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1861 116),Z6582,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z2803 126),(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,Z5641,Z1056,Z1056⟩,⟨(R u121 Z2121 121),(R (R (R Z7072 u28 28) u80 80) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4890,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u57 Z1244 57),Z5794,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2294 u106 106),(R (R Z7454 u80 80) u99 99),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3475⟩,⟨⟨Z503,Z5318,Z503,Z503⟩,⟨(R u1 Z1666 1),(R Z6074 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7765 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z782 u14 14),(R (R Z5453 u63 63) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1951 102),(R Z6741 u99 99),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2848,Z4347⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4807,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5674,Z1105,Z1105⟩,⟨Z2198,Z7167,Z2198,Z2198⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z330 71),Z5205,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5823,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R (R (R Z7524 u28 28) u92 92) u99 99),Z2401,Z2401⟩,Z3530⟩,⟨⟨Z564,Z5360,Z564,Z564⟩,⟨(R Z1735 u38 38),(R Z6334 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2644 116),Z3818⟩,⟨⟨Z873,Z5479,Z873,Z873⟩,⟨(R u7 Z1984 7),Z6793,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2903 u52 52) u64 64),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4842,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,(R (R (R Z7249 u28 28) u75 75) u92 92),Z2244,Z2244⟩,Z3357⟩,⟨⟨(R u71 Z363 71),Z5254,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5851 u63 63) u127 127),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2454,(R Z7605 u99 99),Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u78 Z629 78),Z5391,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1818,(R (R Z6494 u28 28) u92 92),Z1818,Z1818⟩,(R u116 Z2713 116),Z3863⟩,⟨⟨Z907,(R (R Z5498 u63 63) u127 127),Z907,Z907⟩,⟨Z2030,(R (R Z6844 u28 28) u92 92),Z2030,Z2030⟩,(R u57 Z2946 57),Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5619,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2073,(R Z6945 u80 80),Z2073,Z2073⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5776 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2274,(R (R (R Z7401 u28 28) u80 80) u92 92),Z2274,Z2274⟩,Z3427⟩,⟨⟨(R Z465 u14 14),Z5290,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R Z7747 u28 28) u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩,⟨⟨(R u7 Z722 7),Z5434,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1866 u99 99),Z6626,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u126 (R u102 Z2812 102) 126),Z4246⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4789 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1067 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2128 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u7 Z317 7),Z4894,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),(R (R Z5801 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R (R Z7461 u80 80) u99 99),Z2310,Z2310⟩,Z3498⟩,⟨⟨Z518,Z5324,Z518,Z518⟩,⟨(R u1 Z1675 1),Z6150,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2589 116),Z7809,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R Z5467 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1960 102),(R (R Z6757 u75 75) u99 99),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2863,Z4462⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4812 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,(R Z7179 u75 75),Z2212,Z2212⟩,Z3323⟩,⟨⟨Z334,Z5213,Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5827 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2429,Z7545,Z2429,Z2429⟩,Z3546⟩,⟨⟨(R Z572 u28 28),(R Z5375 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u102 Z1751 102),Z6370,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u116 Z2695 116),Z3828⟩,⟨⟨(R Z887 u20 20),Z5484,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z6808 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z2911 116),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4848 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5755 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R (R (R Z7254 u28 28) u75 75) u92 92),Z2248,Z2248⟩,Z3375⟩,⟨⟨(R u71 Z370 71),(R Z5270 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1490 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,(R Z7617 u99 99),Z2472,Z2472⟩,Z3617⟩,⟨⟨(R u93 Z641 93),(R (R Z5396 u63 63) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1823,Z6514,Z1823,Z1823⟩,(R (R Z2740 u54 54) u61 61),Z3875⟩,⟨⟨Z915,(R (R Z5505 u63 63) u127 127),Z915,Z915⟩,⟨Z2048,(R Z6849 u99 99),Z2048,Z2048⟩,(R u121 Z2951 121),(R (R Z4646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5626,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2083,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2083,Z2083⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4881,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1220 84),(R Z5781 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2285,(R Z7422 u80 80),Z2285,Z2285⟩,Z3441⟩,⟨⟨(R u78 Z477 78),(R (R Z5297 u63 63) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1641,(R Z6002 u99 99),Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z5440,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1899 102),Z6654,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 (R u102 Z2818 102) 126),Z4290⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4796,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5665 u106 106),Z1079,Z1079⟩,⟨(R u46 Z2147 46),Z7147,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z321 71),Z4898,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5806 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,(R (R Z7471 u80 80) u99 99),Z2336,Z2336⟩,Z3505⟩,⟨⟨Z548,Z5343,Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z6202 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2602 116),Z3783⟩,⟨⟨(R u1 Z828 1),(R Z5471 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1969 102),Z6766,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2874,Z4506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u99 99),(R (R Z7193 u75 75) u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3333⟩,⟨⟨(R u7 Z338 7),Z5218,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,(R (R Z5834 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2438,(R (R Z7588 u28 28) u92 92),Z2438,Z2438⟩,Z3564⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R Z5379 u106 106),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨Z1770,Z6386,Z1770,Z1770⟩,(R u116 (R u84 Z2702 84) 116),Z3835⟩,⟨⟨Z897,Z5489,Z897,Z897⟩,⟨(R u7 Z1997 7),Z6813,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2920,(R (R (R Z4586 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4862 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R Z5759 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,(R Z7269 u75 75),Z2252,Z2252⟩,Z3382⟩,⟨⟨(R u1 Z396 1),(R Z5274 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5862 u63 63) u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2497,(R (R (R Z7690 u28 28) u92 92) u99 99),Z2497,Z2497⟩,Z3635⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),Z5400,(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨Z1833,(R (R Z6538 u28 28) u92 92),Z1833,Z1833⟩,Z2761,Z4002⟩,⟨⟨Z935,Z5591,Z935,Z935⟩,⟨(R Z2054 u38 38),(R (R Z6902 u75 75) u80 80),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u121 Z2956 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u29 29),Z5636,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),(R (R Z6998 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u102 Z289 102),Z4886,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1227 84),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2290 u106 106),(R (R (R Z7448 u28 28) u80 80) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3469⟩,⟨⟨(R Z490 u106 106),Z5310,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6046,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2550 121),(R (R Z7759 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨Z775,Z5449,Z775,Z775⟩,⟨(R u102 Z1905 102),Z6706,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2829,Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4803 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5670 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),(R Z7154 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4903 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5812,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7491 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z555,(R (R Z5351 u63 63) u127 127),Z555,Z555⟩,⟨Z1714,(R Z6306 u80 80),Z1714,Z1714⟩,(R Z2634 u52 52),Z3801⟩,⟨⟨(R u65 Z856 65),Z5475,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6779 u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2878,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4836,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5698,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z7201 u75 75) u80 80),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3351⟩,⟨⟨(R u7 Z342 7),Z5238,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5842 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2450 u127 127),(R (R Z7592 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3572⟩,⟨⟨Z599,Z5383,Z599,Z599⟩,⟨Z1787,Z6438,Z1787,Z1787⟩,(R u116 (R u84 Z2708 84) 116),Z3859⟩,⟨⟨(R u84 Z903 84),(R (R Z5493 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),(R (R Z6840 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2928,Z4610⟩⟩,⟨⟨⟨Z189,(R Z4866 u106 106),Z189,Z189⟩,⟨Z1184,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1184,Z1184⟩,⟨Z2256,(R Z7294 u80 80),Z2256,Z2256⟩,Z3388⟩,⟨⟨(R u65 Z422 65),Z5278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5869,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z7733 u28 28) u92 92),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3645⟩,⟨⟨Z705,(R (R Z5407 u63 63) u127 127),Z705,Z705⟩,⟨Z1857,(R (R Z6554 u28 28) u92 92),Z1857,Z1857⟩,(R Z2769 u125 125),Z4028⟩,⟨⟨(R u84 Z945 84),(R Z5610 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z2059 102),(R Z6916 u75 75),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2963 121),Z4683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24645 ok24645)
