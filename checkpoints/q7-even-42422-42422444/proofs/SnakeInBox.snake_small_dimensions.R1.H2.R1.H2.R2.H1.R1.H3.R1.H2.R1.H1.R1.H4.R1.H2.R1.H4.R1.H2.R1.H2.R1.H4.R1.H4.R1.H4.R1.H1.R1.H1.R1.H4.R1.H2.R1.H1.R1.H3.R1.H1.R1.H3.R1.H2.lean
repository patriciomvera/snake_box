import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s19542 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117661971955796) (lf 155653) (lf 155653)) (node (lf 1044936280432214152) (lf 936849888703545382) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 119311441649815) (lf 3506533)) (node (node (lf 112711552835717) (lf 1053962167089184858) (lf 112711552835717) (lf 112711552835717)) (lf 12282388627) (lf 195719848542244) (lf 15301640203)) (node (node (lf 963853893275631750) (lf 7674566187574735667212) (lf 963853893275631750) (lf 963853893275631750)) (lf 1728707) (lf 2023603) (lf 100067101294636)) (node (node (lf 11476967587) (lf 7674584207470803320854) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3162395) (lf 981883682867068980))) (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 936849888971980842) (lf 1417261) (lf 1417261)) (lf 52232909905995) (lf 3359091)) (node (node (lf 927837190414745734) (lf 738665108095533064) (lf 927837190414745734) (lf 927837190414745734)) (lf 30239992635415) (lf 131407143526567) (lf 98966247473176)) (node (node (lf 828750302635278472) (lf 7305766414088694906892) (lf 828750302635278472) (lf 828750302635278472)) (lf 125358017364100) (lf 16577781943) (lf 8043699245025388494892)) (node (node (lf 10773348927598900822020) (lf 8191291199919214952470) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040845519) (lf 3211569) (lf 12214599734))) (node (node (node (lf 73735) (lf 15436021862) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 936859785516154954) (lf 95119165653132) (lf 95119165653132)) (lf 53332690001951) (lf 3383707)) (node (node (lf 11879456905) (lf 6051252706886319079432) (lf 11879456905) (lf 11879456905)) (lf 9076653868811560468630) (lf 131407411962027) (lf 1026904285978066968)) (node (node (lf 18143888236565) (lf 891800691847462932) (lf 18143888236565) (lf 18143888236565)) (lf 5436399625) (lf 3162371) (lf 837768494790950964)) (node (node (lf 125906229436549) (lf 7305658338692754096160) (lf 125906229436549) (lf 125906229436549)) (lf 1728595) (lf 3391821) (lf 100063075106870))) (node (node (node (lf 352267) (lf 963886876543598676) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 972891882277961802) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7181492323) (lf 98965107179572)) (node (node (lf 46731190542357) (lf 127555697967112) (lf 46731190542357) (lf 46731190542357)) (lf 483373) (lf 16040943823) (lf 125354795368476)) (node (node (lf 6375858207) (lf 118760543928340) (lf 6375858207) (lf 6375858207)) (lf 129207314768067) (lf 3244301) (lf 918833288083767348)) (node (node (lf 11879637129) (lf 972868789983297572) (lf 11879637129) (lf 11879637129)) (lf 22817710162) (lf 3440987) (lf 8043699252721969889338)))) (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 7305766428382346068006) (lf 102816082665643) (lf 102816082665643)) (lf 8191327264458147414166) (lf 3359083)) (node (node (lf 7527046280383705464964) (lf 125352379449440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1482805) (lf 15638241445) (lf 1106032)) (node (node (lf 1253401) (lf 7305658327697637818380) (lf 1253401) (lf 1253401)) (lf 15235342531) (lf 135255098540210) (lf 8633895976193365557292)) (node (node (lf 12013854883) (lf 7305703369191469744150) (lf 12013854883) (lf 12013854883)) (lf 6375989323) (lf 3244321) (lf 8486529193584326639668))) (node (node (node (lf 1089541) (lf 14630715482) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 1044943976610185258) (lf 3020251173) (lf 3020251173)) (lf 1558297154224275482) (lf 3506547)) (node (node (lf 5435957261) (lf 891787497707831304) (lf 5435957261) (lf 5435957261)) (lf 11437512784544503578646) (lf 9076870068535266394278) (lf 125354526933016)) (node (node (lf 1269787) (lf 1044943974596919308) (lf 1269787) (lf 1269787)) (lf 5839052867) (lf 25233924214) (lf 8412697176895033917484)) (node (node (lf 99517413499043) (lf 7305649328194964455450) (lf 99517413499043) (lf 99517413499043)) (lf 7583965263) (lf 3359031) (lf 12214730806))) (node (node (node (lf 1122439) (lf 954875279242330188) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 127557308973136) (lf 7449485359) (lf 7449485359)) (lf 14967070935) (lf 963853892201398296)) (node (node (lf 1543675923) (lf 7674566185375712411656) (lf 1543675923) (lf 1543675923)) (lf 12416622745) (lf 130857656139946) (lf 94568469331996)) (node (node (lf 88521223397517) (lf 891802890870751252) (lf 88521223397517) (lf 88521223397517)) (lf 58829979623499) (lf 3318163) (lf 119858847760436)) (node (node (lf 56628540137507) (lf 7305703374689027883040) (lf 56628540137507) (lf 56628540137507)) (lf 5839151171) (lf 3178833) (lf 112162668904506))) (node (node (node (lf 1400971) (lf 1053958869091172436) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 127557846040656) (lf 11879702701) (lf 11879702701)) (lf 15369789635) (lf 100064618610742)) (node (node (lf 46732801187861) (lf 7674755336560062316552) (lf 46732801187861) (lf 46732801187861)) (lf 368669) (lf 1076488969238724782) (lf 10469965852)) (node (node (lf 53328528744465) (lf 999913472794427412) (lf 53328528744465) (lf 53328528744465)) (lf 8634058123378647646346) (lf 3260687) (lf 8412670159695316156468)) (node (node (lf 15637815461) (lf 972874287541518372) (lf 15637815461) (lf 15637815461)) (lf 14564368595) (lf 3318163) (lf 963872582892437562)))) (node (node (node (node (lf 1204357) (lf 119861129461846) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 972886382303821862) (lf 129205167038635) (lf 129205167038635)) (lf 9076798001593970114710) (lf 3506539)) (node (node (lf 1187979) (lf 125352379547748) (lf 1187979) (lf 1187979)) (lf 1387137825643986964) (lf 61029808136231) (lf 1026938371845161046)) (node (node (lf 18143619751945) (lf 828759097855049740) (lf 18143619751945) (lf 18143619751945)) (lf 15369609411) (lf 8121147447) (lf 117659287601196)) (node (node (lf 8338730055520019054755) (lf 118759605059606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448519) (lf 3309861) (lf 102266795671606))) (node (node (node (lf 1409392645) (lf 917600) (lf 1409392645) (lf 1409392645)) (node (lf 3288702989) (lf 7674737344151785357360) (lf 3288702989) (lf 3288702989)) (lf 122060489244874) (lf 3424633)) (node (node (lf 3288604689) (lf 127552475791368) (lf 3288604689) (lf 3288604689)) (lf 105015777091751) (lf 15638257893) (lf 10201530392)) (node (node (lf 120409073885339) (lf 127557845483532) (lf 120409073885339) (lf 120409073885339)) (lf 6912925767) (lf 2023615) (lf 1053936878858616876)) (node (node (lf 11611185285) (lf 891813891624452122) (lf 11611185285) (lf 11611185285)) (lf 7584096337) (lf 3457347) (lf 954863184614424630))) (node (node (node (lf 1122313) (lf 963882477960216652) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 130857454469230) (lf 7449468967) (lf 7449468967)) (lf 53332689952801) (lf 10469212171)) (node (node (lf 5570224147) (lf 972867688592605192) (lf 5570224147) (lf 5570224147)) (lf 105015911276699) (lf 1957999) (lf 819740902141902876)) (node (node (lf 10738704524) (lf 936839987327189012) (lf 10738704524) (lf 10738704524)) (lf 99739700883462732043010058) (lf 3547567) (lf 128654940913716)) (node (node (lf 12282290339) (lf 118759605141536) (lf 12282290339) (lf 12282290339)) (lf 14295916691) (lf 3424597) (lf 12483035194))) (node (node (node (lf 81000833945388945089052676) (lf 1026938369496318038) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3691421747) (lf 15504007331) (lf 14227767307)) (node (node (lf 47832447000599) (lf 127557845450760) (lf 47832447000599) (lf 47832447000599)) (lf 12819325111) (lf 1657386792661942320) (lf 85769960816668)) (node (node (lf 10805805208) (lf 7305604289999667413014) (lf 10805805208) (lf 10805805208)) (lf 1495239061920104460) (lf 3195157) (lf 963869282746941492)) (node (node (lf 12416589961) (lf 7674737337554715590692) (lf 12416589961) (lf 12416589961)) (lf 65426780905495) (lf 3440993) (lf 117661435084876)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 8191291208715307974694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 119311374647448) (lf 3408241)) (node (node (lf 1695883) (lf 7674476113383164837896) (lf 1695883) (lf 1695883)) (lf 101167217918116) (lf 128108608643271) (lf 85772107743256)) (node (node (lf 119307817394327) (lf 936849886958714892) (lf 119307817394327) (lf 119307817394327)) (lf 15369609349) (lf 2023655) (lf 126455380754476)) (node (node (lf 55528357404677) (lf 972886381230080022) (lf 55528357404677) (lf 55528357404677)) (lf 14966972619) (lf 3309863) (lf 112162400469046))) (node (node (node (lf 11074117765) (lf 15301738596) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 118760007991358) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 3539321)) (node (node (lf 10805715085) (lf 972859992011096072) (lf 10805715085) (lf 10805715085)) (lf 9076653869361651925158) (lf 1630363545429098570) (lf 954846691940007960)) (node (node (lf 981886983818403978) (lf 118757322309652) (lf 981886983818403978) (lf 981886983818403978)) (lf 963883583311200390) (lf 16577847519) (lf 7896026217641687826484)) (node (node (lf 15369281669) (lf 1044943975536443418) (lf 15369281669) (lf 15369281669)) (lf 14027440332) (lf 3408201) (lf 963870383332311094))) (node (node (node (lf 10268778629) (lf 1026932871938179148) (lf 10268778629) (lf 10268778629)) (node (lf 11745452199) (lf 1044946177512521798) (lf 11745452199) (lf 11745452199)) (lf 1859683) (lf 12080734260)) (node (node (lf 14161240211) (lf 7674638242969750470664) (lf 14161240211) (lf 14161240211)) (lf 104466155454618) (lf 61030076833839) (lf 116558702215196)) (node (node (lf 6375612447) (lf 14497021972) (lf 6375612447) (lf 6375612447)) (lf 120410282221763) (lf 3260681) (lf 8043699249423435006004)) (node (node (lf 11879637157) (lf 7674755349754201849888) (lf 11879637157) (lf 11879637157)) (lf 14698569923) (lf 3424599) (lf 12483166266))) (node (node (node (lf 112710479126669) (lf 1026938370301657174) (lf 112710479126669) (lf 112710479126669)) (lf 12148170915) (lf 1876069) (lf 14362435670)) (node (node (lf 100615582834835) (lf 7305586270103599759372) (lf 100615582834835) (lf 100615582834835)) (lf 5033746499) (lf 679987) (lf 8043591158634331406380)) (node (node (lf 2885984291) (lf 972865490508840982) (lf 2885984291) (lf 2885984291)) (lf 14027432077) (lf 3227927) (lf 963869284357554228)) (node (node (lf 828759099600830600) (lf 127557845680164) (lf 828759099600830600) (lf 828759099600830600)) (lf 12618104422856248573974) (lf 3375461) (lf 126457528238156))))) (node (node (node (node (node (lf 286725) (lf 119860995244116) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 118759605190694) (lf 1400875) (lf 1400875)) (lf 135804250415255) (lf 3359079)) (node (node (lf 112711552966797) (lf 1053962167626055770) (lf 112711552966797) (lf 112711552966797)) (lf 12550824099) (lf 23891583012) (lf 15301959780)) (node (node (lf 7896026202252887867526) (lf 7674584201973245181964) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1859779) (lf 1859795) (lf 8043600165833586163756)) (node (node (lf 12013838499) (lf 972867689532129302) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 3195163) (lf 1053941275965521972))) (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 127555698245674) (lf 26941055131685) (lf 26941055131685)) (lf 52232909905947) (lf 3391859)) (node (node (lf 1140957193) (lf 747672307484491784) (lf 1140957193) (lf 1140957193)) (lf 34638307581975) (lf 127008828350631) (lf 100065759117336)) (node (node (lf 972865490711134344) (lf 7674701295563557027852) (lf 972865490711134344) (lf 972865490711134344)) (lf 125358554235012) (lf 16577650871) (lf 918828890037256236)) (node (node (lf 11611185315) (lf 1044949472826228758) (lf 11611185315) (lf 11611185315)) (lf 8781650092566125297862) (lf 3244337) (lf 125356540198966))) (node (node (node (lf 188423) (lf 15704391786) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 118760813297738) (lf 96768634421388) (lf 96768634421388)) (lf 105784551419033653416149022) (lf 83571943604235)) (node (node (lf 11879587985) (lf 6125039683181291503624) (lf 11879587985) (lf 11879587985)) (lf 12416639157) (lf 131407411765419) (lf 1035911485232824344)) (node (node (lf 15944730714125) (lf 936836688792256532) (lf 15944730714125) (lf 15944730714125)) (lf 22012362822) (lf 3195139) (lf 112162266251316)) (node (node (lf 8412526040113556504708) (lf 7674593220167616217120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839167571) (lf 3440973) (lf 100063611977782))) (node (node (node (lf 614411) (lf 981901275053113428) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1044949476315889738) (lf 1450033) (lf 1450033)) (lf 7181459523) (lf 12214255623)) (node (node (lf 29138736029701) (lf 1071957875511640072) (lf 29138736029701) (lf 29138736029701)) (lf 483357) (lf 16040943791) (lf 126454307012636)) (node (node (lf 1318945) (lf 127556636950548) (lf 1318945) (lf 1318945)) (lf 8043708269824413548682) (lf 3162383) (lf 7896161325630509187124)) (node (node (lf 15637815463) (lf 7305676355290286866468) (lf 15637815463) (lf 15637815463)) (lf 186922681647124) (lf 3473755) (lf 954865382027067450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128657088397396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 972881984257245222) (lf 129204361732267) (lf 129204361732267)) (lf 9076798002144061571222) (lf 3391851)) (node (node (lf 385055) (lf 128650377511008) (lf 385055) (lf 385055)) (lf 3557187621) (lf 127558718603428) (lf 1106040)) (node (node (lf 18143619768341) (lf 7674593209172499939340) (lf 18143619768341) (lf 18143619768341)) (lf 14161633475) (lf 2023543) (lf 102266124582956)) (node (node (lf 15235080355) (lf 7674638250666331865110) (lf 15235080355) (lf 15235080355)) (lf 6375989319) (lf 3195173) (lf 1026919678603984948))) (node (node (node (lf 872488965) (lf 15301640288) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 936849889374634032) (lf 24741897609229) (lf 24741897609229)) (lf 1558297154224209946) (lf 3252619)) (node (node (lf 2214731785) (lf 909801896485748744) (lf 2214731785) (lf 2214731785)) (lf 11437512780695877238806) (lf 8781695141208057757862) (lf 126454038577176)) (node (node (lf 85232590831888008332066826) (lf 8191291194421656813580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6912794691) (lf 3080313) (lf 8634058105779951190060)) (node (node (lf 125905692565667) (lf 7305658335394219212826) (lf 125905692565667) (lf 125905692565667)) (lf 6510223437) (lf 3522871) (lf 12214796342))) (node (node (node (lf 1237127) (lf 963882476886474828) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 122060287705182) (lf 3154468903) (lf 3154468903)) (lf 14967070927) (lf 83571944194072)) (node (node (lf 1812111379) (lf 972865489569316872) (lf 1812111379) (lf 1812111379)) (lf 101717040857240) (lf 130857655943338) (lf 98966515908636)) (node (node (lf 10738704538) (lf 936838887815544852) (lf 10738704538) (lf 10738704538)) (lf 58829174300739) (lf 3350935) (lf 12080382004)) (node (node (lf 56628540203047) (lf 7674638256163890004000) (lf 56628540203047) (lf 56628540203047)) (lf 14430150867) (lf 3342673) (lf 116560715481146))) (node (node (node (lf 1663115) (lf 116556286525524) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 1071975472529522768) (lf 11879686289) (lf 11879686289)) (lf 15369789603) (lf 13690830855)) (node (node (lf 83418980732527781374738436) (lf 972891877848776712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1423169371576303644) (lf 62129856716849) (lf 8412679153700431380508)) (node (node (lf 10625473221738958618640) (lf 127557308121108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8634058124478159274122) (lf 3293455) (lf 8634031088580233429044)) (node (node (lf 12416491657) (lf 936849888569327652) (lf 12416491657) (lf 12416491657)) (lf 14497259730) (lf 3342687) (lf 981886979791339578)))) (node (node (node (node (lf 1335429) (lf 14362083414) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 1044943976341749798) (lf 102816082649251) (lf 102816082649251)) (lf 119311441764505) (lf 3285391)) (node (node (lf 1187975) (lf 128650914431082) (lf 1187975) (lf 1187975)) (lf 101716973740197) (lf 65427854647335) (lf 1026940570868416602)) (node (node (lf 1261025489527685140) (lf 7305703363693911605260) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 15369674947) (lf 7986798679) (lf 119858310889516)) (node (node (lf 1351717) (lf 127555698081814) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 3162407) (lf 7527109351664846848054))) (node (node (node (lf 2483200005) (lf 983136) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 972886382974910512) (lf 97318390292645) (lf 97318390292645)) (lf 122060489244826) (lf 3449251)) (node (node (lf 5436088337) (lf 5903633718300100444168) (lf 5436088337) (lf 5436088337)) (lf 105015777091735) (lf 15638249700) (lf 918817893310365720)) (node (node (lf 120409073868947) (lf 101165136265236) (lf 120409073868947) (lf 120409073868947)) (lf 98531217821735768159698950) (lf 1958111) (lf 6863008549512073887796)) (node (node (lf 15369347237) (lf 909828290133966874) (lf 15369347237) (lf 15369347237)) (lf 7583965201) (lf 3227975) (lf 8043744286519220420662))) (node (node (node (lf 1677795333) (lf 963882478497087564) (lf 1677795333) (lf 1677795333)) (node (lf 11879702699) (lf 7453376422963449479230) (lf 11879702699) (lf 11879702699)) (lf 193520556818512) (lf 1026915282100977708)) (node (node (lf 10403111059) (lf 828753600028393480) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 62129856929895) (lf 102265050841116)) (node (node (lf 2214846491) (lf 891809487940616212) (lf 2214846491) (lf 2214846491)) (lf 99740291179273090748661770) (lf 3178761) (lf 12080513076)) (node (node (lf 12282355879) (lf 999900283084193824) (lf 12282355879) (lf 12282355879)) (lf 14698602707) (lf 3473749) (lf 125356808634426))) (node (node (node (lf 81000834017446539126980612) (lf 117655261151318) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 3959873587) (lf 15772442819) (lf 14228217940)) (node (node (lf 84022336846697872777953286) (lf 891789696731086860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819325103) (lf 202317723467824) (lf 6715425585324827770924)) (node (node (lf 10805805200) (lf 828750302432985110) (lf 10805805200) (lf 10805805200)) (lf 182524299550732) (lf 3293461) (lf 8412679166894570913844)) (node (node (lf 15637881009) (lf 972886382169604132) (lf 15637881009) (lf 15637881009)) (lf 12618104422856248672326) (lf 3473761) (lf 119860458373196)))) (node (node (node (node (lf 1597575) (lf 14362214486) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 127557845696550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14564376728) (lf 3441009)) (node (node (lf 1433735) (lf 1044912088490803208) (lf 1433735) (lf 1433735)) (lf 12148162724) (lf 128108608643239) (lf 7526974227183351070744)) (node (node (lf 119309428007063) (lf 118759604977676) (lf 119309428007063) (lf 119309428007063)) (lf 15369674885) (lf 2023639) (lf 128654404042796)) (node (node (lf 10773132750418740527108) (lf 1044943975268007958) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040714443) (lf 3162411) (lf 116560447045686))) (node (node (node (lf 1155205) (lf 15301804132) (lf 1155205) (lf 1155205)) (node (lf 792728653582860428) (lf 936857586492899398) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332690034775) (lf 3187075)) (node (node (lf 11879456909) (lf 1044917586049024008) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925142) (lf 1630363545429098538) (lf 963853891194765336)) (node (node (lf 8043618171440365453450) (lf 127553415331860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1035941177349128326) (lf 16577716415) (lf 819754094670823476)) (node (node (lf 99517413499013) (lf 127557845598234) (lf 99517413499013) (lf 99517413499013)) (lf 114912791199888) (lf 3457353) (lf 963870383869182006))) (node (node (node (lf 684626317392527492) (lf 1053954470105055308) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226795) (lf 972891882009526342) (lf 12819226795) (lf 12819226795)) (lf 6913040483) (lf 981883683873701940)) (node (node (lf 945853788618670227) (lf 891813890416492552) (lf 945853788618670227) (lf 945853788618670227)) (lf 104466155389082) (lf 13503516619794991923246) (lf 117658213859356)) (node (node (lf 2080595991) (lf 936853181466918932) (lf 2080595991) (lf 2080595991)) (lf 129206375243971) (lf 3293449) (lf 918833286473154612)) (node (node (lf 12416508069) (lf 1044949473497317408) (lf 12416508069) (lf 12416508069)) (lf 14698569875) (lf 3490135) (lf 12483231802))) (node (node (node (lf 112711552868493) (lf 1053959968602800214) (lf 112711552868493) (lf 112711552868493)) (lf 12148170899) (lf 23891583074) (lf 1106016)) (node (node (lf 118209782161559) (lf 7674521151578461880332) (lf 118209782161559) (lf 118209782161559)) (lf 11880144581317376917571) (lf 1666396739890462770) (lf 8412526040109193527340)) (node (node (lf 2886000675) (lf 1044923084546768918) (lf 2886000675) (lf 2886000675)) (lf 114362968260748) (lf 3277079) (lf 981883681256456244)) (node (node (lf 1044936280432230564) (lf 972870989140803622) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 119311441748119) (lf 3391845) (lf 128656551526476))))) (node (node (node (node (node (lf 286731) (lf 14227865684) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 999900283486847014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 135804653068487) (lf 3408231)) (node (node (lf 6346382602072256233604) (lf 119854821408858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12550824083) (lf 15638241507) (lf 15704342535)) (node (node (lf 963870386017198214) (lf 972867688861040652) (lf 963870386017198214) (lf 963870386017198214)) (lf 13624729795) (lf 1859763) (lf 819749696624312364)) (node (node (lf 15235063971) (lf 7305658333195195957270) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3178785) (lf 98963563479092))) (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (node (lf 3288703019) (lf 7453376411968333201450) (lf 3288703019) (lf 3288703019)) (lf 52232909840411) (lf 3424627)) (node (node (lf 2214731789) (lf 792708304429285384) (lf 2214731789) (lf 2214731789)) (lf 65424633159703) (lf 135805189808295) (lf 102264782405656)) (node (node (lf 972878684850667656) (lf 7674737324360576057356) (lf 972878684850667656) (lf 972878684850667656)) (lf 125358554316932) (lf 25233924214) (lf 8412679162496524402732)) (node (node (lf 12148056227) (lf 127557845565462) (lf 12148056227) (lf 12148056227)) (lf 1712209) (lf 3309873) (lf 126456051843126))) (node (node (node (lf 319495) (lf 15704457322) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 127556906319946) (lf 3288719399) (lf 3288719399)) (lf 12913153249393488019486) (lf 117656804573195)) (node (node (lf 14027071633) (lf 6493974564656153624584) (lf 14027071633) (lf 14027071633)) (lf 101717107974297) (lf 129207851638955) (lf 1053925883742339096)) (node (node (lf 18143888187405) (lf 118757993480212) (lf 18143888187405) (lf 18143888187405)) (lf 22012362760) (lf 3227907) (lf 116560312827956)) (node (node (lf 1368103) (lf 7305676353091263610912) (lf 1368103) (lf 1368103)) (lf 6107603027) (lf 3457357) (lf 1035927977370370102))) (node (node (node (lf 1155211) (lf 1026937271326900308) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879504) (lf 127557845991498) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15504023779) (lf 12214255627)) (node (node (lf 46730922074117) (lf 7674701293364533772296) (lf 46730922074117) (lf 46730922074117)) (lf 434221) (lf 16040911055) (lf 128653330300956)) (node (node (lf 53328528793625) (lf 936859778536783892) (lf 53328528793625) (lf 53328528793625)) (lf 8634004080183119200394) (lf 3211535) (lf 8043735278220454035508)) (node (node (lf 15637880999) (lf 972870989006585892) (lf 15637880999) (lf 15637880999)) (lf 186922681647124) (lf 3490139) (lf 954865383100809274)))) (node (node (node (node (lf 1106053) (lf 14227996756) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 7453376409769309945894) (lf 102815948431523) (lf 102815948431523)) (lf 9076770979996205891734) (lf 3441003)) (node (node (lf 647215) (lf 128650914381920) (lf 647215) (lf 647215)) (lf 3557187605) (lf 1892455) (lf 1138808)) (node (node (lf 13745439023113) (lf 7305676342096147333132) (lf 13745439023113) (lf 13745439023113)) (lf 15235375299) (lf 8121147495) (lf 112161729380396)) (node (node (lf 12013887651) (lf 891813891356016662) (lf 12013887651) (lf 12013887651)) (lf 7449862223) (lf 3227941) (lf 1053941276368257076))) (node (node (node (lf 1409359877) (lf 15435874400) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 118759605272624) (lf 3288703013) (lf 3288703013)) (lf 1558295504352788506) (lf 3375481)) (node (node (lf 3288473609) (lf 936823494652624904) (lf 3288473609) (lf 3288473609)) (lf 105015777091763) (lf 9076870068535266164902) (lf 128653061865496)) (node (node (lf 102814874558611) (lf 1044949472155140108) (lf 102814874558611) (lf 102814874558611)) (lf 5839118407) (lf 2023663) (lf 981879284820557868)) (node (node (lf 125906229436579) (lf 828759098794573850) (lf 125906229436579) (lf 125906229436579)) (lf 7583965261) (lf 3277117) (lf 918834387058524214))) (node (node (node (lf 1368199) (lf 8412679180088710447180) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 15571026104) (lf 4228243499) (lf 4228243499)) (lf 14967038159) (lf 83571944390680)) (node (node (lf 1812127763) (lf 8191075019440519381000) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 129207784521898) (lf 810733702887145500)) (node (node (lf 87971467575436) (lf 118758261948436) (lf 87971467575436) (lf 87971467575436)) (lf 58829979639883) (lf 3482023) (lf 125356405981236)) (node (node (lf 10846928735012479320070) (lf 891813892027105312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14698586323) (lf 3375445) (lf 117660227125306))) (node (node (node (lf 1155085) (lf 8412697199984778100822) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 127558248759390) (lf 97318457409680) (lf 97318457409680)) (lf 15772475619) (lf 13690830859)) (node (node (lf 30238247673875) (lf 8191291192222633558024) (lf 30238247673875) (lf 30238247673875)) (lf 1564735) (lf 202317723713616) (lf 963856090218020892)) (node (node (lf 10625756950164884619280) (lf 1071971067906097172) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1679437) (lf 3326223) (lf 954862084565925940)) (node (node (lf 15637880997) (lf 118759605174308) (lf 15637880997) (lf 15637880997)) (lf 1761367) (lf 3375457) (lf 981886980865081402)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 7674755353052736733222) (lf 129205167055019) (lf 129205167055019)) (lf 14564376788) (lf 3309935)) (node (node (lf 1433745) (lf 630578715964833800) (lf 1433745) (lf 1433745)) (lf 101167217918116) (lf 13208400242012121219142) (lf 126452897726560)) (node (node (lf 1261021641035644936) (lf 972874285930905612) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 15369674957) (lf 7986798647) (lf 11543511084)) (node (node (lf 55528357404707) (lf 7674701301061115166742) (lf 55528357404707) (lf 55528357404707)) (lf 16040730831) (lf 3211559) (lf 837769592691966006))) (node (node (node (lf 9463472261) (lf 126459138850916) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 7674755358550294872112) (lf 97318390292621) (lf 97318390292621)) (lf 122060489179290) (lf 3473785)) (node (node (lf 5436219409) (lf 828744803935240200) (lf 5436219409) (lf 5436219409)) (lf 105015642841239) (lf 1925227) (lf 918817894384107544)) (node (node (lf 837755303000948874) (lf 891795194289242132) (lf 837755303000948874) (lf 837755303000948874)) (lf 127008023044291) (lf 1958079) (lf 100067638165556)) (node (node (lf 12148056197) (lf 7453376403172240179226) (lf 12148056197) (lf 12148056197)) (lf 62128917192721) (lf 3260743) (lf 963870382258569270))) (node (node (node (lf 1677860873) (lf 981896876469731404) (lf 1677860873) (lf 1677860873)) (node (lf 11879702695) (lf 7674737351848366751806) (lf 11879702695) (lf 11879702695)) (lf 193520556818464) (lf 12080021511)) (node (node (lf 14161207443) (lf 7674593206973476683784) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 62129856929871) (lf 837755300651417628)) (node (node (lf 2214846487) (lf 936845484885409812) (lf 2214846487) (lf 2214846487)) (lf 120410416455883) (lf 3211529) (lf 12080578612)) (node (node (lf 15503646887) (lf 7305766425083811184672) (lf 15503646887) (lf 15503646887)) (lf 14430134467) (lf 3490133) (lf 126456320278586))) (node (node (node (lf 95117487743109) (lf 117655798022230) (lf 95117487743109) (lf 95117487743109)) (lf 12282405043) (lf 15772442787) (lf 14362001415)) (node (node (lf 84023517438318590189256710) (lf 936825693675880460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819292335) (lf 974947) (lf 98967589650476)) (node (node (lf 10805772432) (lf 7305631311597431685142) (lf 10805772432) (lf 10805772432)) (lf 14027432139) (lf 3162391) (lf 8634040095779488186420)) (node (node (lf 15637815433) (lf 1044943976207532068) (lf 15637815433) (lf 15637815433)) (lf 12618104422856248672278) (lf 3490145) (lf 13690994764)))) (node (node (node (node (lf 1204363) (lf 14362280022) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 7305703380186586021930) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14564360344) (lf 3457393)) (node (node (lf 1695879) (lf 675614712372822024) (lf 1695879) (lf 1695879)) (lf 12349513892) (lf 128108608413863) (lf 702645112269930520)) (node (node (lf 119307817394313) (lf 127555697999884) (lf 119307817394313) (lf 119307817394313)) (lf 125358554316994) (lf 2023607) (lf 11543642156)) (node (node (lf 10773348927599370608674) (lf 7674755344256643710998) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 14966972615) (lf 3244331) (lf 117659958689846))) (node (node (node (lf 1351813) (lf 128658296356966) (lf 1351813) (lf 1351813)) (node (lf 96768634470564) (lf 118760544862278) (lf 96768634470564) (lf 96768634470564)) (lf 53332690034767) (lf 3219847)) (node (node (lf 14026940557) (lf 5903651732698609958920) (lf 14026940557) (lf 14026940557)) (lf 9076626847213796245654) (lf 1630361895557480490) (lf 981868289704280088)) (node (node (lf 981886983751221386) (lf 891797393312530452) (lf 981886983751221386) (lf 981886983751221386)) (lf 1035945575395639430) (lf 16040845503) (lf 8633895980591412068404)) (node (node (lf 125906229502117) (lf 7305649331493499338784) (lf 125906229502117) (lf 125906229502117)) (lf 14027440272) (lf 3490121) (lf 981884781841825846))) (node (node (node (lf 106507) (lf 112158239883340) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 999917877820375110) (lf 16040452267) (lf 16040452267)) (lf 7181475939) (lf 98965106982964)) (node (node (lf 29138736029715) (lf 936849886690279432) (lf 29138736029715) (lf 29138736029715)) (lf 102816283967642) (lf 16040943847) (lf 119857237147676)) (node (node (lf 4228112407) (lf 909835981346619412) (lf 4228112407) (lf 4228112407)) (lf 129207314784459) (lf 3178765) (lf 8412634130898297126964)) (node (node (lf 11208532105) (lf 127557845647392) (lf 11208532105) (lf 11208532105)) (lf 8043744303020015894674) (lf 3359067) (lf 7822338323837052616762))) (node (node (node (lf 95118293049477) (lf 117655798153302) (lf 95118293049477) (lf 95118293049477)) (lf 12550856883) (lf 195719848542244) (lf 15301640199)) (node (node (lf 118209782145171) (lf 7305604284502109274124) (lf 118209782145171) (lf 118209782145171)) (lf 1630403) (lf 2023651) (lf 8633886968994110799916)) (node (node (lf 3422871587) (lf 828752501456273430) (lf 3422871587) (lf 3422871587)) (lf 1695823) (lf 3293463) (lf 8634058110177997701172)) (node (node (lf 1044931881714614408) (lf 7305703377987562766374) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 122610110881991) (lf 3424613) (lf 13691125836))))) (node (node (node (node (node (lf 548875) (lf 125358553464916) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 127555698212902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798002144061571270) (lf 3457383)) (node (node (lf 7526974222789667537028) (lf 125351842578528) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 6863008549520194945170) (lf 15369789605) (lf 15704342539)) (node (node (lf 963870385950048390) (lf 828753600296828940) (lf 963870385950048390) (lf 963870385950048390)) (lf 14161600707) (lf 1728691) (lf 8412535047308448284716)) (node (node (lf 11476983971) (lf 7674593214670058078230) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3211553) (lf 98964100350004))) (node (node (node (lf 7158066364012550996100) (lf 14630649946) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 7674737340853250474026) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224275530) (lf 3473779)) (node (node (lf 3288473613) (lf 101164196724744) (lf 3288473613) (lf 3288473613)) (lf 11437512784544503578662) (lf 9076870068535266394310) (lf 116558433779736)) (node (node (lf 972878685320454280) (lf 972886380558991372) (lf 972878685320454280) (lf 972878685320454280)) (lf 1630279) (lf 25233924214) (lf 981879283209945132)) (node (node (lf 15369281699) (lf 7305631313796454940698) (lf 15369281699) (lf 15369281699)) (lf 6510223439) (lf 3391797) (lf 128655075131446))) (node (node (node (lf 581639) (lf 983152) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 118761215950928) (lf 4228259887) (lf 4228259887)) (lf 122610245099727) (lf 9060483083)) (node (node (lf 14027202705) (lf 828750301493461000) (lf 14027202705) (lf 14027202705)) (lf 12416639129) (lf 130857656139978) (lf 83570937692184)) (node (node (lf 2214830101) (lf 127554086502420) (lf 2214830101) (lf 2214830101)) (lf 1663051) (lf 3293443) (lf 117659824472116)) (node (node (lf 30239724199971) (lf 828759099197227040) (lf 30239724199971) (lf 30239724199971)) (lf 6107619411) (lf 3490125) (lf 100063612108854))) (node (node (node (lf 1269899) (lf 1035944470581657684) (lf 1269899) (lf 1269899)) (node (lf 1369155862660497424) (lf 999917878491463760) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 15772459235) (lf 12214951990)) (node (node (lf 46732801155093) (lf 7674737322161552801800) (lf 46732801155093) (lf 46732801155093)) (lf 434205) (lf 16040911023) (lf 10469900316)) (node (node (lf 53328528777241) (lf 118761215098900) (lf 53328528777241) (lf 53328528777241)) (lf 8634058124478226456714) (lf 3244303) (lf 954862083492184116)) (node (node (lf 12416589989) (lf 7674638258362913259556) (lf 12416589989) (lf 12416589989)) (lf 22817710100) (lf 3162463) (lf 8412679170193105797178)))) (node (node (node (node (lf 1138821) (lf 14228062292) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 7674737338654227218470) (lf 129204227498147) (lf 129204227498147)) (lf 9076798002144061472918) (lf 3457387)) (node (node (lf 81605370723245044590002182) (lf 8053981280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3557072917) (lf 56631493189671) (lf 117656804655190)) (node (node (lf 18143619768329) (lf 972870987395973132) (lf 18143619768329) (lf 18143619768329)) (lf 14295867587) (lf 8121147479) (lf 116559775957036)) (node (node (lf 15235113123) (lf 936849887629803542) (lf 15235113123) (lf 15235113123)) (lf 14027448523) (lf 3260709) (lf 1053941276905127988))) (node (node (node (lf 2483101701) (lf 15704342624) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 7305766433879904206896) (lf 26941055082509) (lf 26941055082509)) (lf 122610245001371) (lf 3408249)) (node (node (lf 5435957257) (lf 118756382769160) (lf 5435957257) (lf 5435957257)) (lf 101717107957911) (lf 9076870067985174806694) (lf 10201464856)) (node (node (lf 120407060603027) (lf 8781587004781436207116) (lf 120407060603027) (lf 120407060603027)) (lf 6912860231) (lf 2023647) (lf 94566053838892)) (node (node (lf 12148121765) (lf 7305703371390492999706) (lf 12148121765) (lf 12148121765)) (lf 62128917192781) (lf 3350935) (lf 954863184077553718))) (node (node (node (lf 1630343) (lf 8634040108973627719756) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 130856380727406) (lf 4228243495) (lf 4228243495)) (lf 122610177982670) (lf 10469212167)) (node (node (lf 3422740499) (lf 1044923083607244808) (lf 3422740499) (lf 3422740499)) (lf 105015911276715) (lf 1071985919098699946) (lf 100066027552796)) (node (node (lf 10537353356) (lf 891803990382395412) (lf 10537353356) (lf 10537353356)) (lf 58829979607107) (lf 3514795) (lf 126455917625396)) (node (node (lf 10847144907794593103878) (lf 936849888300892192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295916739) (lf 3391829) (lf 119859250413626))) (node (node (node (lf 80999653353768227677749252) (lf 981902374564741206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1466419) (lf 15504007363) (lf 14227767303)) (node (node (lf 30238650343447) (lf 1044949471886704648) (lf 30238650343447) (lf 30238650343447)) (lf 105015911309487) (lf 202317723713584) (lf 981870488727535644)) (node (node (lf 88521223381137) (lf 15571025940) (lf 88521223381137) (lf 88521223381137)) (lf 182524299550794) (lf 3178773) (lf 954862085102796852)) (node (node (lf 15637717129) (lf 7305766427282834440228) (lf 15637717129) (lf 15637717129)) (lf 52232641372183) (lf 3408225) (lf 116561923440716)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 972891879862042662) (lf 129205167022243) (lf 129205167022243)) (lf 119311374647448) (lf 3375473)) (node (node (lf 1695889) (lf 5903588682303826657288) (lf 1695889) (lf 1695889)) (lf 12349513906) (lf 13208400242012121219110) (lf 9060614240)) (node (node (lf 101715631349911) (lf 891813890684928012) (lf 101715631349911) (lf 101715631349911)) (lf 14295867525) (lf 7986667575) (lf 125355869110316)) (node (node (lf 55528894275619) (lf 7674737329858134196246) (lf 55528894275619) (lf 55528894275619)) (lf 13893198023) (lf 3227943) (lf 837769594302578742))) (node (node (node (lf 1122437) (lf 128658162139236) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 1044949474571059248) (lf 95119232770189) (lf 95119232770189)) (lf 120410617757850) (lf 3506553)) (node (node (lf 9731940489) (lf 7674521149379438624776) (lf 9731940489) (lf 9731940489)) (lf 7010591510958326464662) (lf 61030076604459) (lf 918817894920978456)) (node (node (lf 981870491076804746) (lf 936831191234035732) (lf 981870491076804746) (lf 981870491076804746)) (lf 127008023109831) (lf 1827007) (lf 7527091336166825705524)) (node (node (lf 15369412773) (lf 7674737332057157451802) (lf 15369412773) (lf 15369412773)) (lf 101553901350691461298487312) (lf 3293511) (lf 8486466144289054965814))) (node (node (node (lf 9739988966106397196292) (lf 981896877006602316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040468655) (lf 972891881472655422) (lf 16040468655) (lf 16040468655)) (lf 193520556703776) (lf 12080021515)) (node (node (lf 12013756563) (lf 972870987127537672) (lf 12013756563) (lf 12013756563)) (lf 104466155454634) (lf 62129856929839) (lf 112160655638556)) (node (node (lf 4228128799) (lf 114361557975060) (lf 4228128799) (lf 4228128799)) (lf 129206509478091) (lf 3227913) (lf 7822338320538517733428)) (node (node (lf 8486322024707295297670) (lf 1044943975939096608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134419) (lf 3359063) (lf 128655343566906))) (node (node (node (lf 95118293082253) (lf 8634103164865969160278) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 8634112179769926238370) (lf 14362001419)) (node (node (lf 84023517546408279781031942) (lf 828744804203675660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015844192430) (lf 811091) (lf 7896017206044386557996)) (node (node (lf 2617548835) (lf 7674566193072293806102) (lf 2617548835) (lf 2617548835)) (lf 13758980237) (lf 3211543) (lf 963869283820683316)) (node (node (lf 15637880969) (lf 1044949473765752868) (lf 15637880969) (lf 15637880969)) (lf 12618104419007622332438) (lf 3514795) (lf 125358016593996)))) (node (node (node (node (lf 1335435) (lf 14630518874) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 972874287944171562) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1794139) (lf 3482023)) (node (node (lf 1695919) (lf 720650709317615624) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 131407143526599) (lf 702645112806801432)) (node (node (lf 119309428072601) (lf 1071957875780075532) (lf 119309428072601) (lf 119309428072601)) (lf 116561924341892) (lf 16577781975) (lf 11543707692)) (node (node (lf 10773348923200854310916) (lf 972891878788300822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040714439) (lf 3178801) (lf 119858981978166))) (node (node (node (lf 1105927) (lf 15435956326) (lf 1105927) (lf 1105927)) (node (lf 96768634470540) (lf 127556637884486) (lf 96768634470540) (lf 96768634470540)) (lf 53332690001999) (lf 3416479)) (node (node (lf 10805715081) (lf 7674539163777948139528) (lf 10805715081) (lf 10805715081)) (lf 9076653869361651826838) (lf 131407411962059) (lf 83570400690200)) (node (node (lf 1286173) (lf 101165807435796) (lf 1286173) (lf 1286173)) (lf 1035945575865442438) (lf 135255903944894) (lf 102266661453876)) (node (node (lf 125905692565637) (lf 7674584212968361459744) (lf 125905692565637) (lf 125905692565637)) (lf 14027423888) (lf 3162443) (lf 981884782378696758))) (node (node (node (lf 221195) (lf 112158240014412) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 127557845958726) (lf 16040452263) (lf 16040452263)) (lf 6778806339) (lf 98965375418420)) (node (node (lf 46730922074131) (lf 118759604944904) (lf 46730922074131) (lf 46730922074131)) (lf 483381) (lf 131407411994831) (lf 10469769244)) (node (node (lf 6375596055) (lf 936857579513495572) (lf 6375596055) (lf 6375596055)) (lf 129207314800843) (lf 3195149) (lf 918833287546896436)) (node (node (lf 12416589991) (lf 7305658340891777351716) (lf 12416589991) (lf 12416589991)) (lf 1744981) (lf 3391835) (lf 7896125300132025040954))) (node (node (node (lf 112710479093893) (lf 1026940568519573594) (lf 112710479093893) (lf 112710479093893)) (lf 12282388643) (lf 195719848542244) (lf 15301927012)) (node (node (lf 819738705199775878) (lf 7305631306099873546252) (lf 819738705199775878) (lf 819738705199775878)) (lf 1663171) (lf 2023635) (lf 6863008545114027376684)) (node (node (lf 6644097059) (lf 7305649325995941199894) (lf 6644097059) (lf 6644097059)) (lf 5436465227) (lf 3490073) (lf 981883682330198068)) (node (node (lf 1044936279761125512) (lf 891813892429758502) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 122610110881943) (lf 3457381) (lf 13691191372))))))
set_option maxRecDepth 524288 in
private def p19542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49e07f810707fe049a591c08302992b6623a8ad8963b11dc284430786120c1c2844b1786060c7a1c8c39106752c1e30485e1084d2bde1e2842695eb09d414a459d814600ac020420782f2081c2ce819e95e7030402d4af188da13322d6c54d0b59161e2af858695df0c0c19142fb85f616b2572c46709992b8e05c83bc95b700941904a8b8b0a154c2cd8225040d29ee11080888c77089c015863a8c830e7c545463f89120c8a31ec5db09f518ee1038b05008118ce571804086070c0c18085088b3b16342ce42bf8b2e073215bc2b70a020afa047c0b5011d18ae02e8af08c53017457b4627808a2b6a312c15515dd1026204840a8c430e2457a461f82aa2c7230ac04f162d15f60aa8af286a705542be405780ba2c1a020c04100ad073602281cc80e70174039420780c2081a095c05f025501be02e806e8667018c1a94047808e0cca07bc04301ed03d602180f481e7010c079435180c60d42038c05d00e1184e1d7836e8c1f29ec37346098c6618922ecc6330bb117f631985fc8b8318fc2e045458c5615122c6c62b0b1917de31d8ae48a8318ec2a045bf8c7616fa2fac5f70be917962fb85e48bb717dc2ed45d58bee17522e3c5f70b8d16f62fb85bc85f7187c17d46078c3e183a301c61f0c0d171630f85c48b77187c2dd45ff8c3e17fa2a3c6410a8d17ae32086088bd3190430145af8b5e17aa2d8c5e90c2916462f4859085d7184c17545438c7a150a2c5c63d0b1513ee31484fa8b5b189c27d45478c4213ea17dc5b105f50bae2d682ea8017151c00545458a8a002a2a1c543001515062a0800a956b01a455a4aaf80d22aba558c06915610d8e035836281130194044436580d60d921b4c06b06d1075e02681d6843f01a410f421980d2086210dc06904352a1e0348a86843b01a410e433b809e0cea07fc04b01fd04160258104820f012c083408780ca021a042c0650109040e02581028203012c080413780ce04da09ac067026904ee033813a867b013c19e433f809e0cfa19cc04f06712a761828a9c95f700dc08e4a77809a29da56cc473004d16160568afa8ac702e40ba416d806a012456c408f811e11442b1863b0b0a05b2590c0c507792c7e1e984368007057400145818c76160258ec0c9021603ca07cc0f901b52c6e1ce84ae839f01140e74b1985c21b4a02dc04900b5023e05a8383011d2c5e063839101412c560638b138726028257bcaf700e52c4616382b8961f08841324605892a188c3024b0d80d2094c050436780d60d9a2d2c08f0b4a03d21b5c06b06d52c2e026825501412c261518002960f00ac0394b058aae16722b6c56d011d2bce020810f01e92b962b1808e95b72b6c0e746238c7e188c27d4599808200bc02b457d821e02ac1228003808215f42f48599039a00240018ae48afb01042ad857d15e52bae005808f15d6150a57bcaf7011d15962b2808e8b1316240b54b038aae158257cc3c7087610a2102c0610409172e16f87d68473019405d823915f1152e2a585ca8a9f153c2ea45df8c7e177a318c6330c6115ae2b5808e8b9f18fc2e74395872a0282580c04b056603fa2cdc63b0b35165e31585968b1316242abc62b0aad2bee0228afa95ff010c04785a501ed2bf6062817495f700b402b455f8c7a157a57cc03901092bde2b1863b0ab9152e047854b0ad9159e2b3808e8b6718ac2d94af585f20fbc1994af380ae00040794af180de09942af863d0b4115a62b4808e8af318ac2bc45a58af218ac2b345698ad215ec07945498a9216922bac63b0ae92bbe021802f0156043c576c0570c3b023c30e85528b2718ec2c945838c7a160a575c63d0ac92ba60588ae782d6023c30e85848273019c09c4ae581e6015c571c5750c76154a2b8c63d0ae12b86058859e953701ac54d4adf8a92166256ecaa50821182e31f860a95b7166404785490ad504f603380d30279167e132808f0b3e187631d85628a9b153430e4ad9816e016a56bc067027916ae205840d073a2a2a2a8c3b11559062e2a885aa831306240c5850895ab1754294854f8a9e18da569c0fb05792b4628685248b4f18fc2d34acf8a260cc41f94acd84ea0a5a2d4c6410b512b2e0b1814a95930f1c2144ac78796104c1f54ac585922b0e13b8296958303c415446258c4a13ea2e8c6330ba12afe06b85088aff153c2bf45cd8b9a177632085dc957b13ec2f086330c492aee1f985cd0baf19042eb4ab985b20b6c141821a956f00840118476956b063c12e821a9567145c07883f49563096c10c4aaf84b2086a556c525077f114c31886330be10ee61dc8097077d2aae1e183e095530044011831e8307060c0c082dc954f0b6416e80690302096c10d4a8d860a2a32552c06b072e0c141b545b58b6a15ee309857a954709dc14a4aa1813202740134a9f8306061428444098a3e1024027839706752a76027839706712a6e1cc836a9533047c20e4a9789fa140c2054a958a3621d208ec0bf0092047402d45e78c76179a549c09302e52a461c983bc951f030c1364a8d80d60e5c1b1440f881e13fc2044a8b809e0bf419d4a89838206b40134a87830e0862542c52708fa2a0e31785fb8c7e17ea540c349085929fe288852894fb1b9c17187d894f70ba438e4a79879e0f440134a77830e09640eb4a7588760f1c2134a73875629ba538c3ad07622172537c3310685) (ReplayFast.packedGroup 6 0x24d40af8383015e01344a7803f011e259c2b385570b1a165c0d084b3091a07b40e781771291068623c8489129200bc0bb859903420734084864785120a7c165408f809e01244548963187a0e0c02589350036003449e8941011e0c8424486470c4a2522047c04f009624d402488a9021e30f40af80af087200fc04788f306ee25742188389079a154c31f85991291023e027804b126a0124454810f187a057c01f805d011e254a49ec41f009e01244548963187a012c49a815f070602bc01f811f127a15b42d7844307da106a49ec093009e003402e806300be23cc4ae893d029230fe1bb8086987b0134027894f048a254e0f9895292cf0274027805d00c623cc5fd895c8a9f153c1f04961981a2582322c38b007e057c1f78645000302b412285f70b4a154c000804092c3013c61e89610682259a61ec049115d30e61a08a46986f30dc61c4c3b88a20fbc3474c1384c607cc61c8c37182530e602488f0986f0d0453445ab8a4616aa609c04f14be07cc51945a18b161682197c24502ee08bc3148073065e15842cb81ce981314746094a11939e0d044e6496d809e013450849698a4a18d42dd8342914b012402688a3048a05fe0f988a482fb05fc0be854692b714942a3862c9287027404980490cf6250c1de88ac892714ac326448f88ca122a076c50309fa1032068c52b068a16f431b40cf848a00fc2b2856b1812150c56f8493091e033c06881cd0a8e03b431685250c99250e33d809d0126250c256c3bd12d512ae25684fd0955250e33d809d0126013c4a183bd12bd250e4d3867b181a250c4a5c1ed1295250e619896712d201344a88245015a05dc0258937186a250c60a81550b322c242a9895b0b2614f40e7849112d930d60498c22986707cc4aa4c31877e14aa4d3c67b013a024c1de89568c7f006c006863e91fb23f44d3814311fd23f60a2814111f930be2958c2d8a9e2aaa615c04f009625d40868940985311745f9852a984f116423d4c2586ba131a611c11f02e9306e28d8c1a927f024c0848175127d1a262d286450826190a33dc67b07621a22610c0491161307e29e82c0983b01244674a6b88b611ea49fc04b009224fa076c0ef01da2baa52bc04f0096267c52d82a30922295c29e8a6a9837013c02583cb081924fe499893f114e012c02488b5821622d249fc04b126601244634933927e043c0888932927f24fc0868972983322dc08588ac982f04c40a5493b821e044449d4c15821e044449b4c13809a012c178827d058130465b88b568c7b144c31e8ace981f0f0c56784530bae17b2606c09d01260ef2605c0e7170130261228626980f140c2838190980b05dc128c251039d300e550833a98030e7c19d44cf88da133a5ffc097023205d25fec4df08da129a5fdc37717f30bfc1b14bf786aa111a25fc39b097e0c341b24bf58c0e178a5f9c62f17e317ec23d4bef8796148c2844bed88ba11ea162c2c515992fae1e9843116f21042240c4f709012fa61b785c70c012f9e233820b09912f96291840697c709ec14d4be189a6118425c4bdf810608fa578c06b00d22bc25eec26309dd2f6e0328069037a09025ecc1af05392f5e1d684ec97ab01ac033843489f713ec5e9c5d507c12f461a484b8979f0d242134bcd878a0f8a5e5c06b00ce2f1a560c51715812f261a484bc978f0f3421b4bc580ca01a41204639835e0902154c5110552062e294818b0c712f0e31b8a7e97830ef41bd4b1f80d6019c58f4bbf80ca019c0a64bbd80ca019c0a74bbb807602222d5c0fb079616aa0c6c18d031e14225dcc283176f14240c782dc976b29d421d85df0bde11522a0c04502ee15021c4c063071217da5d9c0a70162225a0cdc17703352ec61698134975f030c050433f873e0cfa5d6c18104312eae1e284289753120c202ca830a4d0c261ea8405061214225d3c3d316a92e9622e8480974729dc0fe4ba1972e028403382dc973f13bc5cec54d0c692e6e02e85a497332c0c03746338c6603d25cbc06904b602825cac0d715ad2c162a185548b4b010c2d24205960a08125c9c227172305ec1024b8f807a009a275c46f0a421422133c4eb04cd2e36069810697170e7419f4b79872e2de25c4c2d304b60bda5c3c2d315612e1604181509707116c23e4b8187860f8a5bfc1af05292df6164829696f70f4c2194b79860a0cea192c5fd0c190c7618e801506492dde01d837705fe0c7a5bac3cd07d52dce13b82dc96e3173c2fd847b09ee0f825b7c5cf07c12db60de829a96d706f45b4c27705352d9e0418b658262053a5b1c0fb0a4610425b0c3cb07d52d7e29180fb05752d7610882dc96b7119c2634b5986ba10c25abc5ef08a52d56098843296a711ac0134b518c6e14a25a7c62f0a512d360d7829a969711ac234802696930f342184b47836e0a525a2c21109912d0e233848a9683084416b4b3f84ee0b5a59ec25d0302086a59dc06300ba2cca59cc06300c22c4a59bc525166b18c43064b33875e0dc2598c53b05b12cbe57c8b2d8bc22cae31885289627117425e442d878a10b22dbc51b0a7d161e02285b70b662b7c002c567000a073a0b5c16b0b0e01ba310c03b010d16d60628b1281ef010c1f786210b6a03da594c46d098d00d601a8086888f111c593c3d308612c96069813482bb057415180f29517092c0bd8a8a8c7702b4125817b0c75)) (q (ReplayFast.packedGroup 6 0xccc03980b3096a088410d8a2280c315540428c0d019e000402983410096263c06485710abe00b400d800d00e20c7c1ef806101d501c61b6837700e22462067c00100a60d04025898f0192013450085550ae2154c016803f00360034520806305f2150405989eb144218fc24483df064203ac09f80cf06f502160bf80490002012c09086430aa615d42aa8053068200b4026803f139e263c500861f02aa032407a8329065a02142a1417f8092000402581210aaa157c0298341005a027404983bb0c960db41bc82fb02fe10e41df849285f725cc04788f682ff0124000804b0242190c2a9857500a603240bf89d3054b057c1f780f482ff000406485530aea15540168053009a00fc2be861f02aa0ca41f7832d0a862814042c1c70bed01c60388061827e2a4a029c17f00c2013c04282fb00a628ca0a1c5550081014e17d800100a600b4027801b001a0d4c08680c902860a944b682450b0a154c2aa85930ae2162c0f689f302ee073c246837f064611e4116819e86ff0a8418a84b28543024c00d800d010e0c7c09f82a0854b013c52f4143809e297c1a9810d015a00b4027896d0b0a154c2aa85750abe162c0f689f3124e05dc00d800d028608bc1b6819f08f20c820a1c04f003201c403981430012088411382a513522e1c4f14353809e012c4cc434b813a2b8a17dcc3500c107361178177048a01bc2b0858d0b2e066c32381cc80df08bc03742a5809e012c4bf89ef0192057211cc1e7091502160f9804f186a297a030c04f00c2273404289c903e6275a042c001009e012c0308975019201344e080531856005c2c282450aa6166c2ba815d13aa08e409f808511fe23f45d88135138a0b345c940858002014c030804f047204fc615804d138216142ad8549048a02b4049800d161e021211cc04f009625d40648c2b009a27042c285530aea05744ea85550b1615c42af802d01d60f7c026804f138202b4049801b001a00644eb863f063e0c8c4de836d08f205dc038819f11fe08841118085138a2e1c0a54061981a018411c805300020444016804f009a012c33d8a0f132e28c406485850aa615542ba85710afa03ac1f683df082a296a150c3df01d508e633d8061181a014c000804f1476012c027899701920444055802d1826081602085530aaa15d42b8857d01d60fb41ef8414839302ac0204061981a014c00081110156024c027804d0096005c006813f028a05040308a0f132e24944db8155010a04d411082cd039208e411a89f1144e16640bb824b0409072600b8135059a012c0278997009a283c51883b30b0a2c242a98a550b362ec45c88a2680c300040a2813f00a60444055804f01260134025800d070601844c6898511f2266c042822103e626241d985850ab615241324061802e04fc0008053070604d40a2804f01260134006806113fe24245098087010a07cc1bb89fd141a018c1bf81c9019e0b4c4ef8a09048e18920e4c1f303da08f2030c1550002032409f801700a60e0c0a28111015600b4027803f0392245c49481f312260ecc2c283531612154c2aa82a5054224842ba8bb10afa24340308a8b016617dc1e4834b08c60bea0e4c0530002024c0068087010a0e2411c823502fe013c1db837703e60e9c4fa8a2900c607221dbc37f06ee0e9e02781f314b10e261c48093001a30fa1c4c3b3002e055409a81110156013c1db8389074e0ea434b43b780c2018c51282d31612294a1d9c04f002e0914127824b145e2ec450e438982aa0444055802d007e2bb21c1c141027e0444055804f01260134025803f001a23f44d589b112e226e4043815506ee26d40f9806306fe26bc2c282450c390726125862483430fcc2ed8b5082ff3034027867b147505ee5818584811f051404740cf8126003411b8084816701840bd8542815f00c4047c0a500e1014e04e8093077a0124027867b11cd011e5ce84ec801308bc03940078c6a14aa000c09d0126023c000800718420d041dd896a800f258400d800d00020c7c04789a712860274049804b0092001c0848413023e0eec004889d113e30ec4564009809a012c1a0893712a21914619400792c2106c006801b000225844d3831f07d2250c21c804f0096104429182cb128610e4027804b12c2006c0068001063e0fa420885010642122414d4001800e023c4a1804b00020fbc60689368003001c4a1808f0716269c026804b015e02cc606893712a2057c0bf88f506ee259417c81f312aa018c12280ad007e00042b3810900a616cc06780470012072457f417f981a0db461980a3005601344a8803f065e252a059c09d012612b2057c049181a22b2003c943011e0e2c4d38961009601241a0889d11620fbc0038315015e114454c889e815f012405988a5009622740af836d007e02bc0d080b502fd06862a583b6815f0ecc05740b380ba018c44a8377115502be02488a5009622740af803f0ada16bc2224007811e0d044d38049116222944b08943009622741f7815f009a228c1b6838b015e02cc1d984b3091a07b42c388a1008e05dc00386268167012445888a5009622740af809d007e30d444f80b3076e17242f383890bee110c455805d083e2fec44a40af92c2269c04780490682250c04984511846227a047c9a712c2250c049804f181a257c047845118462502047c04f009222a44b18c3d0096) (q (ReplayFast.packedGroup 6 0x61c12c821e854b0b7c3f442a184d6090a133c2e705be1b4a128c2e70dc9091636582e30e7d029e053862a847302d41334205882616aa07bc15f01ed01be287806e83d3030c0ba419b805e066a02bc0a300ad07262608ab4838f0964543417f85fe0d920bdc131086905ae098815d8866141c16e415b875e114a0aac5250c62170a07ac13100c503ae13e82b881a32cb453a40cf89e62e7429540cd84ee0b62059c51b07a6112420340af88922dea04ec2df0d41023e3e582e30db1023617186da80e7291452884b7144501be1e183f680a700ac0294035816e00d2031c3cd08650186284830300bf11c4013405d830e2aba029c0a317320102024c47306b6131a01fc2110479006e02f80cd02b62baa006c50d08b62fcc293400589220942000c04b00a60014000800d068230344cf400d8096012445c400180960124002806100a600040068c351165003604e8093077a0d040258c3512ed0006025800500c2014c000804d00de00b41a08111001a0db400d8c0d130e268c47d81f3011e05ec4c5401b801a01cc08880ab0682012c026803f130e268c1bb81f3133a262c0318387048a16142a985f702ae05644ca85371341003608880ab068200b4025809d0126013400d800d0776261c4d1832108f212240f98981131605dc2cc85550abe162c02e819f14f623ea037c049000a012c606867b116d01760a2806e801305240434005800a000433d80090216193406880b3000a0004004810b02aa032401680ab08360fb431940098002014c03080050cf601740578009011902be0308c35016502961e283e080130274049804d009200fc08688c3119201cc0f98897118a00c45d983bb06da002202ec0b300c2000402e80a5021a012461a88ce814b001402e867b011b192c24980cf0c6d017633d800501660004064810b02aa106c24983ed0c6a03d42dd857b0ab20d1401681c8801305fc0bb824500120cbc2b080ef057d005e5cf8524800b000402980610166001400b867b00b9021656f81ce80bb303402e4071883e113a02ec11f0092232402e88d903e623ba02ec155009223a41c38063009a235408480c9007e02c4122816b0ad20fbc15188ed0a6e239200bc0050166018408f810900020324029809d01260134024801b001a01c400b831f06c60f7c33d88d51192055404288d900ba09140588899010e052c21788ed07160fbc3444085802e003400d8321013a0d94233806103e608e202ec031083e03244648155028a03ac2b785750b020a9409588ed085e22fa00bc0b300e20014030811f021200040648053009a012401f836d06ee005c02e81c70cf623544648155028a029405785610abe15e40ae80f5011a0ca404241c7800a018402481c680bb012402e81c783e6226a00bc37700e20014024801700ba07a200bc37706da02cc038800500c2047c02980010092005c0e388c9118a225c1c08c1d016a08140af815b119a22f42178151026d08160188049009a230c122803f0c5208bc0bf41c786ee0db403880050092071c0f4c67b1131071e0aa8005021200040648053009a012401f8145014a02bc2af867b02ba235412288d880e30dd4038417f83da23020b5c155016216920aec5770aca0cb407a408b814a05aa038c09d01260eea002cc0d00a6000401680b300c2047c084808b0156057400280410682013401680c9013a154c2aa85750b7e15c4152857d054228641f68329065a0db41bb844f142a107c1a84005815600b40bf804100e200fc0028341005a03242a985550aea15c42be82a106520ddc0f98a3513ce018c2a0407181560d0401680c9007e27dc02081770aa61554038857506ee15f4531832900c6150a0bfc03f000a0d040f681e7146d00160aa80ab0192161412285530aae15d42c9857d06620cb4002415d868205740bf81ed125905fe055802d02fd057606481c701560d04026890b120616642a985750b260a942be815d12560cc44918c050a7a24ba0e3c0ab005a03240a2820482ff01040a2815501561622045c341005a0324026803f1386276c0bf890100ba028c0f689bf02ee022c2cc8329160905fe0bf81ed137d05fe02689c3005a00fc0bb807106ee07cc4ec89cb00c60be45828584811705dc02e80a30b32154c2ba85930a8203d4195808b039d03ce29583c50a9d02ce345809d01260ef400080b3021a014c1a08061009e012c61b80f3081e10e460d8c310c96013450b801b001a0c8c16384b10cd2295c34a40f380a602cc1a08c37013a006c00680f306620fbc1f88a670a4a113c31b8b750bea0c8c22984b10d2903ce00080b3021a014c1a0804b00921a3c324852b024618dc0b180cf8bea115a059cc0d009219ec4754061927e01840248c0d0cf62372042c03100ba03240aa808f014a15842ae85790a8a17dc0e380f280e70274049808480c3014c04e809306820184051807314922474042c379077501ce03080ab015a028c029834100e628ac488834b138d01ce04e8093077a013c029834100c2028c48c80010096263c06480ab14220134500802d0136024c0f489eb02ee01c41368083152501c6049801b001a0c8404482a108f208842b98591033d0186000802d0082014c1a08001005a027404d8093009a012c01f80190aa615542df855f00c2281c4c98a4901920eec1b6837506f2291448e838705f2) (ReplayFast.packedGroup 6 0x2a402e813106320c440258123042608c425b875484630f041e285650cb60a0a109c5ab02f712dc1e0856502bf0004141412382aa1d1404dc1550aed012e28d85030a0a11ac232804b013614dc16b40f78aee1d12064c50508d61892025c12d00ce19ec601804b0fd1017602e8131019214dc16c82db0a0e0a140348437065e01fc0a740c98b0205ea054c06500d6024404c8bc080bb0c641888155177a00043f480c9031e01745de8155082a0c6418887e90192008411882030426142c28e85190a5e14c42968ab905960cf40838129016e07dc050812302c603dc3a5815f07460e9405487650a921d8a0afc3470e920e1c5da876281ef03dc1d183a50b4a115c2f886310a4a16aa07bc3470aea15dc13385aa81930a0c3f482d70a6208c2054c4570bde17c42e7863107c214941e2878080bb00041888319177a0f740aa841505061fa401082310a3214bc298852d067a017416b8107042615f40a880a902ea158406440a9821205bc13680a106fa02a41c780c992b226445218a39149628f45278a0301920bb424880f6815325644c88a47145a28e45258a3d123603240af80a9048e0fbc5cd457d80f22ddc1bc83a301410f76178851d00ba03aa118c02107ba19ea02ec04d00ba06b614182d68137026c3f440ad80ce007c31240039322280c46f8a2d12b228e412782a3021a02b4001415586360c4c0aa8277177a0a6c0d680010fd10556344831b06260c5430f81550796146c563867b0afa22543f48c09046219822bec65f0cba1fa20aac3150d120c4c1b4861f02aa15f43da82310ebe1e3c3b087810ef229c434a457d82aa1d0c3af83b10afa1e3c3c086950ef115f63af83b1077215f4215877c8afb15f444c83e914ce29843ba83490e9105563bd87710eb61e0c3c387850692143c1d6815506dd1d7e3bb875f0efe1e34334c349075619a22a4caf9087615221bac34907560dd2452c277114706dc14d48a18a4a18dc2fa8453075e1d4a118c7530e6a14443a485250c5e18d43a885c10a9a1d0c1d7834909e60dc411886f48efb149431787510bbe1d1c3a48a7506921d0a39cc46109a612ea215c5110a1e1ce21bac45306ea10aa3bac77d08761dd2023c3ad008d026e04d821a9137177c3a8874315021d2230fc68906360c4c44d861f0796146c33d8001112a1fa230fc5a511360c543da861e913f0b6416d80690505187e20d83b90512187c16588470ffe0ebc523489d80ce01a416d489b862a2b1c2d285ab0c3e192444c8129078214ac31785df05ca15d43898a810e1922662be81c885db0bb415182d700ba280a44bc3cb0ac922560488175177d1fa614180270f9f04b431247b58c9204b4080868a8da7025c227457d84fa15f40a8844f012e2eea2bec2f10a3a1a2c16b81170af90a0e1418285004d02de0b78151016e048a319c2f10a3a18cc16b46a18a521a5e288850f0f391936552862a8ac7052c2b1814e8c3f1a5c28882e50aea187c32687128d2f1e7c3cc879d0f521e9c1d88695869219a2347c50f0a221ed2197c13106b214bc29b8bb9065e2ae2345c27d05e2147431482c0839309f422282f10a3a0b5c0e485088d130f34098843701ea0e6418a817e8cf70a0c23585088cd310ec2a48a748c9b0d24386457b8a4215ea30dcb2b0c350e7e1cf83388c9704a4324c27d05e20b62323c2030c8b09f417882d68c8717842ec8ab287e70fcc31fc5d90bc110f60b4843d0492167a319c05d162118ae07f841088e3148423885088c53017416b462585ba0b6412d821a8c3f14a431782e50bbe1c543898a750e2118761d584528bef0b9438c45ed84fa2fba2f3c50505ad177628f85088bb711745f845cd85fe0da2202c40517d917265f68bd30c0115e61e1886e8ae715cc17385788ae715cc36545bf81ce0f8a2d9c27112b516be17287268b570b9438f45a585ca1c522cdc2e50e25166619885290c6a180c24a459388b61434542459184e214542a3458d89160c645a945898baa2aaa2c0c3550b01161e38f82e50ea91606098816b0866141c16c825b043600642c08b968b0b0b9438b458180f2053a2bec05d01d515ee0ea8b108af30b94364457785ca1c3a2bac2e50e3515ce17486f48097012c2084571806a090a2b7c3db026610ca2b6c06d048515a6182839706c9159e09b82dc8acb146c2844561812e0daa2afca7907d5157603582ff004d0be617c86e08ab718342fe8bec8ab30ec422b4557841a0c5c013455395ae053a2a5c0210046087c04f836a8a93177c5ab45458e8a150616f87ca89ef0b7c3e844c185be1f6a25ec2df0f9d0a9e17682a6852309c414844b78a9e14aa256c54f0a4d124e27a8524888b0bc4222445188c214344ad44458a3a14fa221c51908ca12ba216c5d50c01101e28c84ae831f063c0c0848a87e3143459b8be0877f0efc3aa43df88ca0f7a1f6c0d3026d0f7e25884a6877f0b9c37443a7874e1d4a1ddc62f0a550ede0c98482876709443a843a785ce1b9a1c5c027050a0e261eb8508870f0f1421685cd07c10e0e5b8862e870300f4191437f85ce1b3a1bac5dd0bd90d4e56a83e686a3006404d821e8697020c0a7433386621252197c09b004d0cb6258848a86571d2c194c2e70dbd0c96192847c85f706cc2454267969e173c30583e109ee12f2122c26704890be60b386a8857f1d1417386d8830f)))) (q (q (ReplayFast.packedGroup 6 0x107c21c8421082212e45898aa509a2080c0398499096518ce068853b0ab618fc22e82e50c66189231fc0d10a76156c22e82e50f6a189638883c704521c02068c52f0ea2034400d855b0a5e072431245e18e6a14442f046258c521cd2068c0d10a76156c297842b0e8e10ec2f0c5510ea516ce003847c83932b1c0e4453b803614bc29d85d48ab714bc2c3453b82620b641e680f50a761892297c01b052e0a6c38480ad00020fba214c50f0a221eca1f7c2c90769072634587b507962d841ff81c8876b06d40d2834d14f20fac181851b08350d360d281b5004d048e2918122860f0f5427540cd83262e9200dc01b019a091e025882a819b0d3400d804b100e0ed437d804b048e09dc3838a7f0c5e177c2978729019a1c9428d829705362a9c0948bab08720fbc21c8653060d0ed61a6804b0036201c1da82e50e990ed6025824704ee1e8c288852f10422cac2f08b69154e04a457c8bab102a10e428d83b507df2cfc59e853e876b09dc3d18511165617845b48aa702522eac21c8af9102a19fc14b8307859209dc38480ad160206940da87e907aa0c1c208424785e21474123434d8036086e025883a819b09dc57c812907dd006e10d8609069a156c00d821b076a2cfc10180cd0252017428d882f103e0f1421443b585e220bc1da87a08437006c02e834d0436156c2d9863f0a36196c28d871b0e26190c1e2865c8cb71be437e83c50cb61bcc32ec6490c8a04a4101842988520eea32dc45d0a2229fc317862304de0b6416b8129040610a231fc2f10c7e190e38d87130e0211741e282288c7f1bf4379862994fe17262ed862e864b134419245b385ca0d3400d805d0436012c32d455b8036156c1a64325887216da10dc55b0b920c9402e821b0b661caa192c55b0b920c9402e821b104d0c9610d805d064a209210dc0cd02522cfc5b481930302086c12e85b708722eac2f085fd165613d423e4325864a13442db84390cb916ce5b481930b65001e2ff80068b930bc402e85c905e21e9c2888383870614922e4c64304ee1e7c288872e8ab7211402e864310510d361a680f6864b0c9434a861887eb156c330434d901e006c28d834d07e916ce31f852a8853177c30584290cc215de21c84d10a7d0fd63cd880b076b14441a7c73104ee1c0a1a6c2f1048f0b0c31442298a2216ca00dc577003618220ccc6f90de61bdc53f843b0c5e18dc2ef85f515f2091c22a401b8b921cf43ad85770035065631786a08037006c068c2f10a3a1ed416386288037006c17287110e36143c393828f0e61006e37a86550ea21d4c21587470e920f0c21d80d10e6214941a6834f045206640ca822d0c5e18d431685df0c1615342eb84290cc213cc1fa84d7076a006a2e4c73d0eb615dc09886490b920b94388871b0e02143c1e1845d0b6517263a88747078617223adc5770b0d1cf62bb80f68e63149431fca83174915de13b85770c7e20bc409850f0e5f149431785fb0e062e9231fc8330aef09dc5be85770a5e1ed42b1812904ee18fc3d5879f09e21e7231fc63f0a2214a4317829b0bf6173c0c9848107c118fe41486b1103a10ec1e285170c7d1c9e294862f0b9e2e041f183c5102115de13b8b7d0f6a14bc2b181290aed09b613680bb01860532391c131019a09dc312853b16a918fe078863f08511c8628b85488c5309f431480ea8b5f16bc3bd470980421f3a382c07f02a118262d2874a8c0309c428b86088b7b16f4300470383260a6a37dc5850df50c9622e84ef044a08b419286608cbf197c3a946a785ca1d2234ac5fb0c1619841148ba48d1309dc2f4466188ba12ea312cbb70c49197e172871c8cbb0ec4608465b8ea21d243a687450c870f142e445778aee200a31fc63f07e9187e5fa84b88c2f04c45e345e98b0a1d322eac59b0e9116062ba87508afb04c42b145778f361a9c40083c70876190c57c4561875a0dba2a4c3c309f514be098827707dd13c62878b2e87df2a9c14d404b914a012a1eec3d50ac90d9e1cc8366874b0f54284438f878a2dba1c3c08906fb00ec0a742ed878e10ec5594213875e13c20aac11f0295026e2f4861680970bb43aa8155013604c402582ed06fa02bc324842b042610e44508742842704c4219850704250df63a582ed85da16aa1bac39906c9084e16e82d904b6084a176c09b0262012c05785a505ca1c3438e8711075e143c59585f11596115a133c5510e39091e0948aca82470b1c569409b8096026c0aa8123048e099c3b0876f0f020cbc3c742678136012c0aa8123048e099c3a48743078a0bb405283490baa2f0c39e4267813605543a242478e761e1c3b382470ef5026e091804b027e026c13382e506ea1cb43988723065f0f1419742ed87560bb21bac2e506ea1c843818511075614a431786370b82173c2fa837307ce114c22b803101ce0564045437585ca1c3412383c50e120cbe1d5834905db0f841b785c50ba5099e172872f0e0a1c9c123c51115aa0292091c04b0246055432486450252091c21c82670e961d241e2889b0bde114c1d8875284cf1d5c3b2876b06ea1d9a123c44504ba084a044c14b029e02e40444231878a2a02109c21b02f7004c012831e8247012c324812901360b942ba870d0e260d241c340c9806e07f202ec449174d012e02e804b0ea901762d5804b824601740258319019202a4188817a8097) (ReplayFast.packedGroup 6 0x9041cd8bfa819f0eb4067421d804a086410e825d0091239e164829c91cb084412044a7875e13b2186c30d06d1044e29581130afe18da237c46f066a129a46ec1af0ef5236e0358399014123664c78957021a237237cc27d0df1235623684670965234e26984ec919b0d8426348cb90262aac40248c7842213323bcc35d09991cae18780268127024c062876506f518ce0d9832c880700ec2ae43fb86ae2ca208dc11b020203fc1fd84030c65095e000872a818f031c12b444f8732113a261c4c30ef1129629c8508872b128c252850884af095c1ca48c5831a087a254c46d098612a2461c303171d230645e82e10e7d22fe1e38426917b0b9416f870a813b027435248b984ea2d1a45bc3af08ad18e61618acc8c3f01940348638884f0d2430f8426899f01ac03484ce916b140428284a69167053c0b98120876b019403483b4845f09f411748af80d2019c5b947b38a3211b43d9439196f20e441bd48ad804a008c14344b9878e0d24300860d09710d46120824306a22c32455c50f0809155e03d8557048122a6233802304220a145a28ae505ba0e6c0998362914f01a40358ae4807f084401f8087848202ec04348a1835e08f202bcb0300ad113e217844e913f17ec241489b86f2188244cc0c304851fa623684c88f9f11b426e84c88473098c11c47b5841a0b723d9c4dd094d1e3e0098ada8f1b0eb427946538ca6009a3c3c51909ba12a2349c3d30d250066012801f0032004c0d6478587961e0e29180fb08191e06287843b15591df655583c315751dee1618af48e5701a412e872a8ef3097410f461b8c3613ca083c18d0431035606a810689b7004426d476b807a009c189876a890f121c3b544db80460c821c6c02500460a1c18140d381a6040205fc0bf02e90e161c6838508a50cb6232832c808b0e3426d404380860114155477782da07e23bac35d086d1dc62e78c0a8edf098c279476b807a070a3b3c4670659181e1b08430847311742ff8607047211f23b2c03d0ab90f962248b26842b0a3c1f24153842a082400d412b80d2096405040cb8196054c095476388ce13223b0c5cf0b710a8e50182a314711d7e2368b448eb7140427f813116622d520e5c1cb092d1cf61a384c68e5f106c1f5410b821a042c467466191a6124446d418b84e2062c15542398cc2064c101823c839b092411c40a381460732395c0c507291ca626481c7095d1c9e07e840d0676102a392c0fd05791c8e1658a4c8ca71894329455f8002157a384c1df05810aee28284fd0575160e0e881908aab160c2aa470782ea0542381c44701411a2e00082830d1518fe18d863e8d1729e434580268dfb11ac0d5848a831f063c10f46fb825e053a37cc28115ad045e54c8117081d1bde013812d113d0e9629183a48d4f1d9c052877a8383070434444c19266231c45a88a68713147c1c4422f80ce01a416e422b89821d52113c227143e245411589e8844f089c111822f121d089e482822713c90d9e09783668d4314ec5f2469581a603fa087c695128a22bc08789388d2b1a5445c811112f11a56085810d1195096e12d821e8d270c2c1b146918572046c160433b873a0cea32dc65b0e3d0d961ed812f06ca15e61ba843686cb10c42198365025e2a82025c04b0af2218a345c55f025a036c0a581190ac51a2632182968cff148431285088cbb0bf4321465b85c21f6a329c5230711193624585050535190e13c827b004d18fe18985d48c4b09fc3124633855e1422312c281004d17861d584568bab2f8c14d8279004d16ce0a480d3024116ae29183d7050214222d2c52315a515d6041837a856f03ec15b455b91be014c48d453b883a2d8c20a452f875a29ba215cabf029d108e04b8174884305bc05043ef80ee05421b3c3db08650576233821109920d9c098815d0a7a0b6a1b3c3670422020c1dac1b304810d9e108833388ce1334264839b17f109b607f840c84cf1e9c35680f11031091e25981fc84370bf419e419981e22642056c3c507862042039c4d30665012e1e283c710c1006e03982470036012c03986888037012c039858500e6012c3a68709015a086c00d819900e6012c14b829b154e04a4133826d09e21a441f7426d852e0a6c34983ee84cf2b1c00083b4843701cc025858500360f34391807300961d320ccc21b00e701cc0cc85a480e7066403982770e9506660cc857500e6066413b87508453135c57041c986ce19320ccc199039201cc13e82770856006c56382cb04da09f417287010b360b94563845d0a2208a4294862f0c16099c13e82850a02141c21c8423084212e426885b705a203fc56e89b284db09dc37a82770e9209f413b873508ba09f413b826f0a2229fc317860b0c46178422e84390846108425c8b1309a208942db82f305a209b44d64499878a13ea215c52f003506660cc849903921174039827d04ee14ea0ccc07304ee09f40e48499033210ac22e826f0d4e1d1c1e3895a8a7717541728624893301cc283813116aa112c24c84368a5f2b1c2be41c98b56072224cc14f06ee05fa0e4c07304ee1d5202fc46f00bd01ce039882f039201cc304845d0536064c2d941c980e620ca068c51f00c101ce039857501a101ce00d8633158e0f2c068853b0ab614bc384856503920b2c17280ff0e020b9422e804b0a2208a4294862f0c16099c28d83cb08ba)) (q (ReplayFast.packedGroup 6 0x6dc2474733814a1dfa1a9c28f06a51bfe39982e50dfd25d63b18ae509c20d8a01cc03902a125ce21081508563080415881fc92e311245f5496d8372069c01349598e260ba436e48b9858622e2393c5230e4d044646f8959022227422c6c3110b19259e234840a92cb1d3c16f87d492c71c6417087d48b572adc2d5496185c61b824afc2e90e3125761e5841085670acc15e495b879a14224abc11f02320af2364c6c905d20b8c38542ef85de0282159c27505660a5a4aac3eb062e2442251c50309461042064c03d0191254e37082e90e2d25463ec82df0ea525264a486e081a709f416c80d3058118c60978630929f139c27280a09297252c3e94945928a1f4a4a5c2e10e2d2526173874c928b0b7c3a643d58c4a1422068c3d501a1250e18783fe926b01f4190440996f60f4c2048b268b732ef42dc440f977a24d2204c41d0d2a103c204833516f125060f0823c926b16e41f549299252020c49a439789be2ff41cb8b2880830104594493f87960342141c449050524f6134826b014124e628c84dd0a7d24de22680a0926b2dd41f583d10aa524a65ba83eb07a20f3c56b89288f0b04c430b8785109605fa499c35d0c2d24be0b2892b82d2167a1c6c38d064124a61be832083ff22640ba41fb83fe2bcc0fd484f8d2a158a000c001109d194e000865281db0004076472d80021cb21edc00107b50e7e000839e8b7300042dc43ff80020ffa47fc00111fd23b600088ec91b7000446d405f8002017a068c00101a1100e000840291870004461476580021d92063c001018d1cae000872a8cff000433f492780022d2a2abc0010aad0e2e000838a8ed700043b541ad800206b2344c0010d111bde00086f688430004210470380021c0a2aec0010ab9070600081c08c870004321463f800218fa2eac0010ba918960008624869b00041a6458d80021632030c00100c124960008b0c924700045d7492180022e5a48dc001174116d600085b49233000458a491580022a22050c0010141009e00080269223000453c4879832621e2475c1310c910f7623983dc918309dc1648b7e867321cc5a242838a360a0c19c48b3893e104244dc20304c62f7a394c46d0e51222e04182408473153411c84ee910f1ecc54688fc8a7b141429e84c88bcf08442f388c690f30b24551460780020f6c303802690ef1424439c00115b121c62098b7490b713743af416b800205ac5aa820d07b52166010820d15ad011e023852480e711840394155825205520b0c1bd048500c6018808a81df03bc0b082a88ec31d8414d4855835e2da200bc50d09a6005a428c08304850a8e1518990909f141c1ed821705b9212e108878796ba0b6c282853516891e1622580628ec3141c1f54107898e133412e810689ab13541d484ec8e73061c11e465380ce0282206c3970d262a721d2c2d715ad03b6291840d01da141c1d286528e5b14241edc3db07b2009a1cfc503073d109e23084d3084d088e293862f0c16005c11184ba8d9b231c1cd8b448aab17ec5c142b5856a1d0a065c2e305be1b32016c0cb0aaa00b2377c475041e132231ec211047d18c61ed80da8be72b4459a87388817102c54b45bd89662932020ca9d095d00b601680ab02220102002ca4f13da291c51e8005140516e628383cf07a20d3414d434395561d841a14583841e11d42c145af841e06422d1c3c7087618f22ccc3af09e5124e1cd8362885303f406d440b867603b21ffc1a30362009a1cfc0db00bd0cf64a3810b12f50ce61e98449015e146c592840a85ef078c0c3823a856b0b9c36b42ad8c6220ba12fca7703ae097c3b1428397d60ffc5928b7a8343140428388c48277035c09d404f855a013c2098339153a0e7419e839f0a020c9c29f8283062e2ca418d81a1056a223442e8889111e0d2422e8a7111d50ad615a82f7110e21c41d6850f12d10bde17b83ad10e622ac44542b590962164455885a83430ad4214850f078e10ec0d0442988522144427884d07622fb42de834288530eac17b887910ee0d241a186130b8216e217bc3430b7216ec2fd863509250ad640e843b05ee18741d582b485ef217c1d88453056b17cc1a142ad809e104c19c839d073e140429f8283062e104c54e8339073a2d2404b809f064e013c141831b05590a0e04f80990506189417b42ad88260c8401e8037007610a437c82ad056a22ca214c2f704ee0b3c1688241029e16bc21486ef05d21cb2214c855085225a21b2c02106c911be28f846e8b2f0884460448785922f620c2c46d0f0d05060c284868257104c3c240cb8282032a026c04d025502f605e889a88e3143c2cc436580220d920e6c27f08e102e605c8620801302e4004400582ee00142cb85a312220734516491380760bfc1bb832092230d0446f81f5149910be2178a9a8c631ab40b386e48bdf18742f785f10bf618c4249c49308f524362de8a72885b116c216490b81e2044a484cb71077517ce2dd85f2920730b4294442d885a2aaa2c0c6330b0110b6216847a92030d7426684cb0a0614cc21848ff8e060d7c05048fd89ba2ca22eec4650bb923ee10b819091f3064c2c9462384e6188a47bc44907a62d6247ac3ff02091b2658c86c891e70ba438a465d809e1972477c039029d05ce04881728acf0844454815d0acd23b60de85d491d72fa423d485587620eac42a48e9899a) (q (ReplayFast.packedGroup 6 0x173c555880900e62032082c105134902d6230818b0be6134c00b88d302f2088c05a82650b4206720ccc10503310ea600d871a86cb1d1c0e5c2e70db5062e23084d903950406488820d180d002e080800b0f6e149431a860303160d943ce837180e61ea21b2c1010f4d062e080800b0f490406080818b055222f217cc71105ca1d1a155cbed1029040600587b70a4a062c17c82a9059618b42eb86350c060a3c13882ab08a20f04170807306620f1c357882701e20fe421c843106ce2a74080898c85c3206c17b82e08557002c3db85250c6a180c0c582f905520a3c13882cb0c5a16a42a686ab102e20fc07882ab038a172441a81b3062a1fe41d684f304c61ddc12142f98f6e149431685d704ce206441e833107ee0fe41e083c7087220942188367153a040420d899885ef17cc44d801685c3149431a860309a60704023819303662ea442642c5847a090c53b8776855316e4397428f8e8e1d3c03987528317062c00587b7051e0aa429286350c06257c07280730c1d0aa60c584af00161edc29286350c061b8c36d80730dcd0a46292862f0bb6254a147c18b095d06b60878698831706b4165818b00161edc1d983a70366149431a8603049f263c0e0c4610be6134c00b8203092e098c11d81c50eed06b60c580dd86260c6c06e419785f220aa0c5c00b03161edc29286350c0620dc41a883900e620520c5c00b0f6e149431785fb17da003441e417d917a15ca0abc46512cd045627e84a282272ef44bf40e380460d92049c8e9099101e603c8092812302442ab40a38056028a06ecbdb11d9029e44e81ac80e7144c039405583820a72028c80b0d5a1dc440c403385ca1c02005c0eb0596002c258841b1499002e00580eb0a5618b42d486350a9a18bc2e082c50596123402882e50d2e17242c289450d5220543d1868310721a0407884d500aa038c138803315820aac12780a70106053c34a812d128625f2053c13f0fee0eb427980a706e21e14042c3491041015607886810a5618dc2bf862d0b521dfc145890b1582062c08a8157049e05dc02a862680a330a43a64033806616a413880430791002e075858101d61d44295862d0b5218bc2fd82cb091a1a5c4218267106e1ab43d3868705c209c41558051051e038c240817d0015014613882a9049e071429586370afe18d42a6862f0b4e0a4408981150326065c0ab805100aa189c0fc83a90edd002e295862d0b521a5c13386ad0f4e1a1c34282a905560374005824f01090b8622f847a858b03ac2b980eb0c660ecc29582298c5e17ec5f6894881d703ac11482e10e3625ec16288e7129626040c985110e610b8656280ea8453121c075c63901d608a400d89810a2203ac114801b0e361014247894a857b06dc31f422981d6037c36484af04520d3c2888405091e254a114c8af057a1dea075c8dd0c6603ac41586330f4629fc31b85f50c6a153428888370cfa1a041108839076213542a884ed09e6115c0ac822881d703ac1dd85fb16e22fb440540eb81d6215446e81af0c662ef45a6884f123614ac31786350c6e17ec2dd85f507720b8441586a90fee20e42f083ad182a0d12170cbed08f61fec42184f505ed03ae42a8699064e18cc2ca88dd0e1e1a9453f85110c5e18d431b860b0bea2ce453e854d04420ec426a8551047213cc22b815909ae02c40b3864f0b3d037e06f82e101be006c07588a4869f1b3c174870081d7037c00d84af01d61a5c1a741cf91e61b7a072c71105d21b6a06fc8dd10aa1a5c0d78633091a1494317862d0b9e266c20b899d133e205435487a30d0219f42a18837100e1f4c07880e501be09cc0e7884f1305267e31988dd10aa266c34b85250c5e17ec5f686970a4a18bc5b8880a933b18cc46e885513361a5c292862f0b2a2dc4047499b9336106c494499b8d2e149431785fb0b2a2fb419346a58f220b8c36746998d320b8c352470f8dbe0b8c3e8408d811a1f32170c71b0c721b2434b85250c5e173c45a894b036e18fc38782e10f962aac3e6470f8e1e2aac388463f977a18fa38dc71b05c21f5a4b4c12d0699123e258848e85671c3c17486d881d709dc29081d505860acc07548a5914a254a45ac697080912be38d82e90dc90c9e3eb82e30dc90bde28285010a4a18d42a6862f0b822f5c1d6896906e61344193806d095e0bdc45a42a180f60a8219ac51f0a0a0cd4321421f8486087c12049979116214410fc269043d265630f81af13270c3c18b85d4866b0cd425742bd84ea148416181d5057a03f4183834c819b03344734991836a0a7248dc30f1235258613b8aef036a2da248dc3170c8517de179891a88ab17dc3a7416b982e2d940b1807d08aa10e40b5459592c21f4a2a1c8151702201a231c01b12950f2606e81cf8b5203c456082ab02ee093c0e785950a86118c1e485468ca7053c2118652806b00d45d1498f8e9e0b9c371498b85be1f4a39cc73903f91ede28687b693130f145e746ff92be1b8a379c6ff05c20b7c3794689853a06d4344462b87a60d9c315498791ce0a6c4c2c50704f609b24c0c79105c21c0245ec01b0b2f22f42cb86f492431c3c17087ca85f70bec2828b6c8f6f143c28887b681b704b437b814f05ba052c06d807717fe24824bfc3130ec20fac1e8891492f706dc473497982da07f23bfc5290c5e169c14887a28e3b1c7417087d8891f) (ReplayFast.packedGroup 6 0x5520c4c5110a4a18dc2fa862f0b9e170409f822102120662018c159006104ce56388050e8a19cc3f782df0f9605ac0bc83ab06dd0336005813303120334231895283130624099c17d0a22002c09981c112920e0c15f41c18212144429286370bea18bc2e785c10bf604fc11080df080a20ac3fb81998756178430e837302b200c41f3413380162b1c02341138632009a072c0cd08c5023616481bd0539011e08980470a2214943178637033204cc04680e50b120aca046c047022606640e08b6b011907060cc8113008e1444292862f026606f4292862f0b9e2da4555808e826703742ef80e501ba1b240e788af04ee2da4553812915f2256409983131229067e189831b0c8506662888113008e0a440c4c4870015044e023800b0212044c28885250c6a180c0c486cb051e0ba431986f483131444292862d0b5209c402185250c6e17d431a854d05ce0ca436d8651033e1b9a089c0470312144408941898a22149431685a904e2010c29286370bea18d42a6857305ce0ca417289490db6194437382390762154426a84d70c36115c2208ae0822710143a640ad815a0f82023c0470a22149431785cf1196144402385250c6e17d431685a90c6a153409f800b0212044c25b84f90786010c33b881b09aa0ec427684f309ae115c05880e682ab18cc3fc4113827e2004338866f033e2032080c97b0015033628885250c5e17ec066404f879a15e40314047801614445de85250c5a16a402383eb009e044c18d831502fa24440e081ab0e9609c416f81010fa1013e2888405033220aa023c00b0a22066440981c5062a149431a8603106201cc4168519062618bc2ef8bbd0fea0ee41d6804709a2013c40f8369078e0d2454081551481013e2328313079a038c4ad831b009e009c0c48442838b18a441541998016066418a81c18a22149431b85f50c6a153431785c1027e04240e0866d0fe219ac3fe819f89aa0ec42a884ed09e6115c220819e838317841d5816302a201b41b9419f89ae2ba20ccc5110a4a18dc2fa8629102a20e41d8855108ae1e0421c8163104205444898b48820324442838101041a071415382d680df09c403740e788ae2ab40ac8ae680ab107413640178aba15d2005c0170f4e005c02a800b069d015600b80e701d606bc3d287a915a2134c2f98635040615345ee823c80a30dfc39a400b802e05dc028801701ce03ac00580550f4a14343cd83830f45014600b80e7057a14ac31785fb00a105de00d898081cf005c073803380661cd2073c0170e6a1a8c295862f0b9e05dc3cd80e707cd05de29586370bea18d42a6862f0bf61e843d486650cc608840cc8799062a01465f687a2802f005c02884af002e01440bb40ef956e1592028c0170752005c288800b01de014402a883680a303ac02840ef802e1d4400b86ad0016172c138882f0442210c34386850a22149431b85f50c6a153402e85510762209407784f308ae10f4276419982b60ebc25388b702b213cc1c28249125505de37282e70ea206bc5b4832680a3149431785fb14d620f200bc01700a205dc0db819916d21b220ccc199002e05dc00582fb083a187c5ec8b6d03e614044c2819d82c200ec32e4199802e03740bb41798fde0d24401417780a215cc0288017036618cc28885250c6a180c165824f074d03861d6837280a3144429286350a9a18bc00b800b00a203ac15e80550036144438e892112c6118426983f10be613bc1a3822507ca1c2c38983c50c45015630f81b70c9a0af428d841d01c207cc02a829505fa2612070c2bd036e0584428807d063e0bf44c340858762234a028c17d0596144429286350c06005c23c81b30c660b140288511010a088420e89ed149a07d40f188df140600bc0bb819f0b1e03841668221027e0d4c17540518016005c28885250c6a180c31981b30596146c5de805101c325440e08964810b20340e0880880a30f2c33d831b06261a2a00bc051033a01443148717107222f407588350be6089400b406f84e61cfa028c0510a22002c31486a90a4a18bc2e7806f010a1b8407083e6810b03ac41a883907e20bdc1a387f707ca0212037c5110a4a18bc2e786a90e9a25240738bcd128a15f4410405182f201440378199033b18a44a941998a2201bc292862f0bf6006c5f6894a80df144420285110a4a1a0c35481af04420a6c48d806f0fed01460be805102f31444292862f0bf6037e5f6880680a3014405ac51104521492028c5110a4a18bc2fd8051016a05e2028c5110a4a18bc2fd831701be064c0d18ba50e9a1a0c02840df90a2098c20288390c360ec441540b584421444292862f0bf601bc5f687f680df18dc2fa86350a9a18bc2fd8bed0d0219f441c84d517ae0eb426b84f3105624bc45b405193160c3c345400b816a206402880df0f6e02d4292862d0bae002c40580df04ce20f4198806e80a302d4295862f0ea2002c028418b80ee028205ac6970016149431785fb083202d45f687a3031603ac258872283171e7434b85250c6a180c1b887a4816b002c34b85250c5e10642fd80b501d60b2c52684b102f20664155417997da1aa205ac00b0d2e149431784190c6a153430185fb02f2205c5f68461102a062c14481b71036234c26980b5092a27b44fc834103ee23420c5c69705960d943a382e505c21c420bcc00b0d2e149431786350c06))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0f281f30592119c23c829b0a0e140408381f916ee00a405184c90432025438340a3853614042838107027e12d426182270a6a028c1008207129a23444f48983120a2784086863a840309341258a0a814727ec4878a1f11ae028c4f241c9819a06dc00588a70392067c14a41c9819a06dc14c800b019a05ec55484670a0e14044c881f8822f044c0348873119a009a018cb1f006103360668275022e0a5a066c00b019a072413241c7838e1f3a0e4c00b019a045c0e482ab053a2ef414b8991044507261e68bcb0016033408b8689052e11cc1b08200822f045c13682c300160b2406682b3081e16e45de828f0a3211b4148850917c6106c3c781c908921f3c5588938851f0b0c00580cd051d0b1628d897085670b0c155c00b019a1b2208bc2c3022e0334005411784da0b0c00582c90d92103c2dc8bbd022e106c099856503261164295862f0bf611fc4a542a78a3213745948a9d0e5109b6161800b019a09964a5890912410336561826516d206d41488b69032609dc5be857d04da164c066880884db09dc5be8b690afa22bc410882b0f461aa453f862d0bae0bb440a83dd04d906d60da81a504ee2df4457840f0d160f7420d40018eb604c4000850884cb2b0c1a7851116d2064c132829183da076c0c2428f929600344b1426d92d2158a133cb7916920cec1848b8a82cf1ac40b386e884cb149c31789530aaa1bfa12ec7db05c61ba2127c6e905d21c7a114cb790c82131a0acc93d10a1045e13d82790a0a2ef408b835d0391023e04789090b2903c607886c68217056408588b08393072401d855280c71a5447a8062844b06dc3b34223835e072613d81c915ae022210ec1af132d08062808106810f021c11e4117899a045c26341f98aba041a0b3c167106503c63e380f110f903060608242839309dc321821d0391073e35d86b90d8210b436141c98a0a190c0e2c35b099907061af8446837b10742de40d195e203420ccc0a910e50606100849d03f1039e25980e6828b072401183688267264c20e40cf819e04cc49689db028a25aa0bbc9db0682275a0b5c377047e13142a5415992760cf2068c46d071203440134155866e0e8a085c10b117504ce09986bf075a1aca0a3ca9d067e2d6a099c3ab07621ad205cc04701720582067c69d0d3e033c34d4119947a30e446f4105820a23c208bc25d0431044e26484cb00d621ca082c96f021a0412080c46109a61812073c8e114920d0451f40e58756217a06fc3ad016b0cc41a140af924e18945f7404f879a013c17f8436811713ac02f867e80a321444458253118900c61f280af06b204bc013402b90a22f7c2ba818100d200f417f87650dee0d9c2a5400b80561e9c018802b0016121c0bb834e806300c401580510e6a1e6c16f82e70f221b3c02e80f30f3d01463ce8c2f0f3500c60188315011500c60188101011500c601587a100a200ac0be80310a5618dc2fa86670f321cd43cd82df0f2205ac197879e8063022c0158031069e037402840318056002c084813f158e14ac31a86370cc619943d087990f3a1ea42a685f50061022e015800b0f4624243cd8ac7116900ae015808b095e022c00d802b0e36022e01580b50116002c4608326816b00ac1d9808b8056210c005808b158e202c41785110a4a18bc31a854d021204fc34286870c6e17d405887fb0a9e2dc441b83c501be2092058c3af094e22dc0ad84f3070a09240ac8ae8811700ac40c882f0056210c3438685027e144400581090a4a18d431b854d0bea00c43fd802b1086144429286370bea2e140b18558806322dc1d7815b094e0564279843f04922ba2015c031020200aa018c03101161b24045803112a61444005802b0a4e18bc2fd88791749022e018800b01ca00aa023c311037a2f6c18c85d48063002c243802b82fa011c015800b0212022c18a80310a220afc293862f0b9e0cac1d38245016a01bc5e685270c6e17d431a854d0762135430d84ed08ae02c412481470ca2193c07340b587a62c7c28d844907ca19ec2b78359022500c608b802b011602d418a86330061045e015800b008e022c06fc0af01be05bc1f740df81062fdc02e812f077a0d4418c81ab002d02d618a880d05ee02363198808811702d400580470a22022c046805d080a03cc41040318a22149c316803105ee03360798822811b144420289448117149c31785fb158e037a037c74905ce1b72018c80d0ea6209c41f8461078a1642015c00b019a25ec0be800b019a023428885250c6e17d431a854d0c5e173c2e0802b04420334023800b02120ad4195806f057e00c41f3406f856a0cac1d5800b082621c4319898f0b9a0ee44698a610692209a018c61d075617841b98147006100ae02380cd0a22002c084813f158e01bc292862f0c6a18dc2dd85f50116173c2e0802a81671fbc05287f28057088401580a50fe6066440f408b837a0a7456383e5089215a45bb811702a100ae40287ef0c3a0eac2f0834506e60564015808a80df144429286370bea18bc2e0862d019a011c005813302aa01bc0598119078a151c230863312c9062616f87c8823312f43a440b3958e0f4c28d844907ca15a420880b302322ddc0a84155808e033402e85110a4a002c31785c10c6e17d409985cf02aa029440f41558a22149431785c10c6e17d409981890e861fcc13883c508a2) (ReplayFast.packedGroup 6 0x6d63f680a50fc906be0a5815107de04bc03e80ab0dde01d20d6c7330ed905fe31a854d0c5e17040bf419f8eae02943ac41858016119c0cf8311030a0c6445381a50336024e1088092834b0d746128779041e009c1ed843716b2035c252405780ae16720cfc00b033b06140cd803f807e00ec472419b805209120c8c7dd15561f7a0c5c51f071505fe30984a7068e05fa0c2c0290ae505fe2688b5a82c3083c04940cf8606033a09dc13b0a110526055823d0176090209dc191122104ce26e876282071af41a486b681e32de460084ca81df140c28d88b30a7d0106236804081d70d5c05040d18ffe21141a48828819f2a7c58e40cd8f9e2e2449c40ab89c6138405040758c0e14cc08b40538a360f9422480d0809b23c40298930806b14141cf402d86ba1dd421a85030a663092014c02d0a3200a413b88af15862da40d281af05222a9c01a812d118500d60558029805a00d413a804d05860c1c014868d0d1100d6066802901de01340678449081201340678449163e0f4c016851f16ea2d2403a8063035e10440998337006a05fa067c02d01e201d40d78633053609e407580cf043a0c72067c02d019e04ea078c02d009a147c03a81af05362f8c0758bbd109e154c03b807d01e21974273810281e306bc14d802d066a17540f2846e819b00a4243865a809b013406640ef97b2196a026c0eb01de03ac161802d00520134137829301e2203c03a8633006a20ec422845d0f561c8440e404d969a01d201ac02d0586146426e8af10fd204ec594803509520d7c1b0804c828700ec10f413b89ba221c01a87e88237071c0c2410f876202d2081c93712b9027e1e98564805b040c42a8103021e006c081802d021e09dc5be809f02362da44578563025a0d34024852d12c1046e13b81b50535043e08180ab90aa02aa04fc103115e027c016410381d600b4077c075019f06bc243802e805b00b4561802d019b2f6403a40b990c20cc443340a388e60c82016c0cf035e2da405182c30172146c164802d089203341f280d18ad218aa066c02d050602e2016c0290146033c0d782c3017200b416480eb0c9a1a34066884f01a209ec0d7851b0aa601dc03e816d0cba1ce44ae8269126d03365a680ce8147033c0d78b690146033c30f80b9005a0b0c16481c1127a0332051c0cf035e02e401682c3059200a414d85070a0a09ec077825d01460332077c2c3019e06bc14d827b0a0a187c05c851b059200a412e884f0aa608a4049807712ba082c49b40cf80ea02e4067805d0155033e067807516d206dc18e40cf80ea2da40db8277017203bc00d8aa7019e04da077c07500522da40da824e81a320ec3d58841101e1f6c414845b0a2a09cc24c40cf87ae03ba05cc02905860b2401680b9035e0a6c13d810301a102e605c80cf036e01d400d81b5063903c616482a881bb305460c40d18836034407889a481a30ee420d8a7114d102e605581af16d20b0c164829b04f6040c0168171017207c42b840558f1e0c0c23b402d83da07cc16182c901a20a6c06e805500520b0c16481ed01a20a6c13d80dd021e07dc0f985630236073c01681490485046e01482c3059207b4068829b04f6037408781f70ac607cc0b08149005a1ac2087c1ed00522da412e405584f6140428384b300aa2f6c0ce40dd81ba12ca016c1030059041627e852d098d03ae014825c81a307b4067cb6900e902ae014824e80eb00a432d402d882e043a014c02917b200a446e800b005a137430f81af00ea0124055818503be090c04085d4815701d401488dd001600b426e86ef08da146430f81af03e60794020824301020cd4068407580522374005802d11fa13743f485190c3e06bc01a81850f660e5c182804d809a077c121404d89ba1fa42ea8075009900d647e846d0a3213740f28041080e2a34206844912722e24219402d80522f6401a82c9005a00a40d7802f8542020c42882690ca60542016c0cf005223740058035059206bc150861f02e200bc28d88f7132602ac0f88269126e2da414d850704f604ec20e805513ba23c44b789bb14da2de4016842514c902ae01481af11ba046c01a402f805223741648171019e06bc110828901d6105c0c581f103be27e44ee8a1b11e200bc0cd80ab020a162c0a1418b8052237401a82c9019e06bc08dc2a1114229dc0fe82430102016a075c029132a00d2066c1af0486228453b8978806b00a45ec8029035e2da401a40a38a36154c11a84cd151a015201ac03505920334051831c819f028c25940cd8052237405181af169a2f8c4948501109e106c4b8808f95ae158a01ac035005206bc5b480a3011d02e60858698806b00a40d780a30536141413d82c9096600d413181f104d618843b083b902e2033c08d810a806b00a446e81af048600d445040a38052011c01481af11ba002c5a1861f17b2121c06e81f303ee05ec55481611142100c1058b5b09c2062c00580dd15522db4280850708ce08a405c80ff00aa03745b48419035900a60668029044a03aa014c0cd1172033400588a70052027e18883190c86228a014c0cd036e2da4066800b08ce08a445381c9059200a4051817b1552067c28d84c9098e086402a809f0d25067e554817b0a36138c270821915ca1a4c02a40a3833e225a014c1c90592033400586c9057a2aa420c8103036e0af4554817b1686)) (q (ReplayFast.packedGroup 6 0xc4c1ea41cf88e604b443983ff00fa23920e3c2810e49056613f8158838b0f1c58341bd921a29aa065c0cb0e820b9c36a41b784fa2d02039c0730109026e239840a80e7026c03940e594e20394447418784fa0bc45a041598346160a045c27d011504761eb8428822f083400c411380fa0042083c1f503de2142066c317061e0582024c7050645010609682dc805b00a402080f90092002c23c80cd020e0d7418b8b49005a2404299812f041e045a066c04101f2012444a8083001611e408380cd08da23f442d84dd0a320d6c00886ef004e244421540cd88f203e400580410092041c44a82cb09660c5c0898193034603342c98964819b08440664113911629dc0fd4107912a0b2c0de88fd06b60e0447e835702b101260da8041001603e429586350c6e15342fa86090b2e197c44a83b108ae13b40b184d10e0a01240f6868b0042044a066c0ed0d15013602c811c8083002c07c8479036e2b1c0208083009a053c47e844f0199010607c800b036e02a41878ac7020e061c28c84dd0f9e23f4153804103da09641ab84210e09041e1e6893306ba0c5c3ba8b59025e21cc6128539020d061e0db8ac70f6e14ac31785fb0c12197c22a83b10c36061c1168b82830f061c37a41b7801603e423c81b5010601343e788fd04160d5c059404d8966013402c811d0b7a07ac0f88850823b04745c2404d81060884084836d027e013408f81ae836b14ac3178b7101ed047e08f8b84835f238402b891c835b04c4016409d86ce0272075c4c9098e054c075419f8c6e17d431a854d0c5e170459d80b082c3058437b40818ae6091442d807b11f2263a03dc21111ca020403d80ed00ca057c05385f701560d5c265419188b611c20c3c7010e261c64388818584e205ee22d85a282c3085c05340458b6201120a4c27716ba023c0118136824b064c003c0070905044601480751292044401482b4822300a40888365048a15cc455803f076504461958573048a03e401f83b305e2191410185ef064a0fd2085c51d09ba075402040f98052002c2b98245042200343e7898e81db11cc0e240db8042036a070c0290ea502ce5de8972813f0b3c29e409d97aa181a047c8c70d9a0d8a03ac32d0001007e226893c800300a4000812500ea0ee40a4801f177a0c6c18980e10c4a14740b0808f07d214242358485124e087c03b809f083605b40ba80fd0216027204fc3e901f2027c16385b3030e2502047c31b177a0c4c31283b90166157c10d802103a20614047409f8a3a2b1c348895705ea14dc29a83ef013e0282070c645041a070200fc125029201d4000802902f6067c00f821f00fa01dc18f82fd0602038420e84150a760b1c49b82f503a60ada070c31f06020bf428e8b1700da05ec295862f0b9e17041dc819102da038404e80ed02ea0abc0884191858e1e0c5238951075a06420cfc2210a3a04fc13e82f1162e01f401b824302a2030c0ba8109058e2c445af81e3082a01320b0c31306362f2c31280e3124e256a0a4c07501e700a40be4075800214744538467033e01d418d83130c4a14240b0891080eb04940cf8149005205ec55480f30a5606d44538075035e01f40ff40f3955205ec0cf8001024a03cc0a48029036a14aa079c2c702120884453813f01e601d420a807d006e156a0cfc12503ee052600084670a3a00a413e815d029214241e0819e803f007c032821e81c325440708190833f14ac31785cf033d0526453831306361894233815d0292073a0cfc3e101ed06460c882df0e8506765eb856109a21cf20c2c51d058e2c4429a800482c307442d7414983a223ea092c001005206741d98245131e191410185f3074d03ce233844907a608a435040b387960c4c39380af86360c4c057409f843617341d140118022154a000c00b030a027c05980291686229c233831306360004379814909620584013852b03ca18d42dd819f024a0b7c079419f8f5a1f043e28a730f710496295879302fe1e52079c73702fe1cea000c31b0626119c453815d039e085c0008974813f002c05981850052027c092815d01e614ac0cf82df036d03ce3d780f30f7904960598033805200ca04fc467114e2d0c0c28029038e06b4554817b050e01d404f807d006e0df420a81af04862e34061817503e604920fbc0290b2d071e0ae8131070d02ce059800a8383057c2af891101b6009a059c0b3030a144401488a708ce05740fb831b0626149c31a85bb038e0584013863312a207940e082df0e9607e60bf874283cb2b1c44b80d70ac5071e059818503ee052623388a7168612c411481e5038e05243b141c7879a0c4c18d88a70416083c0e3802708360d9c09781af02de236c21b41f7830a02cc0ae8511005207dc29381b58c5e173c0cf82df036e06d20fbc0b3030a057423388a7168600a4319817b1552097c03a828700fa0df404f824104862e345c4841503e60a8a059c00b030a00a445381ad066602cc18d83130b2e07b610b868a816706b428885270c5e173c01486090cbe05fc05941ad88ce229c0c28029035a0c6c18980010b2d0796224851b158e18aa000c15f000106b64538185005205ec554859702620df403a419f8c5e173c353819f02fe06b20e7c31b0626009c0e4c12d070d071e18d855e83831f243e6852f0fa906de31785cf036e05fc3f080a50fb906de3f580a50fc5) (q (ReplayFast.packedGroup 6 0xdec187836a80ab001402a8b85077101560028ac700020f2c5c280e50a3605140e980d1148100d61df80f9129100960128475006900ee034802e806b083c017401d80520a1a008c02702be1ed2000c01d0076000404a80110a460f2c067401d807606c404a8bef0a4600ec1e58a9f09d6018404381d501fa071c02a801d0002004401a805b01220f9448981e7047d0246322813880ab03f400e8055012a0f2c2af80db0c6205aa043c061012a02a449f40618796025427580010641015604a820502560f2c1ca812280772b1c5e28055012a004429183cb010e08f4121803b031a01840ea805a810f0f2c1f58bc5012201540008913007602ec04380950a460f2c5f784eb00c20c8407e811d06f2020c04c80bd015e0ff458584aa815f02545f78b49022a02bc09c40bd889a055204cc523093e128460f841081230f2c1f58bc5010e015404a80110a4609041298bef09d6231404c864905e210bc077844501fa12fc048894e8133148c12988c5039a02640ea80af8a4612ac20080ae8133128402d894f0c920f941278136810f015404a83cb09d60a6c0008bc50132090411e80bd126a021a05ec09517de126c29183cb062e01840f981c681332f1402a809517de126c1e581cd0536004402d893f01320c5c05e80c506fa021a05ec52303e60ae202dc52301fa047406282c080ab000425980550796148c1878011000202545f78477031a222c2d5829b00b6099c09b813c80b701541e58523061e0044000809517de11dc0c6888b02e20154187831700b62e1405e80010022059c0cb8c29055902f600080950022148c1e5817717de02f40c7847680ab000404a80110a4601545f740af866e0b0413582ee810f04441df400183662f1400080fd015d000604a8bef018206cc5e2846b07961774008831500020c6c24280af00b6047406580c50562021c0f4812f0772039418680fb01ba1ac207dc94712ee23244ec810d0205032e04a83cb0bba2fbc23580c103662f14057811d0636016c2428001062a11a4008822504861ce4004868b017a059c10f40c181f6104c0ab409d87ca040c520409584fa09d4122809d04fe0a042ae827d012a0f9456b4095812a052a04ec27f04fa00440a14095802209f413f8143012a05cc3124095958e05c413e8011061e158c004817503d202540d0409b92460532008c09b03620042017c4c909261332008c09b00520c5c017827d013a003e007807d002200f4127820111fd026e017828104fe141404d8bc5004e157417e84cd0256082c060824f0e061be42b140c1805e09fc140809b178a009c187827d0052027608880ca80b705b4060805a813700bc282827f050209f404d819b029e157411b84cc813700bc13f828104fa04d456b8449013900be0c3802f01362fbc23a803d014623dc0b58139023a06620b5c083112a2e143958afd03d205ac1bd402f81362fbc23984670a460f2c5e2824710ee0474190818711ee00bc09c424781362fbc18b8bc5007623941008241098a096c1dc824684b7093c3818010848f05c4088816711aa087a04dcbef01f6104c04d421f81ca276a0d0c1a1047d045e27b874a8037045c00d41f585ca1d2a0f2c323013300ec121405f8132017c0fd41e3825a03b443980a70a6a13220e9c029059506fe1988a5a802f0f3430b8b550262005c17f837510960e1a00bcb67002d024e4538092813711b404d41ad89be0fea06dc01d01b5028e23380a2835711845e841a58a9a17142ff847b08b20672082c8ad07b9024e0828092831f0634120416f83ae091a055c0ab067104fe198887a8207040c362413d85ba0912010c0030041041e0d98092820b119c46381ab037e22a41b0802681b301f411f40c585a6096a05fc41f06d5015e46d85b50ae9011e098884a804306cc03a4017835a006a002c029077d000e5c283110106053c0238005114e0c54233831902ba06942a98b95027a008406c85090aca147428c85310a5a041412f8be706ae108405f81e9082e0b2c0014005800a05bc02b83190366020c0a7837b11162144492835510b2087c096801680af0c4404180a9018a015c0a781b3020e1bf40fa812d043d03160028083029e02a40d982c7111621445c4825303e60c640c786fd0ded015e00280a906220424041813f04420314244805710a2078c0f285a503a6156a062c0a901061bf40fa814f025a06cc10f405780160014054810901060db4110848911162144129861503c618cc4208257018a238c02b891e818b198402b89170922241a002c0830152108c062831106d60c5457e841d000a1bec0fa400581061224428826903e6078c31984e907220012062c575018a0ef42ba4259879e0f441ff424f80ee22641f7424d87260282125c2f10c8a0c641258217041a006a125c3110ded024e233815d0422024c3bc803e8453002c32385f281a709f42bd80d282e72ef40b94227837e06ac013417782ee233a112c4fd0a0a1c2415d4143807a050a045c22f0115088e17386d0843b2d7428288c684330b7c3cb420785ce1bc2100c20b048107fe0f4815083fb1b4c54840bf817e0542000c315000107ee1d08b1a83a7074c20a41f58dfa009c0df858c838f148c0e341d38a3a12140e941f18876303a0f7c3310ef90476140811c83db0ee452d41eb862a01d20f2c311063218920e9c31b07d2) (ReplayFast.packedGroup 6 0x294007851d008e010c17382df0a36011443687e70eb61baa022c00f0a16240a021c0290a16003c025852900661474021874b03f2002a021c033001e00a4285804b0a5218b42d4862f0bbe173c28e800b0a36140402983e30b7e03a403982df05ca0a3402280910086067c08b80510e2901163fa86d70f92011438640918cc6067c3d0407390261fc433a819e80a70f0c409817f0fe1012e28d80e100960f0c40d404b801e012c28e851b032a173c1f180e9104e1b9c16f875b0fb1012e1e2850b095900ce285800f0a5218bc2e7851d0016025428d80ac801f146428d8093001e00cc04a8053108e012c039851b103a1464420846104e2142c2a440739082223443d813f07620d0a025c847001e00cc04a85191082146c402804b10c1014e00780930a3a088c3ad8218806700cc447885d0a3621d4402851901be2102025c07310d100ce28c851b0066212443583af0436105405c81ec806700cc28c88411556174c2dd80e514dd00ce049800f0a360b9c376875b0549003e28d84fd0096003c0198a9510c221bc429832f07c221ec2e985c50a9a067443e40338a32210428e850b00661ec43e187bf087607ba019c00f0a3221040298033012206f442b40918a322104019845b00a60244049403380a6003c28d804b0066218c424843b0a32210456785d90be2056c435403380a6003c28c88410066215c1d580b4806720ec0498053087609c428d85191082142c01985a308c204fc3be403380a61464420851b082a051c01940538126003c28d804b0a32210428588050132116c2308889111a10540a383b901ca06fa007c0530a36024c28c88410a3a142c04e804b001e21d43e1888d066209c4080400f8096027c3dd887b04e2003a04fc3b100e621a40f88882813b224c44787c710fa2214230809184e2168a029c5191082146c048809d082a051c43e8885111e00ce19884fd087600cc1a3805314b90276048851b01261464420851d111e1f1c43e8891030a221204cc27109f5024628d80930a32210428e8091100a21843d8886304e202640bd88648133201443088630876105405c8147076229740fe8a5a8123024428d881c8123024428c8841012610b404c88890006081a04cc519021e210204ac4fd09fe309429c8b58812700a43aa40918052161a047c87f071e2012046c38103c9016e048880900b618cc406808d0fde023c407852b0c6a1534317860b00b6024440488070126201425384d100521d1416f87cb0ebe202c32288eb040605e45894093811a023c407852b0c5e17ec02d80911012148433986d90222064c1718ba508fa1f2c15f880b08b209f40dd81a90e5a0522046c02900b6024c40380910119024e3a2880f0a5618bc2fd805b05be1f2c15f808309062fb40c988e51015024602d880d012600a43a284d3101602440474093901e203429586350a9a13b440683b1100902460c38540811f203c043c00b00b600a40478087100d023e406879b0a2200b43f785270c6a069400540878a8a057415f4085863201d203dc59700060912036c0290216018e319817c80c31c440c387cc80bb130409086b080b700a407b4055836607aa029c539098d01460498566806710ec53a83c70a260cc41f9402f96ba0a14055401d81f200bc00e83ab00a614aa00ec00d105a11e40058033008e03e40168001177a00943c784db00aa1a3c293862f0bf611ec22c8519003a1422019c051005e00cc28880f90756149c029c62f0c6e17042fa83730bc201b40b18150805f00bc016870d005a002c23c84db0f1e014c02ac05512261d9447240558422179c29a84ca80a703e4005802d008e2ef4012800100a601f4089803d07d608040a8841b08420d7c2258b4880a703e4023802d08f200040058bbd0f1e136c2ae8873098e13443f8819109ba1fe2012c50307a20f341e78025011e044c0134047805a002c48487ef0f3614442948635034a2032022c0470fe613c40228a7480a300a4304404582520d1c10e403180521512017c2e5006200bc29586370bea18d42a6802905d208840be86570caa12d4028874301c2129c058815b0b3222dc124838502ca05a4116856b0b260112028c0290cb208842cb802d05e203340da403f89da15dc2294031805208842b9402f805207d2007c4610b5a0212002c78b0ee61da406f875c800300040028031007e0144563805300aa1a540ff800f010608d405187cf058a00ba02ac051158e158a029c051158e158c0298051158e001444a8001006200fc28d8029001e028c1c6889701ae0a1c113820f0479014e0288ac7000a22540008031007e146c1e588f710a20c5c0418a9f004e053c06b816b0ac90146018819a807f00a40824031800a084442d851b00020f2c01888f700f603b454f803d014e03c40548ac70d1614dc028895c806300141088787000a00c402e803f0a0a023c17f88c6807f00c40028ac7112a0f2c0e785648063001442d8001007e2d84018805300aa159c26d813680ab146c1e58a9f000a14141428765118d014e000800516c2104c42d803100a2084428d8b5d043a0b6c546809f12b901461f68b5d050a03fa018c41300c60b12002c0010016146c00083cb000a2b1c02a805300ba0c5c0288a9f006101560028ac70a3600041e581d300aa108c57e805b01ca051404e83eb109e2bec46c405b8106)))) (q (q (ReplayFast.packedGroup 6 0x1c1df4025800e20ca010c007108d00760038852802f001c3ff400f800e1d52006c0071089002e3d580078016003c0148007129201542b9400b801e00a40038031001600342f48945045e01340d1803680270d9c00a400d807a002e00780310052004c28e800b004207ac4538467006a069c48880268017004c0148007001a002c4a24013802e003c00980310052001c4758944802f004c071800f179600a401081eb034e1daa009c015002e004c0078031005200841178596802f003c0188029002e00840f581a70372244400e8025004f165c13e8508804b003c28e8030803b003c0f580210052050200bc0150027001c007803100522514325800f000e00a42f48001102a13c4415400d8052001c2f4400b801e061c0184007805a14ac31785fb000e0edc0884007802e001c0c98bc5001a005c029800b09fe141c00e8503048201f448881d10275002e00b8053001a141c10180250536001c005801d0a56014c00683cd002a005c01680130c5e182c31683cb0782009c22e845b0ea20b7c2e582f10095009e5e48751051600cc2878546804b01a412c4013879a0f3c281803b0049003600e8017024a011c0168111001a009c29586350a9a18bc2e085fb0052002c23d8459033a2542006c52b0c5e17ec0298017005a049408880010052002c006801300fa0df45f68a6b0ea20124131823b018a0b7c025c83d00861f5a024c52b0c6a15343c68842801b14ac31785fb00522fb43a8800d005a11e426d85cb011620f2023c017024a2f12005c047005a014c00b80010092012c005852b0c5e18d42fd85df00a22e940c981110c9223ac094801504721344222843915921fc2028c02d0ff6012e00b81870039012601687fc808f01cc016c0530096005c016822f0a5618bc024889f032601342fd8bed008e0942026c88b041a00de1878036809714ac31785fb17da011c2e580498a5618bc2fd8029008e2fb43a840478052020400b8083005a05641b6822108f2003c000810b177a255420d84b3023e013408481ae802f00a40da80290b2e11e400b852b0c5e17ec0238c270bd9011e00e80290ae6165c17c804711d60052023c0290c1200742cb864b09e101161e38ac90a262af201fc22f04fa0c0c01bc317038100ce0148747039600dc019862f0bf600a43a3881d001e00c401e881505ca0b7c0308bed103100f618a800e806f00cc31a854d0c5e00a43a3881d0cf21fc401b8031007a205403a831300da205c40d82df075a1f3446982f1103206e40b0403d8bf629ac5f688170216206201bc00f103900ce295881c806300c40148017006606cc2b94033802e00c40058029114e06cc01b85968063005c0f5800e802f00740078029002e205400085e8802f1e8c288882b005200c40078033002a005c4a240338876154441c4027804e239200ac829006600fc010803f105200f401980150002208441288ab1021010e0ea852101a500fe2cd8042807b00a43a4803305ca1c4c01784bc806f0c4c18a81c912d900ce014806e80630a7c07c80291291009e03b807d036e09f41778b5d0d9a04b4439400f802a00a41d3800f004e005401483b3048a08a44c7400f802a003c00a8029048a005401481070ae5009e002802708ca00c426e84cf02662d6c1ef8305153a00cc10b818b006b06e40424033804e00c401984b1023500ce31980268063009c0148062804f005401480531291003e0148035001e15ca00ac0270062002c00a803f015200dc019846709160cb425983190622058429a8b5b06ee053a01bc0270062005401f80450052060c47781c30622009c01f8015030600c4022802911de070c00584670152001437b815f071614d4284841501aa03ac05b8562804f00c401f8045004e005401981b90111009e0188047007e011401480750bd100560138015006606e403a4015804e0054009803f025a04c40188045001600f418c803700920144032815305e6012a032c015009200dc03f8a8f00ca06b40598b2103a610740c0811880cb004c0eb84b30191014600584e309ba2a3c0b7404b899214141d24027807e00c40058005004e012c018800b00ce00fc0968131000a00cc4b6830305aa0cca019c031008e00fc0228032809700fc0188047008a002c014804b0bd1009e096806703c6085c16a8303004d012e033807503c60c4410b82d30ded0116005802f8422012c120863d04d606c4022821d00d600ba022c211009609040d8863d04d6019c022404b80ca01dc03e802f008b04b4055403f83ee0084018804700522512018c0510062061c01f802901ee24242f4403f80a2191410b8649025a08bc13e8005007e230c03a403f845e092a018c029006201ec014804a806300a402280310052021c08b8051000a24244a2852b0c6e17d431a854d005225441d788b7094e00fc0b184d105ea1d8c5d6823702a1021e0148075009501ce014804480a3014401080f280a7242402d40518052012c47582f10a5618dc2fa86350a9a18bc0298051101a173c2fd80a517da2202028c00516e2014440240538052012c47582f10a5618dc2fa86350a9a18bc002808f107201461d8803e809715144848944808b06243a1404380521d22019c0290bd1003e0c38244800b003c28e80870a3a003c02385190a3600a40198043008a00143c44045801e142c294862f0b9e) (ReplayFast.packedGroup 5 0x13ba00ac1510186015a008c009041a082444e800d096a005404188510022007428d80390056113401189368073083444e8b2300720b5401bc3030ded008e2da807906f6008c05f401d90a20044104889d001a12d400e802b00ae025c038402b806e00aa00ec851041a2274591803905aa1bdc00e8302806f083444e82570a7e007601b800480230834104889d00a60b6459188ef050a01e402b8010802b0024104889d001a00a400780030036007401d803d00a60b64283801500aa018201ec03d0a7e14640348034807b001c21c800b88ba002c00b803304e20d2428b81c4807700042db8439009600be0378016803b00241018003000e003422e8029001e12ec30885e5005e16dc21c801d009500be0018007001a117400482030976183425a8029001e002c00b80330c020f0c012804900b50076005801709722624031401b8006001c006845d0012080c26884bb0c1618640128021094e005a00cc003000e003422e84bb0c2217940948053004a005c57c823100c5002644e8003000e003422e804105b60b5c094805304de140400c8bdf047a036411f819300ee002400d853f09a2253c01a8ba50bf217ac0d58016803710e4299801b04c2028449b805f006a0114032801c8037076c0ee803a80330b5c28082db0032010444e801b03be09540ec81e1127a075c445824109ca01f4004803b0a7d006e13182d70a0a140413782db00a622740018007001a1174134893d04d6006c29f894f0736031c01a85750079006e0948439009e0e640fd89370aea00d4036804500390036017800c8027222c18183fe8023004c00a80510021000e001815d00d6006c1da81b300e61914222820300ea00d4127894e80eb13440068461097600840128611002e01b42e3834904c615b4599407382ba00a4006800f00d6000c00b8633006a118401080250016134c19784b900c7016c0008032807b01b400b401b977a006c031803c80df0d24010805b15ee178c01285c50c25018e21c815d001a018c0108427078a016a00dc15d06360c4c29b801b0d1501ae029805d00aa14dc44e82db041201860508077029d0176029805d00260054035830b00c101b603481ab0c16186401082130049019621c893700ca01a6269802080cb118445f803280c7000c00b406186fa004202ec05300b90056219801480bb10d400a405588960052029c131002901461ec8014809f019c126402d805200b2025c449002900ee093803a80830a140204031805200c2013c029004d01260068669002a04c4027404781ea005201ec6330069001e003883a8077001c02e4035800e2102018c007045500b60038586804f)) (q (ReplayFast.packedGroup 3 0xa4007800300160174003801706920084012805b078a184c2e185fd0ba208545d2400b8006001c0068029001e0004023800b004a10ec0194009913a00340048203041200441198235000a006c00a8439004600740178052803b0024008889d0406082411a8233000a006c00a84390006001c0068029001e007400f800a804710e40068029001e000c00380010016014c00ec0550135006e0048203041200441198235000a000c00684b50052003c28085190a360b6401a8053003201d401e40158012080c1048011046608d4002801b0a7d0016131889d0006001c006845d009a001400a853f09a212ec30580210c32) (q (ReplayFast.packedGroup 2 0x192409683ff000e1924002864504060064268844500a6000c0068439005e0004038839d041208bc1788243123207fc02182c700b2039a002c0070c8a083410482030c9204b413e851d045e0bc40018083007e0c0c46180050119001e00480070a62002c033812d05a60b44009400b8696001e0048537001a) (ReplayFast.packedGroup 1 0xb40188027000e147413e8645041a08bc178800100fa00da000c0070a3a09f41818007045e0bc4322820d0dee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19542 : (runProg 6 (evenMask 217) (s19542,get4 s19542 0) p19542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h112 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have good : Claims4 f s19542 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5608 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),(R Z7592 u28 28),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2224,Z3782⟩,⟨⟨Z292,(R Z5832 u120 120),Z292,Z292⟩,(R u121 Z1277 121),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R Z541 u79 79),Z6941,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u98 (R u65 Z1694 65) 98),(R u121 Z2957 121),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),Z7210,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3441,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5626 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z7647 u28 28),Z1076,Z1076⟩,Z2306,Z3833⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z6734 u74 74),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1355,Z2652,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R Z593 u74 74),Z7002,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R u98 Z1761 98) u100 100),(R u121 Z3059 121),Z5260⟩,⟨⟨(R Z888 u20 20),Z7284,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2023 71),Z3546,(R (R (R Z5436 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7754 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2408,Z3881⟩,⟨⟨(R u71 Z366 71),Z6779,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1393,Z2758,(R Z4892 u124 124)⟩,⟨⟨Z653,(R Z7075 u74 74),Z653,Z653⟩,(R u36 Z1825 36),Z3317,(R Z5338 u124 124)⟩,⟨⟨Z910,Z7416,Z910,Z910⟩,Z2083,Z3672,(R (R Z5491 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5759 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R Z7833 u44 44),Z1177,Z1177⟩,(R u57 Z2518 57),(R Z4306 u124 124)⟩,⟨⟨Z453,(R (R Z6846 u28 28) u52 52),Z453,Z453⟩,(R u62 (R u30 Z1509 30) 62),(R u127 Z2865 127),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z7154 u44 44) u74 74),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1914,Z3375,(R Z5371 u124 124)⟩,⟨⟨(R u84 Z1002 84),(R Z7497 u44 44),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z3737,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5612 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z7598,Z1051,Z1051⟩,Z2237,Z3801⟩,⟨⟨Z296,(R (R Z5841 u112 112) u124 124),Z296,Z296⟩,Z1288,(R u98 Z2602 98),(R (R (R Z4458 u32 32) u96 96) u120 120)⟩,⟨⟨Z546,Z6964,Z546,Z546⟩,(R u65 Z1701 65),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5218⟩,⟨⟨(R u65 Z851 65),Z7241,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1992 7),Z3471,Z5403⟩⟩,⟨⟨⟨Z35,(R (R (R Z5630 u32 32) u96 96) u124 124),Z35,Z35⟩,⟨(R u30 Z1081 30),(R Z7671 u52 52),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2318 u46 46) u61 61),Z3840⟩,⟨⟨(R u7 Z338 7),(R Z6741 u74 74),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1364 u28 28),Z2661,(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z599,(R Z7020 u52 52),Z599,Z599⟩,(R u36 Z1767 36),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5286⟩,⟨⟨Z895,Z7313,Z895,Z895⟩,(R u36 Z2036 36),Z3572,(R (R (R Z5440 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5715 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z7761 u28 28) u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u127 Z2439 127),Z4014⟩,⟨⟨(R u1 Z389 1),Z6788,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1434 84),(R (R Z2767 u118 118) u125 125),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z680,(R Z7088 u74 74),Z680,Z680⟩,Z1879,Z3326,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z932,Z7437,Z932,Z932⟩,(R u57 Z2097 57),Z3689,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5784 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1209 84),(R (R Z7844 u44 44) u52 52),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2541 121),(R Z4342 u112 112)⟩,⟨⟨Z459,Z6869,Z459,Z459⟩,(R u62 (R u30 Z1520 30) 62),(R Z2874 u120 120),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨Z776,(R Z7164 u74 74),Z776,Z776⟩,Z1922,Z3386,Z5376⟩,⟨⟨(R u84 Z1009 84),(R Z7518 u44 44),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u98 Z2164 98),Z3756,(R Z5557 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5617 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R Z7614 u44 44),Z1058,Z1058⟩,Z2241,Z3808⟩,⟨⟨(R u71 Z318 71),(R (R Z5860 u120 120) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1312 u28 28) u58 58),Z2632,Z4598⟩,⟨⟨Z557,(R Z6982 u28 28),Z557,Z557⟩,(R u98 Z1744 98),(R u57 Z3022 57),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z7253 u28 28) u44 44),Z859,Z859⟩,(R u71 Z2010 71),Z3495,(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1090 30),Z7713,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R (R Z2342 u110 110) u125 125),Z3860⟩,⟨⟨(R u7 Z342 7),(R (R Z6746 u52 52) u74 74),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1372,(R u84 Z2696 84),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨Z635,(R (R Z7032 u44 44) u52 52),Z635,Z635⟩,(R u36 Z1773 36),(R u128 (R u127 Z3244 127) 128),(R Z5308 u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z7355 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u36 Z2047 36),Z3627,(R Z5471 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5722 u120 120),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R Z7768 u28 28) u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2463,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u1 Z402 1),(R Z6802 u44 44),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1485,Z2825,(R Z4964 u124 124)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7102 u74 74),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1893,Z3339,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R u84 Z945 84),(R (R Z7449 u28 28) u44 44),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 Z2119 121),Z3710,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z269,(R Z5796 u112 112),Z269,Z269⟩,(R u57 Z1239 57),(R u121 Z2548 121),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z503,(R (R Z6879 u44 44) u52 52),Z503,Z503⟩,(R u127 Z1592 127),(R (R Z2902 u54 54) u64 64),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z7181,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,(R (R Z1948 u46 46) u54 54),Z3413,(R Z5383 u112 112)⟩,⟨⟨(R u84 Z1013 84),Z7547,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2209,Z3760,(R (R Z5599 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5621 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z7624,Z1070,Z1070⟩,(R (R Z2292 u100 100) u124 124),Z3827⟩,⟨⟨(R u71 Z326 71),Z6726,(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1338 u74 74) u122 122),Z2642,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z579,(R Z6996 u28 28),Z579,Z579⟩,(R u98 Z1757 98),(R u127 (R u121 Z3055 121) 127),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z883,(R Z7274 u44 44),Z883,Z883⟩,(R u71 Z2018 71),Z3505,(R (R Z5432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z7737 u28 28) u44 44),Z1114,Z1114⟩,Z2401,Z3864⟩,⟨⟨(R u71 Z362 71),(R Z6760 u44 44),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1389,(R (R Z2740 u54 54) u61 61),(R Z4866 u124 124)⟩,⟨⟨(R Z649 u79 79),(R (R Z7049 u44 44) u74 74),(R Z649 u79 79),(R Z649 u79 79)⟩,(R Z1813 u100 100),(R u127 Z3254 127),Z5318⟩,⟨⟨(R u84 Z906 84),(R Z7381 u52 52),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3653,(R Z5478 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5732 u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1167 71),(R Z7821 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2507,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u65 Z431 65),Z6834,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1496 u94 94) u125 125),Z2838,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1902,Z3355,Z5365⟩,⟨⟨(R u84 Z997 84),Z7474,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2126 121),Z3719,(R (R (R Z5518 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5804 u120 120),Z288,Z288⟩,(R u121 Z1270 121),Z2560,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z522,Z6910,Z522,Z522⟩,(R u1 Z1672 1),(R u57 Z2947 57),Z5200⟩,⟨⟨(R u1 Z817 1),(R Z7198 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u98 Z1963 98),Z3425,(R Z5388 u124 124)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7562 u44 44) u52 52),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2214 u44 44),Z3775,(R (R Z5603 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5609 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z7593 u28 28) u44 44),Z1023,Z1023⟩,Z2225,Z3784⟩,⟨⟨Z293,(R Z5833 u124 124),Z293,Z293⟩,(R u121 Z1279 121),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z543,Z6954,Z543,Z543⟩,(R u98 (R u65 Z1695 65) 98),(R u121 Z2961 121),Z5214⟩,⟨⟨(R u65 Z845 65),(R Z7211 u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),Z3443,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5627 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z7650 u28 28) u52 52),Z1077,Z1077⟩,Z2308,Z3835⟩,⟨⟨(R u7 Z335 7),(R Z6735 u74 74),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1358,Z2655,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R Z594 u74 74),Z7004,(R Z594 u74 74),(R Z594 u74 74)⟩,(R (R u98 Z1762 98) u100 100),(R u121 Z3060 121),(R Z5266 u124 124)⟩,⟨⟨(R u84 Z891 84),(R Z7285 u52 52),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2024,Z3547,(R (R Z5437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z7755 u28 28) u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2423,Z3895⟩,⟨⟨(R u71 Z368 71),Z6780,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1422 84),Z2761,(R Z4896 u124 124)⟩,⟨⟨Z657,(R Z7077 u74 74),Z657,Z657⟩,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z3319,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z915,Z7418,Z915,Z915⟩,(R u57 Z2086 57),Z3674,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5766 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z7835 u52 52),Z1182,Z1182⟩,(R u57 Z2524 57),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z454,(R Z6847 u28 28),Z454,Z454⟩,(R u62 (R u30 Z1510 30) 62),(R u127 Z2866 127),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z7156 u52 52) u74 74),Z758,Z758⟩,Z1919,Z3382,Z5373⟩,⟨⟨(R u84 Z1003 84),Z7505,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3738,(R Z5544 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5613 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R Z7601 u44 44),Z1053,Z1053⟩,Z2238,Z3803⟩,⟨⟨(R u7 Z314 7),(R (R Z5847 u112 112) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1293 30),(R (R Z2608 u118 118) u122 122),(R (R (R Z4462 u32 32) u96 96) u124 124)⟩,⟨⟨Z547,Z6966,Z547,Z547⟩,(R u65 Z1703 65),Z3018,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z7243,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1995 7),Z3489,(R Z5405 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z7692 u28 28),Z1082,Z1082⟩,(R (R Z2319 u46 46) u61 61),Z3854⟩,⟨⟨(R u7 Z339 7),(R Z6742 u74 74),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1365 u28 28),Z2662,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z621,Z7028,Z621,Z621⟩,(R u36 Z1768 36),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5288⟩,⟨⟨Z897,Z7325,Z897,Z897⟩,(R u36 Z2041 36),Z3579,(R (R (R Z5441 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5718 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z7763 u28 28) u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u127 Z2441 127),(R Z4022 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z6789 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1443 u96 96) u124 124),(R (R Z2769 u118 118) u125 125),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z7090 u74 74),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1883,Z3328,(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨Z935,Z7439,Z935,Z935⟩,(R u121 Z2112 121),Z3696,(R (R Z5511 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5786 u120 120) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R Z7845 u44 44),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2542 121),(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z462,(R Z6874 u44 44),Z462,Z462⟩,(R (R u30 Z1521 30) u32 32),Z2888,Z5023⟩,⟨⟨(R Z779 u32 32),(R (R Z7165 u52 52) u74 74),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1923,Z3388,Z5378⟩,⟨⟨(R u84 Z1010 84),(R Z7526 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3757,(R Z5559 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1060,(R Z7616 u52 52),Z1060,Z1060⟩,Z2272,Z3823⟩,⟨⟨(R u71 Z319 71),(R (R Z5869 u120 120) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1316,Z2633,Z4626⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z6985,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u98 Z1746 98),(R u57 Z3032 57),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z864,(R (R Z7255 u28 28) u52 52),Z864,Z864⟩,(R u71 Z2012 71),Z3498,Z5420⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z7714 u44 44),Z1103,Z1103⟩,(R (R Z2344 u110 110) u125 125),Z3861⟩,⟨⟨(R u7 Z343 7),Z6749,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1373,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4852 u112 112)⟩,⟨⟨Z644,(R (R Z7043 u28 28) u74 74),Z644,Z644⟩,Z1791,(R u128 (R u127 Z3245 127) 128),Z5313⟩,⟨⟨(R u84 Z903 84),(R Z7356 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u36 Z2049 36),Z3645,Z5473⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5723 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u71 Z1158 71),Z7776,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4230⟩,⟨⟨(R u65 Z424 65),(R Z6808 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1487,Z2826,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),(R Z7121 u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1894,Z3351,(R (R (R Z5349 u32 32) u96 96) u120 120)⟩,⟨⟨(R u84 Z948 84),(R Z7450 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u121 Z2121 121),Z3712,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5799 u112 112) u120 120),Z270,Z270⟩,(R u57 Z1248 57),(R u121 Z2550 121),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z514,(R Z6894 u74 74),Z514,Z514⟩,(R u127 Z1594 127),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5193⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z7192 u28 28),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,(R (R (R Z1950 u34 34) u46 46) u54 54),Z3418,Z5384⟩,⟨⟨(R u84 Z1014 84),(R Z7548 u44 44),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R Z2210 u44 44),Z3761,(R (R Z5600 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,(R (R Z7628 u44 44) u52 52),Z1072,Z1072⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3828⟩,⟨⟨(R u71 Z328 71),(R Z6729 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2643,Z4740⟩,⟨⟨Z582,(R (R Z6997 u28 28) u44 44),Z582,Z582⟩,(R u98 Z1758 98),(R u127 (R u121 Z3056 121) 127),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R Z885 u20 20),(R Z7276 u52 52),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2019 71),Z3517,(R (R Z5433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1123 u94 94),(R Z7749 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2402,Z3866⟩,⟨⟨(R u71 Z363 71),(R Z6762 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1390,(R (R Z2741 u54 54) u61 61),(R Z4874 u124 124)⟩,⟨⟨Z650,(R (R Z7051 u52 52) u74 74),Z650,Z650⟩,(R Z1814 u100 100),(R u127 Z3256 127),(R Z5320 u112 112)⟩,⟨⟨Z907,(R (R Z7393 u44 44) u52 52),Z907,Z907⟩,(R (R Z2078 u100 100) u112 112),Z3656,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5734 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1169 71),(R Z7823 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2509 57),Z4282⟩,⟨⟨(R Z436 u74 74),(R Z6841 u28 28),(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1497 u94 94) u125 125),(R Z2851 u63 63),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z7140 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1903,Z3357,(R Z5366 u112 112)⟩,⟨⟨(R u84 Z998 84),(R Z7481 u52 52),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2128 121),Z3722,(R (R (R Z5519 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5812 u124 124),Z289,Z289⟩,(R u121 Z1271 121),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z529,Z6912,Z529,Z529⟩,(R Z1680 u34 34),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5202⟩,⟨⟨(R u1 Z823 1),(R Z7200 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1974 u110 110) u118 118),Z3427,(R Z5390 u112 112)⟩,⟨⟨(R u84 Z1018 84),(R Z7574 u44 44),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2219,Z3776,(R (R Z5604 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z7594 u28 28),Z1044,Z1044⟩,Z2232,Z3786⟩,⟨⟨Z294,(R (R Z5835 u120 120) u124 124),Z294,Z294⟩,(R u121 Z1280 121),(R u98 Z2589 98),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R Z544 u79 79),(R Z6955 u44 44),(R Z544 u79 79),(R Z544 u79 79)⟩,(R u65 Z1698 65),(R u121 Z2962 121),(R Z5215 u112 112)⟩,⟨⟨(R u65 Z847 65),Z7220,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3469,(R (R Z5400 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5628 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1078 30),Z7667,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2310,Z3837⟩,⟨⟨(R u7 Z336 7),(R Z6737 u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1361,Z2659,(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R Z596 u74 74),Z7017,(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R u98 Z1764 98) u100 100),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5279⟩,⟨⟨(R u84 Z892 84),(R (R Z7288 u44 44) u52 52),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2030,Z3550,(R (R Z5438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z7757 u28 28) u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2426 u63 63),Z3939⟩,⟨⟨(R u71 Z369 71),Z6782,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1423,Z2764,(R Z4899 u124 124)⟩,⟨⟨Z663,(R (R Z7078 u44 44) u74 74),Z663,Z663⟩,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3321,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z917,Z7427,Z917,Z917⟩,(R u57 Z2089 57),Z3675,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5777 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z7838 u44 44) u52 52),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u121 Z2535 121),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z455,Z6851,Z455,Z455⟩,(R u62 (R u30 Z1518 30) 62),(R u127 Z2868 127),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z765,(R Z7158 u74 74),Z765,Z765⟩,Z1920,Z3384,Z5374⟩,⟨⟨(R u84 Z1005 84),(R Z7508 u44 44),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3739,(R Z5548 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,Z7612,Z1054,Z1054⟩,Z2239,Z3805⟩,⟨⟨(R u7 Z316 7),(R (R Z5848 u112 112) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1294 30),Z2613,(R (R (R Z4464 u32 32) u96 96) u124 124)⟩,⟨⟨Z548,Z6975,Z548,Z548⟩,(R u65 Z1704 65),(R u57 Z3020 57),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z7250 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1997 7),Z3491,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1087 30),(R (R Z7693 u28 28) u44 44),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R Z2320 u46 46) u61 61),Z3858⟩,⟨⟨(R u7 Z340 7),(R Z6743 u74 74),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1368,Z2664,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨Z631,(R Z7029 u52 52),Z631,Z631⟩,(R u36 Z1770 36),(R u128 (R u127 Z3242 127) 128),(R Z5290 u124 124)⟩,⟨⟨Z899,(R Z7343 u28 28),Z899,Z899⟩,(R u36 Z2042 36),Z3602,(R Z5461 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u127 Z2444 127),(R Z4042 u124 124)⟩,⟨⟨(R u1 Z398 1),Z6790,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,(R (R Z2770 u118 118) u125 125),(R Z4950 u124 124)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z7091 u44 44) u74 74),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1885,Z3335,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨(R Z938 u20 20),(R Z7446 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2115 121),Z3707,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5790,Z247,Z247⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z7849 u44 44) u52 52),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u121 Z2544 121),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z496,Z6875,Z496,Z496⟩,Z1553,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5027 u124 124)⟩,⟨⟨(R Z783 u32 32),(R Z7166 u74 74),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1924,Z3390,(R Z5379 u120 120)⟩,⟨⟨(R u84 Z1011 84),(R (R Z7527 u28 28) u44 44),(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z2189,Z3758,(R Z5563 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5619 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,Z7618,Z1064,Z1064⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3824⟩,⟨⟨(R u71 Z321 71),(R Z6713 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1336 u94 94) u122 122),(R Z2634 u52 52),(R Z4654 u112 112)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z6988 u44 44),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u98 Z1755 98),(R u57 Z3033 57),(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨Z871,Z7260,Z871,Z871⟩,(R u71 Z2013 71),Z3500,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5638 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z7718,Z1105,Z1105⟩,(R (R Z2345 u110 110) u125 125),Z3862⟩,⟨⟨(R u7 Z344 7),(R Z6754 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1379,Z2719,(R Z4856 u120 120)⟩,⟨⟨(R Z646 u79 79),(R Z7046 u74 74),(R Z646 u79 79),(R Z646 u79 79)⟩,Z1805,(R u128 (R u127 Z3246 127) 128),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R u84 Z904 84),Z7377,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2050,Z3647,(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5729 u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u71 Z1161 71),Z7777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u65 Z428 65),Z6813,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1490,Z2828,(R Z4977 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z7123 u74 74),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1899,Z3352,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨⟨(R u84 Z952 84),Z7454,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2123 121),Z3713,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨Z285,(R (R Z5800 u112 112) u124 124),Z285,Z285⟩,(R u121 Z1265 121),(R u121 Z2551 121),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z515,(R Z6896 u74 74),Z515,Z515⟩,(R u127 Z1597 127),(R u57 Z2939 57),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z7195,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u98 Z1951 98),Z3422,Z5386⟩,⟨⟨(R u84 Z1015 84),(R Z7550 u52 52),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z2212 u44 44),Z3762,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,Z7636,Z1074,Z1074⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3829⟩,⟨⟨(R u71 Z329 71),(R Z6731 u74 74),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2649,(R Z4748 u120 120)⟩,⟨⟨Z590,(R (R Z6999 u28 28) u52 52),Z590,Z590⟩,(R (R u98 Z1759 98) u100 100),(R u127 (R u121 Z3057 121) 127),(R (R (R Z5244 u32 32) u96 96) u120 120)⟩,⟨⟨(R Z886 u20 20),Z7278,(R Z886 u20 20),(R Z886 u20 20)⟩,(R u71 Z2021 71),Z3521,(R (R Z5434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5643 u32 32) u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z7750 u28 28) u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2403,Z3868⟩,⟨⟨(R u71 Z364 71),Z6764,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1391,(R (R Z2744 u54 54) u61 61),(R Z4881 u124 124)⟩,⟨⟨(R Z651 u79 79),(R Z7061 u74 74),(R Z651 u79 79),(R Z651 u79 79)⟩,(R Z1815 u100 100),(R u127 Z3257 127),Z5323⟩,⟨⟨Z908,Z7404,Z908,Z908⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3658,(R Z5485 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5736 u112 112) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z7827 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2512 57),(R Z4286 u112 112)⟩,⟨⟨Z443,(R Z6843 u28 28),Z443,Z443⟩,(R (R Z1498 u94 94) u125 125),(R u127 Z2862 127),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z7152 u74 74),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1905,Z3372,Z5367⟩,⟨⟨(R u84 Z999 84),(R (R Z7484 u44 44) u52 52),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2131,Z3733,Z5532⟩⟩,⟨⟨⟨Z290,(R (R Z5814 u120 120) u124 124),Z290,Z290⟩,(R u121 Z1274 121),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z535,Z6925,Z535,Z535⟩,(R u98 (R u65 Z1689 65) 98),(R u121 Z2955 121),Z5204⟩,⟨⟨(R u1 Z825 1),(R Z7205 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1977,Z3428,Z5393⟩,⟨⟨(R u84 Z1019 84),Z7581,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2220,Z3778,(R (R (R Z5605 u32 32) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5611 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R (R Z7595 u28 28) u52 52),Z1046,Z1046⟩,Z2236,Z3789⟩,⟨⟨Z295,(R (R Z5840 u112 112) u120 120),Z295,Z295⟩,Z1282,(R u98 Z2596 98),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R Z545 u79 79),(R Z6961 u28 28),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u65 Z1700 65),(R u121 Z2963 121),Z5216⟩,⟨⟨(R u65 Z849 65),Z7222,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3470,(R (R Z5401 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z7668,Z1079,Z1079⟩,(R (R Z2316 u46 46) u61 61),Z3839⟩,⟨⟨(R u7 Z337 7),(R (R Z6738 u28 28) u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1363 u28 28),Z2660,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R Z598 u74 74),(R Z7018 u44 44),(R Z598 u74 74),(R Z598 u74 74)⟩,Z1765,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5285 u112 112)⟩,⟨⟨(R u84 Z894 84),Z7300,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u36 Z2035 36),Z3564,(R (R Z5439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z7759 u28 28) u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2438,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z6783 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1428 84),(R (R Z2766 u118 118) u125 125),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u30 Z664 30),(R (R Z7080 u52 52) u74 74),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1871,Z3325,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z928,(R Z7434 u28 28),Z928,Z928⟩,(R u57 Z2095 57),Z3677,(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5781 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z7843 u44 44),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u121 Z2538 121),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z456,Z6864,Z456,Z456⟩,(R u62 (R u30 Z1519 30) 62),(R u127 Z2869 127),(R (R (R Z4988 u32 32) u96 96) u120 120)⟩,⟨⟨Z771,(R (R Z7163 u44 44) u74 74),Z771,Z771⟩,Z1921,Z3385,(R Z5375 u112 112)⟩,⟨⟨(R u84 Z1007 84),Z7517,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z3750,Z5553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,Z7613,Z1056,Z1056⟩,Z2240,Z3806⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u30 Z1305 30),Z2629,(R Z4594 u112 112)⟩,⟨⟨Z551,(R Z6978 u44 44),Z551,Z551⟩,(R u98 Z1743 98),(R u57 Z3021 57),(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z7252 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2007 71),Z3493,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z7698,Z1088,Z1088⟩,Z2336,Z3859⟩,⟨⟨(R u7 Z341 7),(R (R Z6744 u44 44) u74 74),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1370,Z2665,(R (R (R Z4835 u32 32) u96 96) u120 120)⟩,⟨⟨Z632,Z7030,Z632,Z632⟩,(R u36 Z1771 36),(R u128 (R u127 Z3243 127) 128),(R (R Z5296 u112 112) u124 124)⟩,⟨⟨(R u84 Z901 84),Z7346,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2044,Z3613,(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5721,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z7765 u28 28) u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2449 u79 79) u112 112),(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R u1 Z401 1),(R Z6791 u52 52),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1484,(R Z2771 u125 125),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z7100 u74 74),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1888,Z3337,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z7448 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2117 121),Z3708,(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R Z5794 u124 124),Z268,Z268⟩,Z1235,(R u121 Z2547 121),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z499,(R Z6876 u52 52),Z499,Z499⟩,Z1590,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5034 u124 124)⟩,⟨⟨Z795,(R (R (R Z7168 u44 44) u52 52) u74 74),Z795,Z795⟩,(R (R (R Z1945 u34 34) u46 46) u54 54),Z3412,(R Z5380 u124 124)⟩,⟨⟨(R u84 Z1012 84),Z7532,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2207,Z3759,(R (R Z5598 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5620 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,(R Z7623 u44 44),Z1067,Z1067⟩,(R (R Z2291 u112 112) u124 124),Z3826⟩,⟨⟨(R u71 Z322 71),Z6716,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2635 u52 52),(R (R Z4662 u112 112) u120 120)⟩,⟨⟨Z578,(R Z6994 u28 28),Z578,Z578⟩,(R u98 Z1756 98),(R u57 Z3034 57),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z873,Z7273,Z873,Z873⟩,(R u71 Z2016 71),Z3501,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5639 u32 32) u96 96),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1108,(R Z7725 u52 52),Z1108,Z1108⟩,(R (R Z2346 u110 110) u125 125),Z3863⟩,⟨⟨(R u71 Z361 71),Z6759,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1388,Z2735,(R Z4857 u124 124)⟩,⟨⟨(R Z647 u79 79),(R Z7048 u74 74),(R Z647 u79 79),(R Z647 u79 79)⟩,Z1808,(R u128 (R u127 Z3247 127) 128),Z5316⟩,⟨⟨(R u84 Z905 84),Z7378,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2054,Z3649,Z5476⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5730 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1165 71),(R Z7787 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u65 Z430 65),(R Z6825 u44 44),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1495 u94 94) u125 125),Z2829,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R (R Z7132 u28 28) u74 74),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1900,Z3353,Z5363⟩,⟨⟨Z969,(R Z7472 u52 52),Z969,Z969⟩,(R u121 Z2125 121),Z3716,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z5803,Z287,Z287⟩,(R u121 Z1268 121),Z2556,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z519,(R Z6907 u28 28),Z519,Z519⟩,(R (R Z1600 u79 79) u96 96),(R u57 Z2945 57),Z5199⟩,⟨⟨(R u1 Z814 1),Z7197,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u98 Z1957 98),Z3424,(R Z5387 u120 120)⟩,⟨⟨(R u84 Z1016 84),(R Z7559 u52 52),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R Z2213 u44 44),Z3763,(R (R Z5602 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R Z7639 u44 44),Z1075,Z1075⟩,Z2295,Z3830⟩,⟨⟨(R u71 Z332 71),(R Z6733 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,Z2651,(R Z4749 u124 124)⟩,⟨⟨Z591,(R Z7000 u28 28),Z591,Z591⟩,(R (R u98 Z1760 98) u100 100),(R u121 Z3058 121),(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z7283 u44 44),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2022 71),Z3545,(R (R Z5435 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5644 u32 32) u96 96) u120 120),Z88,Z88⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z7752 u28 28) u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2406,Z3875⟩,⟨⟨(R u71 Z365 71),Z6774,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1392,Z2757,(R (R Z4886 u112 112) u120 120)⟩,⟨⟨Z652,(R (R Z7072 u28 28) u74 74),Z652,Z652⟩,(R Z1816 u100 100),(R u127 (R Z3263 u125 125) 127),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z909,Z7406,Z909,Z909⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3661,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5750 u120 120) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z7828 u44 44) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2515 57),(R Z4288 u112 112)⟩,⟨⟨Z444,(R (R Z6844 u28 28) u44 44),Z444,Z444⟩,(R u62 (R u30 Z1507 30) 62),Z2863,(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R u7 Z723 7),(R Z7153 u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1911,Z3373,(R Z5370 u120 120)⟩,⟨⟨(R u84 Z1001 84),Z7494,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2136,Z3735,Z5533⟩⟩,⟨⟨⟨Z291,(R Z5817 u112 112),Z291,Z291⟩,(R u121 Z1276 121),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R Z540 u79 79),Z6939,(R Z540 u79 79),(R Z540 u79 79)⟩,(R u98 (R u65 Z1692 65) 98),(R u121 Z2956 121),Z5208⟩,⟨⟨(R u1 Z827 1),Z7208,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1981 7),Z3437,(R Z5394 u120 120)⟩,⟨⟨(R u84 Z1020 84),(R Z7590 u28 28),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2222,Z3780,(R (R (R Z5606 u32 32) u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19542 ok19542)
