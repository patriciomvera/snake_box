import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155772080156) (lf 90117) (lf 90117)) (node (lf 12953428137) (lf 105565330604086) (lf 12953428137) (lf 12953428137)) (node (lf 9076770979996205891734) (lf 136354877866086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162407) (lf 7231844334202947633172) (lf 3162407) (lf 3162407))) (node (node (lf 253969) (lf 7896161319033439420456) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 954865382295502906) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 1130525562596212762) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163))) (node (node (lf 118757994446984) (lf 8486367059599694495788) (lf 118757994446984) (lf 118757994446984)) (node (lf 126458200121538) (lf 1116998268758032448) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177963) (lf 1130517869235929162) (lf 16175177963) (lf 16175177963)) (node (lf 954857684640038923) (lf 999917870841004094) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 7969930263337716285448) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 7084324429206577840156))) (node (node (node (lf 106663500726404) (lf 7084324435803647606824) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 1130511267736879112) (lf 14564384981) (lf 14564384981)) (node (lf 3522869) (lf 720658407912374294) (lf 3522869) (lf 3522869))) (node (node (lf 10403111059) (lf 1080956277062664232) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8634085135074296856634) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976446263456) (lf 936838890701586468) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457383) (lf 7969930278730879074340) (lf 3457383) (lf 3457383))) (node (node (lf 1286173) (lf 9150548925446248644652) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 8265105227498765598796) (lf 1663051) (lf 1663051)) (node (lf 16175145169) (lf 7305541231908302716936) (lf 16175145169) (lf 16175145169)) (node (lf 864791188308672523) (lf 7969930297422576746566) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 99517145063587) (lf 963869283015376948) (lf 99517145063587) (lf 99517145063587)) (node (lf 131956429430988) (lf 14362116182) (lf 131956429430988) (lf 131956429430988)) (node (lf 1007677) (lf 7453151215494289850380) (lf 1007677) (lf 1007677)) (lf 8486313007608072929308))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (node (lf 134152566751380) (lf 1035927976699265078) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245066907) (lf 76974068842508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 8191237156723686408214) (lf 3342663) (lf 3342663))) (node (node (lf 14295474325) (lf 8264952087519248678956) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 7896125303430559924288) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 138002668585002) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 972886377069330470) (lf 3424627) (lf 3424627))) (node (node (lf 121506572230805) (lf 128654404042796) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388921925) (lf 9150621000632472748108) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 7305649318299359805448) (lf 2007219) (lf 2007219)) (lf 116554944118795)) (node (node (lf 1384489) (lf 1080962874132430900) (lf 1384489) (lf 1384489)) (node (lf 48933972369477) (lf 126458467762266) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 7969714092754625363980) (lf 3178761) (lf 3178761)) (lf 7527109337371195686940))) (node (node (node (lf 614411) (lf 7527136365566029725736) (lf 614411) (lf 614411)) (node (lf 16510279830) (lf 7896071256936496496698) (lf 16510279830) (lf 16510279830)) (node (lf 14832738461) (lf 137998775959574) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 999883785980330010) (lf 3424597) (lf 3424597))) (node (node (lf 14429905047) (lf 7084387488397454164012) (lf 14429905047) (lf 14429905047)) (node (lf 55531042021381) (lf 8265105220901695832128) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803241) (lf 891820486613844036) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506557) (lf 15570157610) (lf 3506557) (lf 3506557))) (node (node (lf 6375596059) (lf 7084387492795500675124) (lf 6375596059) (lf 6375596059)) (node (lf 121510062301325) (lf 8634085149367948017748) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040053) (lf 891787497708175368) (lf 2040053) (lf 2040053)) (lf 15704342539)) (node (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 131956428636256) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 7674737324360576057356) (lf 3162391) (lf 3162391)) (lf 8855301932278463594524)))) (node (node (node (node (lf 286731) (lf 1116978477548732444) (lf 286731) (lf 286731)) (node (lf 131954281644200) (lf 918834386253217846) (lf 131954281644200) (lf 131954281644200)) (node (lf 53332287348821) (lf 136355548954736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 127553281245204) (lf 3309863) (lf 3309863))) (node (node (lf 2214731789) (lf 8634031081983163662376) (lf 2214731789) (lf 2214731789)) (node (lf 16778748082) (lf 9150539925943575281722) (lf 16778748082) (lf 16778748082)) (node (lf 1585320401457315872) (lf 137999447212064) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473761) (lf 972867685371396132) (lf 3473761) (lf 3473761))) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294601) (lf 9150639008433912496192) (lf 4765294601) (lf 4765294601)) (node (lf 16175177901) (lf 138002266177610) (lf 16175177901) (lf 16175177901)) (node (lf 1053936877918584843) (lf 15570157630) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 15235063971) (lf 8486421107193269551156) (lf 15235063971) (lf 15235063971)) (node (lf 7583965263) (lf 8855419057754612645974) (lf 7583965263) (lf 7583965263)) (node (lf 136905775456473) (lf 1044953869933281288) (lf 136905775456473) (lf 136905775456473)) (lf 774704904525938716))) (node (node (node (lf 2483101701) (lf 6715425583125804515368) (lf 2483101701) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 8855401025763917086774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930389) (lf 1130517864806744072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309881) (lf 82467533144086) (lf 3309881) (lf 3309881))) (node (node (lf 1220629) (lf 9150638995239772962856) (lf 1220629) (lf 1220629)) (node (lf 1432179320012849182) (lf 1080966172667314234) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 7181475939) (lf 8254898214) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 1044957170347261988) (lf 3457387) (lf 3457387))) (node (node (lf 15944730714125) (lf 8486511174787770613804) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 675614715057192968) (lf 974947) (lf 974947)) (node (lf 954865381221548043) (lf 127556637278278) (lf 954865381221548043) (lf 954865381221548043))) (node (node (lf 99517145063557) (lf 117659824472116) (lf 99517145063557) (lf 99517145063557)) (node (lf 6107603027) (lf 8855491115348650704982) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1044916486805815308) (lf 2056413) (lf 2056413)) (lf 6863008536317934354460))) (node (node (node (lf 73735) (lf 7896026211044618059816) (lf 73735) (lf 73735)) (node (lf 3691405335) (lf 12214632502) (lf 3691405335) (lf 3691405335)) (node (lf 9224371956933029609626) (lf 909804098797781004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490121) (lf 1044949472826228758) (lf 3490121) (lf 3490121))) (node (node (lf 99516339626117) (lf 8855247897879028072492) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235342531) (lf 9150503900445091135552) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 107759991816254) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408249) (lf 999917870841004070) (lf 3408249) (lf 3408249))) (node (node (lf 121506572181645) (lf 7084369478396991160372) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495239061920104460) (lf 9150666036628746534988) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 1044925282630533128) (lf 2023603) (lf 2023603)) (lf 117654455762955)) (node (node (lf 2751766537) (lf 9150620987438333214772) (lf 2751766537) (lf 2751766537)) (node (lf 12544308434414017740820) (lf 131956025983066) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293449) (lf 882782497342308364) (lf 3293449) (lf 3293449)) (lf 8264979100320919928860))) (node (node (node (lf 80999653353768227677749252) (lf 8265006128515753967656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8120623157) (lf 8633941019886220738618) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001999) (lf 1130512368188047382) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359063) (lf 1044949473094664218) (lf 3359063) (lf 3359063))) (node (node (lf 14563860629) (lf 837764095402262572) (lf 14563860629) (lf 14563860629)) (node (lf 954875284410613892) (lf 9150548936441364922432) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093864) (lf 972885279906660420) (lf 136355080093864) (lf 136355080093864)) (node (lf 954848888546885643) (lf 999906875724562494) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 1318945) (lf 9150422829054728552500) (lf 1318945) (lf 1318945)) (node (lf 8117504253868195217548) (lf 1053958868151599188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 74774173171720) (lf 8121147495) (lf 8121147495)) (lf 6715371533333206204444)) (node (node (lf 1351112876580175884) (lf 9150422830154240180278) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 103367511432038939215151126) (lf 1117019159478976612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 1044953870201716748) (lf 3195163) (lf 3195163)) (lf 112160655638556)))) (node (node (node (node (lf 548899) (lf 126454307012636) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1130484879457419272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 7969876226739257507860) (lf 3440941) (lf 3440941))) (node (node (lf 5436088337) (lf 8486466136592473571368) (lf 5436088337) (lf 5436088337)) (node (lf 4094124085) (lf 9150548933142830039098) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179297) (lf 1130517866417356832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391845) (lf 882795691482005540) (lf 3391845) (lf 3391845))) (node (node (lf 85232590957989897410068490) (lf 7896161321232462676012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973352517) (lf 136352327729216) (lf 5973352517) (lf 5973352517)) (node (lf 1648378493627318350) (lf 138002668830800) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 864790088797028359) (lf 1044946177378304068) (lf 864790088797028359) (lf 864790088797028359))) (node (node (lf 29140078370853) (lf 8265096207105371308084) (lf 29140078370853) (lf 29140078370853)) (node (lf 7584096337) (lf 8486511197877514797142) (lf 7584096337) (lf 7584096337)) (node (lf 136905574121688) (lf 5682263784414951669772) (lf 136905574121688) (lf 136905574121688)) (lf 94568469331996))) (node (node (node (lf 2483200005) (lf 7896017203845363302440) (lf 2483200005) (lf 2483200005)) (node (lf 3557187605) (lf 8634058111277509328950) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454570708) (lf 138004279656456) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277119) (lf 891795194289569814) (lf 3277119) (lf 3277119))) (node (node (lf 10182836931262867980292) (lf 136350717116456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441187619047702560) (lf 9150620990736868098106) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007331) (lf 138002668584998) (lf 15504007331) (lf 15504007331)) (node (lf 3375473) (lf 118753161887782) (lf 3375473) (lf 3375473))) (node (node (lf 33537319477261) (lf 1053936877919043628) (lf 33537319477261) (lf 33537319477261)) (node (lf 129206375243971) (lf 9150593979034708475980) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007667) (lf 7969669054559328321544) (lf 1007667) (lf 1007667)) (node (lf 1053947873035026443) (lf 1044953874765119568) (lf 1053947873035026443) (lf 1053947873035026443))) (node (node (lf 810740302977712260) (lf 119858847760436) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14295916739) (lf 131955757547606) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 693631311247785996) (lf 3195139) (lf 3195139)) (lf 7896026204447548293148))) (node (node (node (lf 1122313) (lf 9150404808059149271080) (lf 1122313) (lf 1122313)) (node (lf 7986405415) (lf 126456051843126) (lf 7986405415) (lf 7986405415)) (node (lf 14832853205) (lf 972854493581082636) (lf 14832853205) (lf 14832853205)) (node (lf 3375437) (lf 720660606935629850) (lf 3375437) (lf 3375437))) (node (node (lf 7822230220957683957892) (lf 7084369473998944649260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 135255501365474) (lf 114357061681214) (lf 135255501365474) (lf 135255501365474)) (node (lf 3506553) (lf 107756703432746) (lf 3506553) (lf 3506553))) (node (node (lf 990878240020267148) (lf 8043600170231632674868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301387) (lf 963886875201421396) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859795) (lf 936823494652772360) (lf 1859795) (lf 1859795)) (lf 14630469643)) (node (node (lf 15637749897) (lf 9150666023434607001652) (lf 15637749897) (lf 15637749897)) (node (lf 119311307415701) (lf 1117015860944076896) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 127552744407052) (lf 3162383) (lf 3162383)) (lf 102265050841116))) (node (node (node (lf 112711552835717) (lf 9150449844055423057960) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362510377) (lf 7822338323837052616762) (lf 4362510377) (lf 4362510377)) (node (lf 12913148743045081579550) (lf 137998776516630) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490135) (lf 127554086551584) (lf 3490135) (lf 3490135))) (node (node (lf 10805747849) (lf 9150422824656682041388) (lf 10805747849) (lf 10805747849)) (node (lf 116561924366468) (lf 119859653066816) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076801067) (lf 936857582399258694) (lf 61030076801067) (lf 61030076801067)) (node (lf 1053928081825431563) (lf 972886377069330494) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 10625612834976808796176) (lf 7896071253637961613364) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8707854109071898083468) (lf 8634112170965712289876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 8191237149027105013768) (lf 7986798647) (lf 7986798647)) (lf 8264898035527627112476)) (node (node (lf 130303739076749) (lf 7896071254737473241142) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 15704342628) (lf 122610110881943) (lf 122610110881943)) (node (lf 3473693) (lf 6051225691885624573972) (lf 3473693) (lf 3473693)) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (node (lf 12550840499) (lf 954863183272247350) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 137997836435464) (lf 8120901717) (lf 8120901717)) (node (lf 3391797) (lf 1044949472692011028) (lf 3391797) (lf 3391797))) (node (node (lf 1812127763) (lf 8486511172588747358248) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 8634058113476532584506) (lf 4362575917) (lf 4362575917)) (node (lf 123709622460577) (lf 137999715647524) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539301) (lf 7969876235535350530084) (lf 3539301) (lf 3539301))) (node (node (lf 119857237680274) (lf 8634031084182186917932) (lf 119857237680274) (lf 119857237680274)) (node (lf 1477229061658427460) (lf 8634031101774372962380) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 202317723713616) (lf 15570215022) (lf 202317723713616) (lf 202317723713616)) (node (lf 98962757812235) (lf 8191327254005001420868) (lf 98962757812235) (lf 98962757812235))) (node (node (lf 55528357404677) (lf 9150539922645040398388) (lf 55528357404677) (lf 55528357404677)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007675) (lf 666609713483513868) (lf 1007675) (lf 1007675)) (lf 7527082315773431414812))) (node (node (node (lf 13221568645) (lf 8486313014205142695976) (lf 13221568645) (lf 13221568645)) (node (lf 33538661720085) (lf 8486511180285328752694) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002698) (lf 1130491476795719692) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522881) (lf 7305793441184017317910) (lf 3522881) (lf 3522881))) (node (node (lf 99516339626131) (lf 7527082324569524437036) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033730115) (lf 9150666026733141884986) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245797105732) (lf 7852245034) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3482023) (lf 936856480001851430) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 8855473077860397006892) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 128656552321218) (lf 1080976068271964236) (lf 128656552321218) (lf 128656552321218)) (node (lf 111830139851395718072385586) (lf 7231844327605877866504) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112156897542155) (lf 127557845237848) (lf 112156897542155) (lf 112156897542155))) (node (node (lf 10846928731713944436742) (lf 8855446060660679245876) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14430134419) (lf 1117012562409193562) (lf 14430134419) (lf 14430134419)) (node (lf 3416479) (lf 6051252709085342334988) (lf 3416479) (lf 3416479)) (lf 8855256896282189807644))) (node (node (node (lf 11275411588) (lf 8264979106917989695528) (lf 11275411588) (lf 11275411588)) (node (lf 12282380438) (lf 131953610063926) (lf 12282380438) (lf 12282380438)) (node (lf 15101305037) (lf 137998641741844) (lf 15101305037) (lf 15101305037)) (node (lf 3539277) (lf 127553683898394) (lf 3539277) (lf 3539277))) (node (node (lf 10256777044238822162438) (lf 819749696892747820) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 6778626117) (lf 8855392024062220468288) (lf 6778626117) (lf 6778626117)) (node (lf 135255434215622) (lf 138003205521470) (lf 135255434215622) (lf 135255434215622)) (node (lf 3391869) (lf 7382482986) (lf 3391869) (lf 3391869))) (node (node (lf 4228128799) (lf 8633895980591412068404) (lf 4228128799) (lf 4228128799)) (node (lf 112713566560397) (lf 8855419056655101018196) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 909801896485928968) (lf 991349) (lf 991349)) (lf 128649974808587)) (node (node (lf 10994736873683535806474) (lf 7527109351664846848054) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9002984002601856041108) (lf 126458870415456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 999876089398935564) (lf 3293455) (lf 3293455)) (lf 8265006121918684200988))) (node (node (node (lf 112161729912964) (lf 918826689671823400) (lf 112161729912964) (lf 112161729912964)) (node (lf 1405158271735988264) (lf 8855355991966666555450) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15034212570) (lf 137999044558874) (lf 15034212570) (lf 15034212570)) (node (lf 3473755) (lf 972865486348337184) (lf 3473755) (lf 3473755))) (node (node (lf 87970997764232) (lf 7896071249239915102252) (lf 87970997764232) (lf 87970997764232)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207350703931434) (lf 1130525565549002822) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 11274616843) (lf 127556905418814) (lf 11274616843) (lf 11274616843))) (node (node (lf 15100813469) (lf 8486367063997741006900) (lf 15100813469) (lf 15100813469)) (node (lf 7449747535) (lf 8855491114249139077204) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 7969885227341442498568) (lf 16712130743) (lf 16712130743)) (lf 92369446043676)) (node (node (lf 1974445) (lf 8486367065097252634678) (lf 1974445) (lf 1974445)) (node (lf 122609976533143) (lf 9150639029324633423974) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 7969687075554907602964) (lf 3211553) (lf 3211553)) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 1035913683048103964) (lf 155653) (lf 155653)) (node (lf 16174653609) (lf 7822338321638029361206) (lf 16174653609) (lf 16174653609)) (node (lf 9076798002144061472918) (lf 9150666053121420951658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 253963) (lf 8265096200508301541416) (lf 253963) (lf 253963)) (node (lf 94905178124558541550665770) (lf 8486457139288823463994) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018337) (lf 137999044952090) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 1044949473497317408) (lf 3375457) (lf 3375457))) (node (node (lf 118757994430600) (lf 8633941012189639344172) (lf 118757994430600) (lf 118757994430600)) (node (lf 15436792007) (lf 12885721152) (lf 15436792007) (lf 15436792007)) (node (lf 15906726093) (lf 1130522267282505802) (lf 15906726093) (lf 15906726093)) (node (lf 981879282806915083) (lf 127557845057598) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 2617548835) (lf 7822338320538517733428) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929)) (lf 7527046286976412385308))) (node (node (node (lf 1089541) (lf 8043555127638289121320) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 891787501265010696) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178809) (lf 7231844335302459260950) (lf 3178809) (lf 3178809))) (node (node (lf 14161207443) (lf 1116985074618499112) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 9150593969139103825978) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013430876934635680) (lf 134705745002532) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359083) (lf 8191291207615796346916) (lf 3359083) (lf 3359083))) (node (node (lf 18143888236565) (lf 117659287601196) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 963882477154910284) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506990739664) (lf 7674476113383164837896) (lf 132506990739664) (lf 132506990739664)) (node (lf 100062269456395) (lf 1044949476047454278) (lf 100062269456395) (lf 100062269456395))) (node (node (lf 99517413499043) (lf 8486466143189543338036) (lf 99517413499043) (lf 99517413499043)) (node (lf 16107962577) (lf 8855473100950141190230) (lf 16107962577) (lf 16107962577)) (node (lf 958525) (lf 7674512144379207122956) (lf 958525) (lf 958525)) (lf 8855247889082935050268))) (node (node (node (lf 13221666949) (lf 6863008542915004121128) (lf 13221666949) (lf 13221666949)) (node (lf 1098977826827436180) (lf 1053942375477182518) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 137998105034764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408201) (lf 1044942875756363798) (lf 3408201) (lf 3408201))) (node (node (lf 12147925125) (lf 810742497637990444) (lf 12147925125) (lf 12147925125)) (node (lf 15235326147) (lf 918839883811356736) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 138003205521450) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 127556636950566) (lf 3506547) (lf 3506547))) (node (node (lf 88521223348365) (lf 9150666019036560490540) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535388921869) (lf 126457528238156) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 7674584199774221926408) (lf 2056439) (lf 2056439)) (lf 1053958868151468043)) (node (node (lf 2751782949) (lf 1116991671688265780) (lf 2751782949) (lf 2751782949)) (node (lf 46734814781461) (lf 9150639022727563657306) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 76969975005196) (lf 3211529) (lf 3211529)) (lf 7822257242551085383708))) (node (node (node (lf 1155085) (lf 7822284270745919422504) (lf 1155085) (lf 1155085)) (node (lf 135252212596886) (lf 8265006138411358617658) (lf 135252212596886) (lf 135252212596886)) (node (lf 8265136760400524181660) (lf 82471626981398) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473749) (lf 7674728324857902694426) (lf 3473749) (lf 3473749))) (node (node (lf 117659959222418) (lf 7822257251347178405932) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289283) (lf 963875880085143616) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880550) (lf 1130512371275055172) (lf 136355549880550) (lf 136355549880550)) (node (lf 3539325) (lf 891820483057057854) (lf 3539325) (lf 3539325))) (node (node (lf 4228112407) (lf 8043618184630142189620) (lf 4228112407) (lf 4228112407)) (node (lf 130306155323533) (lf 8855446078252865290324) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 936823494652968968) (lf 2007253) (lf 2007253)) (lf 16643981323)) (node (node (lf 1351112876580225060) (lf 837769592960401462) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 48934106488855) (lf 136354475212896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 7969885229540465754124) (lf 3227927) (lf 3227927)) (lf 9150449837458353291292)))) (node (node (node (node (lf 548875) (lf 10469802012) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 138002266234954) (lf 5973401685) (lf 5973401685)) (node (lf 3326247) (lf 909808493555695636) (lf 3326247) (lf 3326247))) (node (node (lf 5435957261) (lf 9150539916047970631720) (lf 5435957261) (lf 5435957261)) (node (lf 16778748058) (lf 116560715481146) (lf 16778748058) (lf 16778748058)) (node (lf 1585320401457250336) (lf 882793496149786656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490145) (lf 999889283538272292) (lf 3490145) (lf 3490145))) (node (node (lf 50031738740763) (lf 7822338316140471222316) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973352519) (lf 128655746220096) (lf 5973352519) (lf 5973352519)) (node (lf 15906480301) (lf 972891876976427088) (lf 15906480301) (lf 15906480301)) (node (lf 1080958476085461003) (lf 7674737355146901635140) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 124256760660131) (lf 9150503893848021368884) (lf 124256760660131) (lf 124256760660131)) (node (lf 6510223437) (lf 9150566962934502342742) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437736) (lf 972852293685411848) (lf 136905708437736) (lf 136905708437736)) (lf 8486276978811053899804))) (node (node (node (lf 4630585349) (lf 7084360464600666636328) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 9150548930943806783542) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1103500665089097736) (lf 15101272277) (lf 15101272277)) (node (lf 3359035) (lf 972859988790001686) (lf 3359035) (lf 3359035))) (node (node (lf 46731190509587) (lf 128654135607336) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 1116994970223149114) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 16844832806) (lf 7181492323) (lf 7181492323)) (node (lf 3506539) (lf 127554355576868) (lf 3506539) (lf 3506539))) (node (node (lf 33537051025429) (lf 8634085127377715462188) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291179273090748661770) (lf 119860458373196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 7231799291609604079624) (lf 974931) (lf 974931)) (node (lf 102261292744715) (lf 1044949476315889738) (lf 102261292744715) (lf 102261292744715))) (node (node (lf 99517413499013) (lf 981883681524891700) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107619411) (lf 9150639020528540401750) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 666609718046916620) (lf 2007277) (lf 2007277)) (lf 7084369465202851627036))) (node (node (node (lf 188423) (lf 8264961092519480180776) (lf 188423) (lf 188423)) (node (lf 4228309031) (lf 8634112154473037873206) (lf 4228309031) (lf 4228309031)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195211) (lf 1044953870872805398) (lf 3195211) (lf 3195211))) (node (node (lf 117108525670533) (lf 9150395803058917769260) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 112163071557696) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 138001863180350) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 127557845057574) (lf 3424633) (lf 3424633))) (node (node (lf 720662262378037388) (lf 7527091336166825705524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495237412451287052) (lf 131955086458956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 74770951749640) (lf 2056419) (lf 2056419)) (lf 1053959967663112203)) (node (node (lf 11342749833) (lf 126455917625396) (lf 11342749833) (lf 11342749833)) (node (lf 12544308436063486509076) (lf 136354072559706) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178765) (lf 891789696731267084) (lf 3178765) (lf 3178765)) (lf 837755299309240348))) (node (node (node (lf 81000833945388945089052676) (lf 864783494143279144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362526761) (lf 8855301948771138011194) (lf 4362526761) (lf 4362526761)) (node (lf 53332690001951) (lf 1130514567211335702) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408215) (lf 1044953871141240858) (lf 3408215) (lf 3408215))) (node (node (lf 10805764233) (lf 8486340038001930223660) (lf 10805764233) (lf 10805764233)) (node (lf 112163408068740) (lf 117660629778496) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 1130522266879852612) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 963856087935844363) (lf 127556502716478) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 53328528793629) (lf 102266661453876) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707800064226900869260) (lf 1080980466318475348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 7305793433487435923464) (lf 8121147479) (lf 8121147479)) (lf 6862945485923151052828)) (node (node (lf 11611185293) (lf 102266795671606) (lf 11611185293) (lf 11611185293)) (node (lf 103367511405016791359471638) (lf 15435874404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 1044957168736649228) (lf 3244315) (lf 3244315)) (lf 954848889621086236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150638988642703196188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405347) (lf 7896161326730020814902) (lf 3691405347) (lf 3691405347)) (node (lf 8120901719) (lf 1130488177992351752) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 8191237155624174780436) (lf 3457325) (lf 3457325))) (node (node (lf 1204243) (lf 9150548923247225389096) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 117660227125306) (lf 4094124077) (lf 4094124077)) (node (lf 123710025113761) (lf 137999447605280) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424613) (lf 936838887815757860) (lf 3424613) (lf 3424613))) (node (node (lf 120409073885339) (lf 8265096202707324796972) (lf 120409073885339) (lf 120409073885339)) (node (lf 5436383241) (lf 8265096220299510841420) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 127557845344344) (lf 1974385) (lf 1974385)) (node (lf 864790088797028363) (lf 7969930296323065118788) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 55528357437477) (lf 954862083760619572) (lf 55528357437477) (lf 55528357437477)) (node (lf 6510223377) (lf 8634085150467459645526) (lf 6510223377) (lf 6510223377)) (node (lf 2056315) (lf 5903624713299868942348) (lf 2056315) (lf 2056315)) (lf 6715425576528734748700))) (node (node (node (lf 9463472261) (lf 8043591156435308150824) (lf 9463472261) (lf 9463472261)) (node (lf 4094074917) (lf 9150566945342316298294) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 137997836992520) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 972859988790198294) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645553156100) (lf 6715425585324827770924) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1581216) (lf 126456320278586) (lf 1581216) (lf 1581216)) (node (lf 15772442819) (lf 138003205521446) (lf 15772442819) (lf 15772442819)) (node (lf 3408241) (lf 122052099424294) (lf 3408241) (lf 3408241))) (node (node (lf 10478020867438799962132) (lf 1116987273641754668) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314784459) (lf 123158993305676) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7305604282303086018568) (lf 811091) (lf 811091)) (node (lf 12885426187) (lf 1044957173300052048) (lf 12885426187) (lf 12885426187))) (node (node (lf 810742502000967812) (lf 1008905279289163828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 693631312589963276) (lf 3260675) (lf 3260675)) (lf 8264961085922410414108))) (node (node (node (lf 2751602697) (lf 100066832859176) (lf 2751602697) (lf 2751602697)) (node (lf 34638307680295) (lf 8855491097756464660534) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 127552745070604) (lf 14832853197) (lf 14832853197)) (node (lf 3440973) (lf 7231844337501482516506) (lf 3440973) (lf 3440973))) (node (node (lf 1237015) (lf 7822239236948668891180) (lf 1237015) (lf 1237015)) (node (lf 6778560579) (lf 954868680830386240) (lf 6778560579) (lf 6778560579)) (node (lf 127558852821190) (lf 138002668585022) (lf 127558852821190) (lf 127558852821190)) (node (lf 3187075) (lf 114354578505770) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489035404) (lf 8264961099116549947444) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130306155323595) (lf 8634040113371674230868) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 972852292208607240) (lf 1859763) (lf 1859763)) (lf 123152013983755)) (node (node (lf 127554691563656) (lf 131953475846196) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510330671253) (lf 15033204832) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 882782497342472204) (lf 3211535) (lf 3211535)) (lf 7527136358968959959068))) (node (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120705077) (lf 7896125300132025040954) (lf 8120705077) (lf 8120705077)) (node (lf 123710025195735) (lf 137999044362266) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359067) (lf 909815090625462304) (lf 3359067) (lf 3359067))) (node (node (lf 14563942549) (lf 102266124582956) (lf 14563942549) (lf 14563942549)) (node (lf 1630279) (lf 1008911876358930496) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 1130517868967493702) (lf 61030076604459) (lf 61030076604459)) (node (lf 10469212171) (lf 127556636950590) (lf 10469212171) (lf 10469212171))) (node (node (lf 10625756950164884652048) (lf 8043645206227906461748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436465227) (lf 8855473099850629562452) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 1044942874816839688) (lf 7986667575) (lf 7986667575)) (lf 756690506016423964)) (node (node (lf 129753983254668) (lf 8043645207327418089526) (lf 129753983254668) (lf 129753983254668)) (node (lf 135804250415303) (lf 16107044964) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490077) (lf 693635709025861652) (lf 3490077) (lf 3490077)) (lf 963856088875843612)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 8486457137089800208438) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 74774642933768) (lf 8120967257) (lf 8120967257)) (node (lf 3424565) (lf 8191327227616722354196) (lf 3424565) (lf 3424565))) (node (node (lf 10134659219) (lf 8855446054063609479208) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 9150566947541339553850) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 891802894427799588) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359079) (lf 7674737337554715590692) (lf 3359079) (lf 3359079))) (node (node (lf 119859250954395) (lf 9150539918246993887276) (lf 119859250954395) (lf 119859250954395)) (node (lf 1477229060987322376) (lf 8855392030659290234956) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 24696987728) (lf 16443572334) (lf 24696987728) (lf 24696987728)) (node (lf 12080021511) (lf 1044953873959813188) (lf 12080021511) (lf 12080021511))) (node (node (lf 88253503491431971867082756) (lf 116560312827956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131956429430988) (lf 1053959967663226966) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056427) (lf 666609714825691148) (lf 2056427) (lf 2056427)) (lf 7822230220953321111580))) (node (node (node (lf 10000375941) (lf 8633886966795087544360) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025196665124454420) (lf 8634085132875273601078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844703002650) (lf 738667312957390860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 7822230229749414133804) (lf 117110136283283) (lf 117110136283283)) (node (lf 5033746499) (lf 131953878499386) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245797105700) (lf 16844832810) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506545) (lf 972885277557686310) (lf 3506545) (lf 3506545))) (node (node (lf 88521223397525) (lf 9150620983040286703660) (lf 88521223397525) (lf 88521223397525)) (node (lf 128657491853515) (lf 1117004865827799116) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023669) (lf 7305631303900850290696) (lf 2023669) (lf 2023669)) (node (lf 1053954470104891403) (lf 127558247891038) (lf 1053954470104891403) (lf 1053954470104891403))) (node (node (lf 10847144904496058220550) (lf 9150593965840568942644) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698569923) (lf 14630551642) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 720652908743622668) (lf 3482023) (lf 3482023)) (lf 9150404801462079504412))) (node (node (node (lf 106507) (lf 837761896379007016) (lf 106507) (lf 106507)) (node (lf 16510279858) (lf 136351656640566) (lf 16510279858) (lf 16510279858)) (node (lf 15101304989) (lf 137998641905684) (lf 15101304989) (lf 15101304989)) (node (lf 3244369) (lf 909811792090578970) (lf 3244369) (lf 3244369))) (node (node (lf 10256777044239291965446) (lf 8855256905078282829868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6778691653) (lf 9150539929242110165056) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803303) (lf 138003608223806) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 127556502716458) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 8855256909476329340980) (lf 6375612447) (lf 6375612447)) (node (lf 121510062301381) (lf 9150566961834990714964) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 972852292208640008) (lf 958565) (lf 958565)) (lf 131948912345099)) (node (node (lf 10994736881380117200906) (lf 7822257256844736544822) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9003002017000365523092) (lf 9150639026026098540640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 76973196427276) (lf 3195157) (lf 3195157)) (lf 864776897073512476))) (node (node (node (lf 112161730035853) (lf 8855355982071061905448) (lf 112161730035853) (lf 112161730035853)) (node (lf 1405189058061565992) (lf 9150503897146556252218) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15034212566) (lf 1130511268944838682) (lf 15034212566) (lf 15034212566)) (node (lf 3490139) (lf 127554086748192) (lf 3490139) (lf 3490139))) (node (node (lf 972865490509791368) (lf 8043645201829859950636) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 127008023044291) (lf 123158187999296) (lf 127008023044291) (lf 127008023044291)) (node (lf 1126029664987136202) (lf 127556637384774) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 837764092583575563) (lf 972891874627551294) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 123708011454621) (lf 8633941016587685855284) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 1044943974328483848) (lf 16577781975) (lf 16577781975)) (lf 6641602571436743295004)) (node (node (lf 1581225) (lf 8633941017687197483062) (lf 1581225) (lf 1581225)) (node (lf 9076798002144061571270) (lf 128658296356966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 6051252713483388846100) (lf 3244321) (lf 3244321)) (lf 8634058096983858167836))))) (node (node (node (node (node (lf 286725) (lf 1053928081826021404) (lf 286725) (lf 286725)) (node (lf 16174817453) (lf 7896125297933001785398) (lf 16174817453) (lf 16174817453)) (node (lf 9076798001593970114710) (lf 131957099724906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 7969714097152671875092) (lf 3227943) (lf 3227943))) (node (node (lf 9961593097067841011718) (lf 954855486690852904) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 94905178124558541550665754) (lf 8634031091878768312378) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 137999447015456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 1044953871543894048) (lf 3408225) (lf 3408225))) (node (node (lf 1269787) (lf 8855301941074556616748) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 9150620994035402981440) (lf 5436399685) (lf 5436399685)) (node (lf 15906726061) (lf 1130525565817438282) (lf 15906726061) (lf 15906726061)) (node (lf 1008900880973791243) (lf 118754638495806) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 2886000675) (lf 7896125296833490157620) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 8265123247394833252438) (lf 7449862223) (lf 7449862223)) (node (lf 8121147481) (lf 1044949471886704648) (lf 8121147481) (lf 8121147481)) (lf 7822194192156302082076))) (node (node (node (lf 872488965) (lf 9150359772062875484200) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 963870382527004726) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 1130512367248523272) (lf 15101272279) (lf 15101272279)) (node (lf 3211577) (lf 7305631311597431685142) (lf 3211577) (lf 3211577))) (node (node (lf 12013756563) (lf 11275108392) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935570974) (lf 123157785346106) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1859683) (lf 127554355683364) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 1044949473765752868) (lf 3391851) (lf 3391851))) (node (node (lf 18143888236557) (lf 9150566939844758159404) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979639883) (lf 9150548943038434689100) (lf 58829979639883) (lf 58829979639883)) (node (lf 974965) (lf 7969624018563054534664) (lf 974965) (lf 974965)) (node (lf 12214255627) (lf 8191327255104513048646) (lf 12214255627) (lf 12214255627))) (node (node (lf 99517413531813) (lf 8855401024664405458996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728595) (lf 9150621006130030886998) (lf 1728595) (lf 1728595)) (node (lf 208915397509180) (lf 7969660049559096819724) (lf 208915397509180) (lf 208915397509180)) (lf 9150395794262824747036))) (node (node (node (lf 13221798021) (lf 7084369471799921393704) (lf 13221798021) (lf 13221798021)) (node (lf 134152566636692) (lf 1080963973644058678) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956933029675210) (lf 882782501033508876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424585) (lf 7674737329858134196246) (lf 3424585) (lf 3424585))) (node (node (lf 14295408773) (lf 8486313016404165951532) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 8486421113790339317824) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 138003608223786) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 972891874627551270) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 131952938975276) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535388872717) (lf 9150639015030982262860) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7969732104954111623176) (lf 2023651) (lf 2023651)) (lf 14227767307)) (node (node (lf 22542605918217) (lf 12080414772) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486623812) (lf 128657491050586) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227913) (lf 972854491231862796) (lf 3227913) (lf 3227913)) (lf 7896044218846057807900))) (node (node (node (lf 24740152582149) (lf 7896071247040891846696) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362526773) (lf 864793389747929146) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 137998776123414) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 7674737332057157451802) (lf 3490133) (lf 3490133))) (node (node (lf 10805764245) (lf 8043618180232095678508) (lf 10805764245) (lf 10805764245)) (node (lf 117111747289221) (lf 8486466149786613104704) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465768) (lf 936856482887630916) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3383707) (lf 936856480001851454) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 837768493448773684) (lf 6375596055) (lf 6375596055)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 972852292208803848) (lf 2007221) (lf 2007221)) (lf 6346436651858344083484)) (node (node (lf 1351112876580225036) (lf 8486340043499488362550) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 52232641372183) (lf 1053968763756265572) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079)) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 8634112140179386712092) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 8855355989767643299894) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 16443572347) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 999880487445446676) (lf 3195179) (lf 3195179))) (node (node (lf 2214731785) (lf 116559507521576) (lf 2214731785) (lf 2214731785)) (node (lf 137451504287898) (lf 8265105217603160948794) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585320401054597152) (lf 1130512368859136032) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 127554354987044) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 9150503889449974857772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5436399625) (lf 9150666030031676768320) (lf 5436399625) (lf 5436399625)) (node (lf 1080994218401956012) (lf 1130525566220091472) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 11543085067) (lf 7969885260326791331908) (lf 11543085067) (lf 11543085067))) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 7583965261) (lf 119861129461846) (lf 7583965261) (lf 7583965261)) (node (lf 136905708437720) (lf 127552476528648) (lf 136905708437720) (lf 136905708437720)) (lf 8633850931400998748188))) (node (node (node (lf 1409392645) (lf 7527082322370501181480) (lf 1409392645) (lf 1409392645)) (node (lf 4094074931) (lf 117659958689846) (lf 4094074931) (lf 4094074931)) (node (lf 16711885013) (lf 1130522262853320712) (lf 16711885013) (lf 16711885013)) (node (lf 3522875) (lf 999881586956877846) (lf 3522875) (lf 3522875))) (node (node (lf 29139004465157) (lf 9150666016837537234984) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592289) (lf 12483067962) (lf 4362592289) (lf 4362592289)) (node (lf 15772475619) (lf 138001997414438) (lf 15772475619) (lf 15772475619)) (node (lf 3285391) (lf 107756703432742) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 9150593961442522431532) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291233317385788735498) (lf 1008918473428697164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 7305586267904576503816) (lf 1007715) (lf 1007715)) (node (lf 1053944574500093963) (lf 127556905713738) (lf 1053944574500093963) (lf 1053944574500093963))) (node (node (lf 810742502202319010) (lf 8486484157588052852788) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14430150867) (lf 128657222615126) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 6051225687487578062860) (lf 1941725) (lf 1941725)) (lf 7527091322972686172188))) (node (node (node (lf 319495) (lf 819747497869492264) (lf 319495) (lf 319495)) (node (lf 4228309015) (lf 8855473083357955145782) (lf 4228309015) (lf 4228309015)) (node (lf 9224371956382669815962) (lf 1130517865075179532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244363) (lf 6051252716781923729434) (lf 3244363) (lf 3244363))) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 7896161332227578953792) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 138001997414462) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 118754638495782) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 7822239241346715402292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1495239061920055308) (lf 136353133035596) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056403) (lf 882780298319020040) (lf 2056403) (lf 2056403)) (lf 119853479051275)) (node (node (lf 15637749925) (lf 9150639001836842729524) (lf 15637749925) (lf 15637749925)) (node (lf 121510599237829) (lf 1053965465221365856) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 909804095509184524) (lf 3195149) (lf 3195149)) (lf 8633913981795782049820))) (node (node (node (lf 81000834017446539126980612) (lf 8486367057400671240232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120705079) (lf 9150449853951027707962) (lf 8120705079) (lf 8120705079)) (node (lf 12913153249393756454942) (lf 1130517865746268182) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424599) (lf 87965091282976) (lf 3424599) (lf 3424599))) (node (node (lf 14563942551) (lf 8633913990591875072044) (lf 14563942551) (lf 14563942551)) (node (lf 116561454579844) (lf 8265123235300205346880) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880488) (lf 1130525565414785092) (lf 136355549880488) (lf 136355549880488)) (node (lf 1008892084880637963) (lf 107759522054206) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 53328528777233) (lf 7527136372163099492404) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707854109071898132620) (lf 1117009263874310228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 7674728314962298044424) (lf 8121147447) (lf 8121147447)) (lf 7084306414808068325404)) (node (node (lf 15906218149) (lf 7527136373262611120182) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748167) (lf 1080992560946430052) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391773) (lf 127552744964108) (lf 3391773) (lf 3391773)) (lf 8634031075386093895708)))) (node (node (node (node (lf 1204357) (lf 128653330300956) (lf 1204357) (lf 1204357)) (node (lf 3691405331) (lf 8043735279319965663286) (lf 3691405331) (lf 3691405331)) (node (lf 6510288981) (lf 738665113934135304) (lf 6510288981) (lf 6510288981)) (node (lf 3506477) (lf 1044942875622146068) (lf 3506477) (lf 3506477))) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 8265123232001670463546) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961617) (lf 137999715450916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457381) (lf 972867685371592740) (lf 3457381) (lf 3457381))) (node (node (lf 120409073868947) (lf 954857685714108460) (lf 120409073868947) (lf 120409073868947)) (node (lf 5973254153) (lf 954875277900152908) (lf 5973254153) (lf 5973254153)) (node (lf 202317723713616) (lf 138003205701720) (lf 202317723713616) (lf 202317723713616)) (node (lf 954862082686615563) (lf 8191291225207982391364) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 55528894308389) (lf 8486457135990288580660) (lf 55528894308389) (lf 55528894308389)) (node (lf 7583965201) (lf 8855446079352376918102) (lf 7583965201) (lf 7583965201)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723)) (lf 6862999529118679597084))) (node (node (node (lf 10000343173) (lf 8264952085320225423400) (lf 10000343173) (lf 10000343173)) (node (lf 4094074901) (lf 119858981978166) (lf 4094074901) (lf 4094074901)) (node (lf 52232909905947) (lf 1103463281961631756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408193) (lf 999881586957074454) (lf 3408193) (lf 3408193))) (node (node (lf 12147925139) (lf 6862999537914772619308) (lf 12147925139) (lf 12147925139)) (node (lf 1597507) (lf 9150639005135377612858) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 16846225446) (lf 15772442787) (lf 15772442787)) (node (lf 3441009) (lf 15569764390) (lf 3441009) (lf 3441009))) (node (node (lf 10478020867438799962124) (lf 11543543852) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 129207314768067) (lf 1035940071327170636) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7674539163777948139528) (lf 811059) (lf 811059)) (node (lf 963882476215304203) (lf 127557308366928) (lf 963882476215304203) (lf 963882476215304203))) (node (node (lf 810742502202318980) (lf 8486511179185817124916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443)) (lf 819740900799725596))) (node (node (node (lf 9740061023700435124228) (lf 7084387486198430908456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 137998105427980) (lf 14832853149) (lf 14832853149)) (node (lf 3457357) (lf 7969714100451206758426) (lf 3457357) (lf 3457357))) (node (node (lf 10256632915856606773254) (lf 7896026213243641315372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042021443) (lf 8486457142587358347328) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108013067185963206) (lf 118755108257854) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3219847) (lf 118753161887786) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 819754094939258932) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082829) (lf 9150548947436481200212) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 999873890375483400) (lf 1728691) (lf 1728691)) (lf 1053965465221333003)) (node (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 8634112177562782056544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 936825693676224524) (lf 3244303) (lf 3244303)) (lf 7822284264148849655836))) (node (node (node (lf 94568470126724) (lf 7822338313941447966760) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120606761) (lf 8043699252721969889338) (lf 8120606761) (lf 8120606761)) (node (lf 123160269373654) (lf 84670650073114) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391835) (lf 882793492458749984) (lf 3391835) (lf 3391835))) (node (node (lf 14563844233) (lf 7527136367765052981292) (lf 14563844233) (lf 14563844233)) (node (lf 5839052867) (lf 8486511185782886891584) (lf 5839052867) (lf 5839052867)) (node (lf 13355992209000575549514) (lf 972886379418288198) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 819747494782369803) (lf 108859033698366) (lf 819747494782369803) (lf 819747494782369803))) (node (node (lf 10625756967207516225552) (lf 8265006135112823734324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791)) (lf 8855193845887406506012)) (node (node (lf 1417385) (lf 8265006136212335362102) (lf 1417385) (lf 1417385)) (node (lf 119311441649815) (lf 16643981412) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522845) (lf 693635710636474388) (lf 3522845) (lf 3522845)) (lf 8634040082585348653084)))) (node (node (node (node (lf 1597587) (lf 6641602578033813061672) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 137997836599304) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473717) (lf 1044957169273520148) (lf 3473717) (lf 3473717))) (node (node (lf 10403094675) (lf 9150593959243499175976) (lf 10403094675) (lf 10403094675)) (node (lf 4094074925) (lf 119859250413626) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976714764448) (lf 1130512369127571492) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408231) (lf 7969885242734605287460) (lf 3408231) (lf 3408231))) (node (node (lf 981886983818403986) (lf 116559775957036) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1477229061658427400) (lf 9150539935839179931724) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132507057856721) (lf 16846225518) (lf 132507057856721) (lf 132507057856721)) (node (lf 12080021515) (lf 127556503060548) (lf 12080021515) (lf 12080021515))) (node (node (lf 88255274414894044227608580) (lf 8043744285419708792884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15034097868) (lf 1080981565830103126) (lf 15034097868) (lf 15034097868)) (node (lf 2056411) (lf 7231790286609372577804) (lf 2056411) (lf 2056411)) (lf 7896017197248293535772))) (node (node (node (lf 11074117765) (lf 8855247895680004816936) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 9150593966940080570422) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388194831515674) (lf 137998104838156) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))) (node (node (lf 10537312389) (lf 7896017206044386557996) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 136351925076026) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 138001997414442) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359091) (lf 127556502716454) (lf 3359091) (lf 3359091))) (node (node (lf 88521223397517) (lf 126455380754476) (lf 88521223397517) (lf 88521223397517)) (node (lf 128657491845314) (lf 13691027532) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056437) (lf 7674566185375712411656) (lf 2056437) (lf 2056437)) (lf 963886874261880843)) (node (node (lf 10847144912192706764806) (lf 123157382692916) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698569875) (lf 8634112174264247173210) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 720652910354235404) (lf 3514795) (lf 3514795)) (lf 100066027552796))) (node (node (node (lf 221195) (lf 8855274917277769089064) (lf 221195) (lf 221195)) (node (lf 135252212596886) (lf 7527136375461634375738) (lf 135252212596886) (lf 135252212596886)) (node (lf 14832804045) (lf 1130491477466808342) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 882790193923866650) (lf 3375445) (lf 3375445))) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778560517) (lf 116561118134336) (lf 6778560517) (lf 6778560517)) (node (lf 132506789404841) (lf 15570264126) (lf 132506789404841) (lf 132506789404841)) (node (lf 3441021) (lf 999910174259494954) (lf 3441021) (lf 3441021))) (node (node (lf 2080595991) (lf 9150404814656219037748) (lf 2080595991) (lf 2080595991)) (node (lf 130306155323589) (lf 119860995244116) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 127552475971592) (lf 958549) (lf 958549)) (lf 819211)) (node (node (lf 1417261) (lf 7896044233139708969014) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 128657893703776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277077) (lf 7674728317161321299980) (lf 3277077) (lf 3277077)) (lf 8486367050803601473564))) (node (node (node (lf 918828892453707908) (lf 9150503887250951602216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1405189058732671016) (lf 112162668904506) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14967062742) (lf 1130512368456482842) (lf 14967062742) (lf 14967062742)) (node (lf 3539291) (lf 7305793446681575456800) (lf 3539291) (lf 3539291))) (node (node (lf 118757994446996) (lf 8265006130714777223212) (lf 118757994446996) (lf 118757994446996)) (node (lf 14362927298) (lf 1035933474257403968) (lf 14362927298) (lf 14362927298)) (node (lf 137454793089250) (lf 138004280164422) (lf 137454793089250) (lf 137454793089250)) (node (lf 864785690750451723) (lf 127557308121150) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 15101075617) (lf 8855301945472603127860) (lf 15101075617) (lf 15101075617)) (node (lf 6375989323) (lf 128657088397396) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7969903241739952013320) (lf 16577781943) (lf 16577781943)) (lf 6715389547731715719196)) (node (node (lf 1974441) (lf 8855301946572114755638) (lf 1974441) (lf 1974441)) (node (lf 8191327264458147414166) (lf 9150666050922397696102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277089) (lf 720657306790133780) (lf 3277089) (lf 3277089)) (lf 119857237147676))))) (node (node (node (node (node (lf 155659) (lf 1080949679992897564) (lf 155659) (lf 155659)) (node (lf 16174817449) (lf 8265060179407863906358) (lf 16174817449) (lf 16174817449)) (node (lf 1777753) (lf 136355146301546) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 81368021516308) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 8486457129393218813992) (lf 1140957193) (lf 1140957193)) (node (lf 94905178115550791936065562) (lf 8855392020763685584954) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401457315920) (lf 137999447048224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440993) (lf 891802890870767652) (lf 3440993) (lf 3440993))) (node (node (lf 50029725442067) (lf 9150449846254446313516) (lf 50029725442067) (lf 50029725442067)) (node (lf 5973270597) (lf 126456722931776) (lf 5973270597) (lf 5973270597)) (node (lf 16175177933) (lf 138004280197194) (lf 16175177933) (lf 16175177933)) (node (lf 94564711235595) (lf 127558247759934) (lf 94564711235595) (lf 94564711235595))) (node (node (lf 12013838499) (lf 918833286741590068) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 981902373222563926) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 8191327221019652587528) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 7895981168451274506268))) (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 8486466144289054965814) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 1130514566271811592) (lf 16711885015) (lf 16711885015)) (node (lf 3277113) (lf 7305649325995941199894) (lf 3277113) (lf 3277113))) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (node (lf 1432179870104240158) (lf 1053944574500438074) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6913040483) (lf 16844668966) (lf 6913040483) (lf 6913040483)) (node (lf 3441003) (lf 8191327236412815376420) (lf 3441003) (lf 3441003))) (node (node (lf 33537319477275) (lf 119858310889516) (lf 33537319477275) (lf 33537319477275)) (node (lf 58829979607107) (lf 117661435084876) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007735) (lf 5903633718300100444168) (lf 1007735) (lf 1007735)) (node (lf 864793387331960843) (lf 1044953874094030918) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 95119098552453) (lf 9150548929844295155764) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839167571) (lf 126458199326806) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 8191020978444014092300) (lf 2056429) (lf 2056429)) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 7822239234749645635624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1499191) (lf 1116992771199893558) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130512367516958732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457353) (lf 7969885235038023893014) (lf 3457353) (lf 3457353))) (node (node (lf 14295670933) (lf 8633886968994110799916) (lf 14295670933) (lf 14295670933)) (node (lf 14161600707) (lf 8855355995265201438784) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 16845226026) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 127557308121126) (lf 3375481) (lf 3375481))) (node (node (lf 121506840682637) (lf 136350985551916) (lf 121506840682637) (lf 121506840682637)) (node (lf 1495239061920104516) (lf 128656551526476) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 8191093033839028895752) (lf 2023635) (lf 2023635)) (lf 1008923970718318603)) (node (node (lf 2751782921) (lf 8855473082258443518004) (lf 2751782921) (lf 2751782921)) (node (lf 12544308436063486623764) (lf 9150666044325327929434) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260681) (lf 127552744374284) (lf 3260681) (lf 3260681)) (lf 8043618171436002656284))) (node (node (node (lf 42334217805837) (lf 8043645199630836695080) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421737) (lf 8486367067296275890234) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 882787998591647766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539285) (lf 7969885237237047148570) (lf 3539285) (lf 3539285))) (node (node (lf 10134659209) (lf 8264979109117012951084) (lf 10134659209) (lf 10134659209)) (node (lf 116561924366530) (lf 8855401031261475225664) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 1130517868833275972) (lf 131957033582760) (lf 131957033582760)) (node (lf 774704900767711243) (lf 972885277557686334) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 6375858207) (lf 8855274923874838855732) (lf 6375858207) (lf 6375858207)) (node (lf 8707854109071898132676) (lf 123159530176596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023543) (lf 127552476135432) (lf 2023543) (lf 2023543)) (lf 6641584557038233780252)) (node (node (lf 11068316684945203691532) (lf 8633913996089433210934) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 103367511432038939215151174) (lf 1080990361923141732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1044949472155140108) (lf 3293463) (lf 3293463)) (lf 9150503880653881835548)))) (node (node (node (node (lf 548883) (lf 9150620974244193681436) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 9150503894947532996662) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 666607519896076296) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 7674728321559367811092) (lf 3260715) (lf 3260715))) (node (node (lf 5435957257) (lf 8265105207707556298792) (lf 5435957257) (lf 5435957257)) (node (lf 4362575931) (lf 963872581550260282) (lf 4362575931) (lf 4362575931)) (node (lf 123710025179345) (lf 1130514567882424352) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375461) (lf 909817289648717860) (lf 3375461) (lf 3375461))) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973270537) (lf 131954281152576) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 127557308473424) (lf 62129856929895) (lf 62129856929895)) (node (lf 819754091852234763) (lf 1044943978355015748) (lf 819754091852234763) (lf 819754091852234763))) (node (node (lf 55528357404707) (lf 7896161325630509187124) (lf 55528357404707) (lf 55528357404707)) (node (lf 62128917192781) (lf 1008923970986836054) (lf 62128917192781) (lf 62128917192781)) (node (lf 1121531563521933528) (lf 5534689831825006821388) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 9150359765465805717532))) (node (node (node (lf 2483134469) (lf 7822230227550390878248) (lf 2483134469) (lf 2483134469)) (node (lf 3557187621) (lf 981884781036519478) (lf 3557187621) (lf 3557187621)) (node (lf 16711950553) (lf 1130525561388253192) (lf 16711950553) (lf 16711950553)) (node (lf 3244351) (lf 127553415462934) (lf 3244351) (lf 3244351))) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575905) (lf 8634112156672061128762) (lf 4362575905) (lf 4362575905)) (node (lf 15504007363) (lf 138002265882662) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 108856349278246) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 123156845821996) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 8486511192379956658252) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 7674521149379438624776) (lf 1007699) (lf 1007699)) (node (lf 12482723851) (lf 8191327260602071187536) (lf 12482723851) (lf 12482723851))) (node (node (lf 774711505958748292) (lf 9150566944242804670516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698586323) (lf 9150666042126304673878) (lf 14698586323) (lf 14698586323)) (node (lf 137455329968348) (lf 693631310979350540) (lf 137455329968348) (lf 137455329968348)) (lf 7822239228152575868956))) (node (node (node (lf 581639) (lf 8486322021404397453352) (lf 581639) (lf 581639)) (node (lf 3691307031) (lf 9150620988537844842550) (lf 3691307031) (lf 3691307031)) (node (lf 15101305051) (lf 1103500665357533196) (lf 15101305051) (lf 15101305051)) (node (lf 3293515) (lf 720660605325017114) (lf 3293515) (lf 3293515))) (node (node (lf 117110136283269) (lf 6863008545114027376684) (lf 117110136283269) (lf 117110136283269)) (node (lf 8338874188302428700867) (lf 8043735284817523802176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108013067185963206) (lf 138002265882686) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3473785) (lf 15570157606) (lf 3473785) (lf 3473785))) (node (node (lf 990879889489084556) (lf 7896026217641687826484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 891787497707978760) (lf 2056371) (lf 2056371)) (lf 1053962166686400523)) (node (node (lf 128104447385737) (lf 128654940913716) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510599237781) (lf 1080987063388242016) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 936825693676060684) (lf 3244301) (lf 3244301)) (lf 9150422815860589019164))) (node (node (node (lf 112710479093893) (lf 8633941009990616088616) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120623145) (lf 105565599039546) (lf 8120623145) (lf 8120623145)) (node (lf 12913153249393488019486) (lf 1130525562327777302) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3473751) (lf 972865486348140576) (lf 3473751) (lf 3473751))) (node (node (lf 14563860617) (lf 8855274919476792344620) (lf 14563860617) (lf 14563860617)) (node (lf 954875284410613892) (lf 981890278594658368) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 1130514570432561222) (lf 1925227) (lf 1925227)) (node (lf 85768618082315) (lf 936857579513495614) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 53330676293661) (lf 7822284277342989189172) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 14227898452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 7969876220142187741192) (lf 7986798679) (lf 7986798679)) (lf 7527028272577902870556)) (node (node (lf 15906218125) (lf 7822284278442500816950) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881991) (lf 1117021358502264932) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440925) (lf 675621312126959636) (lf 3440925) (lf 3440925)) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335429) (lf 9150666010240467468316) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 137997836402696) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861))) (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (node (lf 4362575925) (lf 981886980059775034) (lf 4362575925) (lf 4362575925)) (node (lf 123709890896033) (lf 137999715483684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506533) (lf 127554355183652) (lf 3506533) (lf 3506533))) (node (node (lf 102265051635858) (lf 8486457131592242069548) (lf 102265051635858) (lf 102265051635858)) (node (lf 5973352457) (lf 8486457149184428113996) (lf 5973352457) (lf 5973352457)) (node (lf 24696987758) (lf 138003608354910) (lf 24696987758) (lf 24696987758)) (node (lf 963869282075574283) (lf 1044949475913236548) (lf 963869282075574283) (lf 963869282075574283))) (node (node (lf 55528894341157) (lf 8855392017465150701620) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298487312) (lf 9150593984532266614870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007707) (lf 666609713215078412) (lf 1007707) (lf 1007707)) (lf 7084360458003596869660))) (node (node (node (lf 11074084997) (lf 810740298614734888) (lf 11074084997) (lf 11074084997)) (node (lf 3557072917) (lf 1008906378800791606) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 1130484879725854732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506497) (lf 127553415659542) (lf 3506497) (lf 3506497))) (node (node (lf 14295408787) (lf 7084360466799689891884) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 128655343566906) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 16845226022) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457393) (lf 891820483057057830) (lf 3457393) (lf 3457393))) (node (node (lf 10478020865789331144716) (lf 8634112148975479734316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119860459299010) (lf 1053954470105088076) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 7969687068957837836296) (lf 679987) (lf 679987)) (node (lf 1008918473160097803) (lf 1044957173836922968) (lf 1008918473160097803) (lf 1008918473160097803))) (node (node (lf 56628540153895) (lf 8634085131775761973300) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134467) (lf 1080983764853358682) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 7969687071156861091852) (lf 3318163) (lf 3318163)) (lf 8633895967397272535068))) (node (node (node (lf 11342520453) (lf 7527109343968265453608) (lf 11342520453) (lf 11342520453)) (node (lf 65425170161703) (lf 9150666024534118629430) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 137998641709076) (lf 15101305045) (lf 15101305045)) (node (lf 3490125) (lf 972862187813257242) (lf 3490125) (lf 3490125))) (node (node (lf 10256777031044682629126) (lf 8264961094718503436332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5704884293) (lf 8634031095177303195712) (lf 5704884293) (lf 5704884293)) (node (lf 135255501365446) (lf 118755510911038) (lf 135255501365446) (lf 135255501365446)) (node (lf 3375485) (lf 15569764394) (lf 3375485) (lf 3375485))) (node (node (lf 2214846487) (lf 8486322028001467220020) (lf 2214846487) (lf 2214846487)) (node (lf 130305886871749) (lf 117661971955796) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 127552475938824) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033171979)) (node (node (lf 10994520700901422022666) (lf 7084387493895012302902) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9003002018649834406036) (lf 9150621011627589025888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 972854491232059404) (lf 3260687) (lf 3260687)) (lf 7896071240443822080028))) (node (node (node (lf 112160656171140) (lf 8265060171711282511912) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120705065) (lf 918836585276473402) (lf 8120705065) (lf 8120705065)) (node (lf 123160269373654) (lf 137999044395034) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440987) (lf 936836688792502304) (lf 3440987) (lf 3440987))) (node (node (lf 14563942537) (lf 7822284272944942678060) (lf 14563942537) (lf 14563942537)) (node (lf 6912925767) (lf 8634085138372831739968) (lf 6912925767) (lf 6912925767)) (node (lf 13355992209000575549482) (lf 1130522267014070342) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 864783491727163403) (lf 972888576092618814) (lf 864783491727163403) (lf 864783491727163403))) (node (node (lf 12953329821) (lf 864790091213045812) (lf 12953329821) (lf 12953329821)) (node (lf 6376005711) (lf 126458065109076) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 7674737322161552801800) (lf 16712130775) (lf 16712130775)) (lf 9150341751067296202780)) (node (node (lf 1581229) (lf 864791190724673590) (lf 1581229) (lf 1581229)) (node (lf 135804653068487) (lf 8855491124144743727206) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7231817312605183361044) (lf 3178785) (lf 3178785)) (lf 9150548916650155622428)))) (node (node (node (node (lf 1597603) (lf 6715389554328785485864) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043093) (lf 882780302010253320) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506485) (lf 127553281835028) (lf 3506485) (lf 3506485))) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 1008908577824047162) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714698912) (lf 1130514568150859812) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424615) (lf 1044943976207532068) (lf 3424615) (lf 3424615))) (node (node (lf 119859250946194) (lf 963864884968865836) (lf 119859250946194) (lf 119859250946194)) (node (lf 1477229061658411016) (lf 116561923440716) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175177937) (lf 5460866824533992112136) (lf 16175177937) (lf 16175177937)) (node (lf 837769590141796359) (lf 7969903275824812474438) (lf 837769590141796359) (lf 837769590141796359))) (node (node (lf 95119098552483) (lf 8265105214304626065460) (lf 95119098552483) (lf 95119098552483)) (node (lf 16107839692) (lf 1117010363385938006) (lf 16107839692) (lf 16107839692)) (node (lf 2056379) (lf 7305577262904345001996) (lf 2056379) (lf 2056379)) (lf 810733701544968220))) (node (node (node (lf 13221601413) (lf 9150395800859894513704) (lf 13221601413) (lf 13221601413)) (node (lf 134152566751396) (lf 123157516910646) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610379350171) (lf 137998104870924) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293511) (lf 7969876227838769135638) (lf 3293511) (lf 3293511))) (node (node (lf 12147990677) (lf 8043591158634331406380) (lf 12147990677) (lf 12147990677)) (node (lf 13624713411) (lf 7822338327135587500096) (lf 13624713411) (lf 13624713411)) (node (lf 1603345245796859940) (lf 138002265882666) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391859) (lf 936857579513495590) (lf 3391859) (lf 3391859))) (node (node (lf 86322065875085) (lf 9150638997438796218412) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 8634112166567665778764) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 7969714090555602108424) (lf 2007267) (lf 2007267)) (lf 981901273039798283)) (node (node (lf 10847144912192639614982) (lf 1035926877187637300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 9150621008329054142554) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707)) (lf 7084387479601361141788))) (node (node (node (lf 352267) (lf 102265856147496) (lf 352267) (lf 352267)) (node (lf 135252212596886) (lf 7822284280641524072506) (lf 135252212596886) (lf 135252212596886)) (node (lf 14832803997) (lf 137998775926806) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 972862187813453850) (lf 3391829) (lf 3391829))) (node (node (lf 12282159251) (lf 100067101294636) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 8043744292016778559552) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915945) (lf 16845226046) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473789) (lf 127557845057578) (lf 3473789) (lf 3473789))) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (node (lf 114912724033677) (lf 1008922871475208276) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 882780298319216648) (lf 958517) (lf 958517)) (lf 1080992560946429963)) (node (node (lf 33538124898341) (lf 8043618185729653817398) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 8191237151226128269324) (lf 3293461) (lf 3293461)) (lf 8633941003393546321948))) (node (node (node (lf 139275) (lf 112161460944936) (lf 139275) (lf 139275)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1130514567479771162) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 7674728328156437577760) (lf 3277151) (lf 3277151))) (node (node (lf 118757323341960) (lf 864785693166534700) (lf 118757323341960) (lf 118757323341960)) (node (lf 15436669122) (lf 1080969471202197568) (lf 15436669122) (lf 15436669122)) (node (lf 137454725906634) (lf 138001997742150) (lf 137454725906634) (lf 137454725906634)) (node (lf 918828887084204043) (lf 114356591919166) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 123158188531868) (lf 9150449850652492824628) (lf 123158188531868) (lf 123158188531868)) (node (lf 7449731147) (lf 9150666041026793046100) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 1044946173351772168) (lf 16577650871) (lf 16577650871)) (lf 6862963500321660567580)) (node (node (lf 1974465) (lf 9150449851752004452406) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571222) (lf 131956831289446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309861) (lf 720657308400746516) (lf 3309861) (lf 3309861)) (lf 9150593952646429409308))))))
set_option maxRecDepth 524288 in
private def p29720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c2a785430b3e096c4f54253886e32bc0c2859b0b3e0a0455b84f1181610d40b0805d0b26174c2eb86d50d5a183431881d705520a9c14c8252a0db092c154506b9a12152c2a1859f09b2406c5595069861a0c4c67150679a2e0f94638506598aa3f546885063998a30fc66084371faa32fa830cfdf199d417e67f8c8d20160de4092901ca08b31946359045065941762eb86ad0cfe174c36a864b205a321c6628329067e11b423f8485073a330282dc59d0b3e41661408a9c98b316746438c59198a11b40b7903115e1415e140859b0b3e411a82acd17086e3f1a829cc7106fe31aa828d02d06fe331a7e3c59d0b363f1a827c59d0b36333466d8f85086e333a826d02d086e3312641c33f06753166643812318b131fe08d8c7f19050cb6279832ca0970f7c824c09901ad411e2798ab6a08b0a04007801102220c9c0ed50439f0a3412805d00b19fe0dec68450258ba20212800d0011a0931ee1848c7a84af330418183a30a421342129c25704a63d5a2ecc5d903753f7e2798bc48d7f1b6c35f85388c8316742cf864105462a72304c59d15e10a9602481c500520152002c2810549000e02480030d0218240dc800d000a3f7a001c0490b92179c0014381870a0e027facff5037919062ce8a348c6718cc32045c38b8602c2639c097012a31cc0da8c5e8b9f40940b845c58b8a173a820c28103ad40fe1d58467087540f62d381f28bf73fe42fd503b806a016212ec0e904b9404e0f59012a07303b412e503782ee0532819c0150066054c08e503181ca0aca2dec5bd0cc919d636d86748d971b343654f6f98f206d4632465f8db6197a08dcf6f2066046c8188c78a067046c8198cab036a093c6325035999e0dfc66f503398f2046e08d859b14aa153c2a1825a8237046c1258c728237166c81882a3161616742cf811aa06306d4818411b856605dc08d50318a9e150c2cd825d14a93da60da825c8c5707840e58c988bb705dc0a945bf8b7e18aa2e1c5db0daa170a63fcc7709e631fa609cf69182540be2ce859b1282249c491890f07ca0c8c677502d8b3a166c65f8f85197940ae2ce859b0676407419f802500d540a60c284c3037d409e3628604a04b17ec2e2c6c50b89408e2ce859b06fe0e0c6578f851959408602580851fee037280fc6e50c5533f62618cfc9497093c525501d8b3a166c7c2833b188e0d54679501b995e130c67745cd8daa173261eccb11faa30f27abc5390b4a3d5c35e501999e6400c686501789763f5e29c8fd70d1d40567bd84ba8dbb1b742d25013807a01d2808c6d50c193fd67fa8604a00b0134802500f85b23df2401c03300e91e2e3c587a1032e200a7f2c5a901d63f92806c5a9006600d40a8500b86fe0e0c67750098baa0212803c6c50c7940160c281ba9fab16742cd8fd4a00716741fc847ca0033e1467c4ff380963fca001c055000603527b5c0371ed53ffe04c8ff29ffb05dc7f14ffb9fee02127f9cff301093fe636285e29fef178c7fac6c50ba93fce2eb8f8101a93fc602e805f18ed050e0a18fc89fdf012c11b827901aa188c36985e09f9701540428fcb0b813fb60ae80d49fd704f47f146018da618027f4c6d50bd13f9e2fc81709fcb039c0a64fe38b3e167408d4fe18bca1ab43034fdf81aa01547eec5e10da617027edc171016217e47ecc6d50bb53f5e37286bc9fab0d5419d4fd3809603527e8c5e7030a06e42dbc5b70c111a9636d86a48bb3182404285b70bb106d62cf859d1f9906b60d6801703693f3e0c281b89f9b028408f4fcb8da617427e4c03b00e90e062ce859b07020df47e3ccff1f0a342235bc5170b7716ec35b4fc5807201627e1c59f0b3a047a2c6c41b07223e2a20fc563083e16327e0c42d1f3516f62de86d09f7f158c2d74fbd81c2097a7b0c5690b0d1b6608481328b7316e436c8f609f77161c2ac8fad0d91186636d86189f7302fc7d2c5651f4919a633485bf8b7e1b5e36b85a49f6f3ebc2434fb58ade0bdc1f34fa5842e0902245c5a509163e9436c4fb38af23e6a7d8c4891f5f1a147d6c5b90db216927d5c0bf1f53158410c82409f4f121c32f8fa58db61a127d1c0c102993e862b183ad0842117c06083d69f3f158c10c80c704813e762bb84271f3715842c646c18d8214e27ccc5ef0cc31b3433044db8ac2136c2ba858a9f2f1974339c6e50ce53e5629c86770d9a1b027c9c3e71f2319747c7c6e50cd1186e366861a9f1b140c229833306cd3e2e2c384870d961b343434f898aba102c1d383c4830f061c1464f87858a0cda7c2c2c5067908fe2b2823e851b167c1464f83861635ea7c0c6ad0bc93dfe10c823e9efb156c25f8f7b8b4a1a4c36686dc9ef3061c0c485569eef11641b64f758aea163a7b9c45906e116462b085909ee3124c1d14f6f8b36167c55b4f6d839601627b5c1cf00b1100e05a81a300410ff6201854707f9125e24b85ae9ed3309c21b8c2e9ec70afc7b14f67857a0bfa7b2c49308f13d8e1a783369ec315642d24f5f88c216ba7aec59706463d6e21c8f598b4a19cc7abc6e50dad3d5636486918db61a427a9c4590b5d3d462aa854704bd3d3e2cb832308793d3605381189e970ec41d980209e93166410882a3051e0a0a7a3c59708ce0eac21c4f45881e0e2c79e4f438826106c5704f418826106c51145878ab2161a79fc38d07222cc279ec2f70631) (ReplayFast.packedGroup 6 0x14e0b1816718de06d4640402b865a00ac0358087011e0ad42ce859b00a6310c66f8fd520c10dde6558cdf0b3a152c2a1859b09b233342618bbc865b32ec029c02b0b3a153c2a18053112e07ec12d82a4856b16742cf8cd320b23302029c05300d50a96320860884af16742cd900082eb0aec19641618b3a167c54e410782be058466d40d79fea0212035c06b005616742cd8cdf01ae33347c28cb1199d035e66f84f1195501ae06b802b0b3a153c2a1859b02be01ac083847908fe05d412b8f852006098c8298641054a408c12a8a34854b16746888cf91eca178464986d31871095e2ce8479201633cc7b1848f19c60c5467b41758b3a11e41798383201634447b185ca820f16742cd83811a2e0e0c1bf9043196501ae0af80d700ba012403580850baa1b1431e85e304ae041c61e806b01ae057c02e8049005602142ea86c50c7a178c12b81070ba21b4c2fb85c10b3a11e423f847d07be11942a78543054e31b47b282a52006098c62e864102e90a966468173054a04840928c9d2026311a12bc59d08f234446418cf880d700ac2ce859f1986057c02e804901ae02142eb86ad0cfe00ac2ce859f00d64164662815f0056152c2a1847108da0f7c23f825680d700ac2ce854b0a861364659806b005616742cf9059198d035e1bb82b51956035c015805d0092167423e83df19be302c278c59d0a96150c17984f08b271b5432542b5856a0dde1ba837906e63f1a15ac15f01ae00ac02e80490b3a166c23e83df010a174c2ea86d50d8a17a4306864b0bc60c3415a8cf9187a3e1480182a7208a164a15ac59d08fa0f7c1868cad054e31a41f88cec81af00ac02e80490b3a166c18683770c62336c66681611f0a333c66f80850ba6175436a86c50c96178c64882b5001e0c5c17e8cd907be0fd406b8c6486ef16742cd837706e64002318c30d005616742cf8cb30c62330e54e8281194d18c62ce805d02be0124042802b0b3e330c82c85d70d5a19fc2e986d50c96057c015805d0c61330e02e815f009202142ea86c50c0a0ad400882ff0982092c0df4cb38b3a167c54e8281197932c67ef8cba99230cb465d4631998a11b41c58329205913c626c806b89862f02015c06b005618c4046808f09e130e62fb81748c6318c4015859d0b36333461c8f85206931362128400987318c4035859d08fa0f7c015805d0092302e666900318ca02640ae80851fee035a318c02b00d601740248cdf07060c34083863d0d8a1754042815509e332242ce8f6519a5041e2ce8479020e0ad415d8cc3086b16742cd833c820f0e0c2ce847d07be11e402482f9061e130c318402b80d616742a785430b36167c015808d010e023c2788281020e407421a8f65191e3234642900304c63174649825509e6279a21ac4650a9e150c2cd859f1a0240646368cb104c609544f384f31a21041e035802b011a021c0478c0b09e20a042ce859b08f210d47ea833b19220d642488106981716746268f65187110d6179859d0a96150c2cd859f09b210d47b28c8f1926321427982a8886b340468884f3086913c62ce8cc11eca321a21ac2f30a96150c2cd859f086a32c2015c4f10502302c0158cb300d6166c2ce8f85064204142d4859f1f8e0de480e8cf300c63d9482f814f0fa132ce015806b18160dd42ce859b067a0afc65984788b97123c083c30f061233aa015c59d00d6302c23c859b067a0afc0af805d009202142ea86c50bc6339c61e8c0b0b3a166c035833d057e3e1423c82b508fa0f7c278805d02be012404285d10da6339c671802b0ba61b542d885cb030a0a9c0098c69020e0fc48158ced862e33da673c30d19670c3c1848ceb091e339a605c4f1050201ac6058cb319da33bc8018c6b0a9e150c2cf8caf04c6340e12a89ea99db01ac2788c0b19660a041bf83250b36167c2a78543201633b465b900304aa098c4f34cb38b3a11e41bd8cc2981713c40af806b00ba01242ce80850baa1b142f18cb31a06415c6779003181631aa681ccb300ba057c02480850baa1b142f1806b19f3167423e83df009241246764c6da03231b2676ccff200631c2153c15f00ba0a9a659c4f100d61674659905708f2330e187830d1a06123c6804cb380d6167418684791a22320e247830f1a2913c60358c83064213c48164c83998e320c1c1905089e3167423c830f061a13c2641ccc70b2601aa61ec0490b3a32b48018c5f1817412c23e46319966123c658459380ba057c02480850baa1b1431e859d197e329c3188cbd2006164c63046318092167415d84c305f20f7c23e459388fa026412a83df204113c6660848f19850a9e04c8255204101ae03582a70b3616747c28cf906120c346768f631a190a9e0358d171a0a0a9c66d443589b20aa62618aae854f415c662406b854e01ac154859d0b360cf415f8435209d0aa62ce859b067a0afc2a18f850a9613641c0816100ba01242cf828105520214043808f203a419455984c318790aa62a1854b09b205842cd859f0bae1ab431884f105522acc55b850f157641a40fe885f036e32c42908cb489e3175c356863120da32da21ac309199501ae8268cc7061a01ac043906280db0094036406b870201740b08049010a174436985cb0a86166c2ce82a71f0a152c26c859f209a329c2618ab302120c348318025190601aa153c437199e10dc65f8281195e)) (q (ReplayFast.packedGroup 6 0xf721ecc56307b10f562b183d487b7158c1ed44fb8b3613fa278c59b09f509062b28240848b1594122446d8ac2162a226c5610b1d0a2e2cf828a8513167c14443f18b3a11321c0c321001d0dde2b28f7e865b0b1417e4327805630ba192c02b18590bbe0158c28856b00ac61342a780563092152c02b1841098e0158c1084af00ac60e410d8b9e015204bc05d012e048c0864253896600820dac5030b5d046e35c8612800b092c00240d98bf605c206ac49308e901ae00e82fe800b01340af80051f9e1814362862e801f003c0da8105005614f42a7854304c603647f58fe30276095c0358f6f183a32ac6218c5b1976072c3158241193240f412782a680d716742cf811f012600747f1813b1fd6041408d81b50b5214f42a585430b4e153412981cb03a240f47fe84d101aa3d9407b82ff07fe0f5c035816106de0a946358c4b193e34140f0902e82c3007400a82ec81ab058406a42a7846e22ca12bc00f0b3a167c08f8015020a046c02c825281ab0a9c2d485a706da0a9465f8d0918d63404625805f02c603541bc808b1ff5036600780d9199e041408d8cbb09e6337a06cc00f036a153c2a1826305de152c2a1825703a213440e581c11a0e0c940da82a7020a046c2ce859f01b2058c12682b5023e007404982ff01aa3f440354325813a3f0a177c00f04ae016401a85a90b3a167c819406b80d632f2152c2a501b20c8c5088255194e13cc65b42b5849a058c6428c57192a31cc1568fee855300dc7b642a78096013462f4257820a046c129c02b184e30cc2798c1883af22fc492827311f5042e00f82ee820f039c2004085805630c2032c26f14d9014e1a18a10801f152c2a1859b0b3e003c63f815f02ba041c6678cab1976337c632900309e6136466683770986042c557400f9fe2153c2a1800f04c631fc042805300ca333c6558cdf18ca13cc1278099009a00ac60e82f30b3a166c2cf89e71462042482787b708fa40341ef80dd0bca1ab43038fcf03820162032c54f0a86098c2cf828100ca32bc6818c6a80cb153c2a1826300ca0586125825280cb0a042ce859b0b3e1c7c4ef89e7064a10dc06c84f3064e026465b8d17030a11f41ef82a701ba17942f186ad0d8a16cc30785eb0026075c086802300ca0774090807518a9014e042854f0a86003c131854b0b3613640298ccf1956333466f8c65098613cc52540538a86152c26c808518fe153c00782630b3e0a040298caf18d6342480d825513c9014e0428c7f001e05842ce85430a9a014a129c24d18bd043e0e88058810b31fc2a78543001e098c015859d183232ec65f8ca718c2331c026809904aa0dfc04282f3021e11f41ef82a701ba1794356860704a63d946438089187e00cc02c8f6d0382325c0c181b884a7167423e83ef08f200ac60c85a90a96150c2d38cc10946022c61f803304a60d9c7b3805903a21342129c03302f201da087c59d209a28d2042c54b0a8632f426c82b514a1003e0078c7f055203ac0078c7f065a400c17982a90b3a166c0428ccf1912413c66f84f31fca043c3fd81251885021680182f318fe3fc41f89057195e323c12b804d0702416c1298085021e022462543f18502400c179859d0b3e324c82a8fe5021e1f1c0928c54865b0aa407585430a961364154859b0b3e0cb42368cce865b0a0483582810a86152c26c85a90b3a166c2cf816108f211f41f884a3065a34742798aaf19fa32d20b0c2810b36167c82381611a2d11b66558ccd19be130c2798377155e04247f2880c865b074429084e6855300ac2ce854b0a86166c2cf8c17183a309c619828109e62a64609900309b20aa46124161850210dc0b0400f805630640758cbf198e0dfc653804d0056306463b8ff1190e003c0428089187e043e0198fe500b207d4401400f998e0dfc653804d0b3a1754362863d001e400c23e8cbd07be0aec15a82f8801f175c356867f0ba61b542f48cc706fe329c662843718b2043c278800f20b907e635685dc81b3172c638405388fa313423c402b8056046c2ce859b0b3e014c63c8cdf023e007406c84f3067a333a06cccbb00a700ac2ce859b0b3e17440298f85067a31f400e811e80a71744015811b009216742a785430b3e17840da811f04c60074049805308fa0f7c196846d09e632bc6778c6b030a09540fc80d888db06d465f8c6102c617da196c04918e2331c65b8cff02c609540c2846d03f317943568607037e130417f40538b3a167c08f8093036a00ac08d804900a60cb42fb902d195e31ac0c2825513d603540ea85e511be1ab40fc860714b2143c0df45f78b3a167c08f8093036a00ac08d804900c20dfc2798ca718c2095406a85e50d5a175c042808d010e321c7f58c3e865b00ac029859d0b3e047c04981b50092331c68b846d00be0e042f286ad0bae0cb404245d1805616742cd85f70b3a174423e847905e6150c2a685e1036a31322e8c02b0b3a166c2e885f7867a007415f8fc318f517462a1854b05e61364015811b0a9e153480585e1036a098c202806b00be17dc279901b1a0a174463545f78b3a167c08f8093036a00ac0298c7120ce32dc12a9021065b0234043832c8bc300ac63f45d187ca2e9a035c5430a960bcc26c82b500d511b60248c7108da32da2e5c4f318c111b612a80d4865b324c7f58c54856b331c2618ca680d7329c630825514a1) (ReplayFast.packedGroup 6 0xdba7f1c4b9068e3f7e2fd86969fbb019c7eac5b10bca0d327e8c50f095613d27e7c1391f320f227e3c42b18d93f0e01f807c9f7f1a4435985168d6b189c35a4fbd85a20f627c1cfad0a5e0f1a7bfc57109563d5a7bac57508d938d671a824f1d653dbe1c584869edb10bc7cd4423884631c27b2c17d01f9397616f84b89ca306347be4dff85be14e629c8df58bfa0f126e0c5fd0a7136f636485869b67178430e4d1788ae107462a4d159bf604946ca4d11864610e2686c3a9078d199e30786669a13009402a46b78d6e16c2683c5b11a0b178425c4d0383263272141c59905260a0a28cc5b10b761462676c4a9097533ae6768ceb1bfe04a46de4ced99da39422e1c0870b860152680ce5f1cf204946eb4cff82ee0aca67ec5bd078d33e61d48c2998521b7267bcc73078933ce2ac85870d9233be3488fad0a5a12ea676cdf5025e36ca675c123024a366a673c1291b81221601f807890eb221416c887499c703841d683d51ece1002141c1d50505337e248847a8c4339d40928e5c86fb01841be862099b707140c1819a99b3030c122435788b20d5c2d74cd38a420e7a667c2db1ef933361db83f70592155a616c3b51859331e25484bc998b13ec281833680d317140344cc39f0a3e1c660c50309f932fe257857d0aad32f605080e299770fbc1814cb7843e0a2265ac46100e6054a659c4ab0d7d32c64b5829d11e532be14f87d0995b10bc2c84cab82fa0aca653c7c30536297a64fc24d1c55327625384ba99330e9c20483c6992f175c3474c958b4616842539016992710bc22d849c992302fc1204c1788be305a647c549191b031c1204c8988ae0f52643c3b5088d321604e811699070ebc1ea4c818a0216ba63fc2c505fd31f60c6823e85e3010c17542e785ce00641784c7b872231e62d88c778b76146a639c5fd0b6531c62bb8f9a98df17941a44c6d88a20ebc1eb4c6b8cbe1a4425c8533078931a632f83c498cb0ebc1ed41e580b6017c0f24c618b3616ba62fc2190485317610c824098b7085c6254c59875a0f6262bc5b10bd613e262ac3ad07ad313610b8242989715fc7de4c478aca16ba621c465088d30fe0bd82b2987b114c1998444987311546164c338d0a121a618c2d107a930be2bf80e108420ffa616c113088d30a633083c6984f17d42d24c25834a1a8a065c0cb07b517762ee86d698430ebc2224c1d8a7616ba60cc0cd0485305e06083d6826f02bc09b4c138cb2304630681e698171b5c107901f050d2ef62f28678955f08641444a99841e0a1a4f2c06100b62792525c06100be1fea518c0cd0489279e36586a693cb0e3c1a449df80ba016c14d88fb82de04d23fdc4a909f11f1e1d4843c8be317942f8463f809a18fc80385b7201200240dd45cd88a6112a0b8c1710b9a01a23dbc03f00ed1c7e19d833d057e3dca372c4ad09e11b8e22d81528dc300cc03b46df8142045a36dc50b06dd1b561268fd28da7029410c81168d9b00e408746c5876a113c23984448d87027409d81168d8306b40d7821b0481094e25a82528d7b11747df46b985920b1c2ab46af88b20d9a237c5cf08dd1ab632082e88d530eb41ea410d855a0432351c217047d1a8628184f08a3f147c2d74493892605fa34fc45d0b5d1a6e7f48fe68bf300cc02c409b8136038a2e6c5cd0bf11a5601b8058806300c411b80b08b7f190417642838b7e0a0a349c50109e11996332854c8d1b11741eb468b8a3a16ba340c2bd05d119fe00f82ea8cf73de40d746718ac216ba2c7c3e501b907e60fc858e8cdb3de40d946658c0e172c13c46579ef612f232ac24f0a9a3f842a5464b8bfe14e2324c2bd05d5191e1af80788c8b0af4176464185860b042ab41f1807a07c41b280788c7b07c42d7463b80aa3f742a542618bf616ca12cc2590a9209822ecc04d0bb1035e02680d68807030c201463980be41020bac06102e911c61c28470809f013c814406d80b601b2318c3171f050156024805489f3165427c44f78b2a13da27ac59509e910e62cb8438897b156c25e41b9809a06e20ecc05f03b1044602e811080d3016c034432b80c20caa17cc04f05f106fe02681be837701340dd41bd809a06f206ec04b01b9036e02580da86530184194423b8abe08ea1e5c55d07950f262ae83c8878f15741e341db80be076a141c599050510f62cb843c8877165c21d42878b320a1a142c59905090f162ae83c4897f156c25f44b98ab612e225dc55b097518be36686c08c5b1b3434f462b8d9a19b2314c6cd0c89189e36686928bdb1b6c2f646218da6409230bc63b0c71184e31d862c8c1f18ec310460d8c76185a2fac63b0be91826346868a8c0b1a3433d45ff8d1a19c22fec68d0cc917ee34686568bef1a3432445f38d1a17ca2f5c6b90d5117a635c86a08bcb1ae432a45e38d72191a2f0c6b90d2916a637285a88bbb1b9435145d78dca1a6a2eac6810d5d174e34086288ba31a042ff45cf8d5a19fa2e5c6ad0c4d16d635685fc8b171b542c545a58dc616922d9c6e10b4916c636f85a48a731b0c29c45a98d7a14e2009c5b50025163e2d980128b1716c4009410d811a0124086454d809a3f3a2a5c09900963fb204bc155012d14f62cb903e883f15dc20f44ff8ac23dd2121c565048513f62cd84fc87af158c1eb44478b3a111a224c59d0891112e2ce844a888b167422243dd8ac6))) (q (q (ReplayFast.packedGroup 6 0x174030805b00be3b7472d8e8f1ab204f41308e7300aa171c2da8173090a1cea224c1130891177638e81350c220cfc0f2849f80f2006419c4261832a064438341e583ce050e308806100b6017c0a1829d03c908e602e805f153104fe09a871d0c22018402d805f047204fc0a181e5a12e1d6209fc71d026a08e42af805b00be165424f813f031a169460881e4827f017c0308e8f00b637342af861104c20cfc09f807d0076177209fc06100be017472d805b1b9a04fc2eec2371c15127e38e81350abe184411c8261067e017402d805f06720cec00c844300f236c2130c5950a121d6c2ee8a4a84730a740a181e58c22018402d81e703ca1c1a0f3c61100c2016c284875b03cb292c84a86aa82871d7c2848708826b1c7409a849e82770e3c24341358e3a1844030805b00be141413081430b2e04d4381874d0276065c16f81e70be20d2a09ac71d026a09840a181e50b321414308833f00c2016c221823900f6312209dc2610a0a016c02f87030e9a1cfc0cb8c13027517c6306865884c3141414e870c82871c742af82610e3a184402d8061212504ee030805b0c220d241c3834b05a242444f287050a0a16b402e805f0856128c1ee8c8902860ebc09d8db0893f42443b0423982261cba0f2c05d00be31d209ac71d047204d437e81e5052e0a4439341e5826a1bf484886110b5a018402d849f13ca0d24382838709361ba428281e4893f19642f2860d0e59079684886110b5a018402d89e506960d243828387093610ac30a87290e021d4c08d81e4826b1844030805b212604d428290910dce1964306849e826b424437386110de21cc409a870513ca17c44ef41358c2216b402e806100b61ba424d849d070e05a41a485f102691ba6848861108561ba43a146fd8b5a1d74308855f00c2016c3a485050e9e1bf42d8874b18dd1bf614b829d0df91d3e2cb87508e970e34308461585be18523a4d0910e921c14308855f0b5a0174030805b0e9e1cc42cb82970b6216cc2f2860506921f1c1c387430856126a3a4d0910c22279432c85e50c1a1d24282874a8e93157c3a787310b2e0a5c2d842398e3a424411c87490e091d7608984470eab15541464749a12218444f286590c1a1d243a5c70d053a127a396c7530e96141439647538abe166414885b08e971d2c37dc291053a1bea3a5c55f0b6216643a5449f80b6017c386849f0eb91d2e02d805f0e56127c37d47498a0a1d82373c29f053a1bc428286e684731c742d682390e8305f424e449f832e079a11cd0910c2210ac24f82390c291ba6030805b071a0b5c1a486530cc23e24212874a8c2b018402d838d05ae0d2432986611f1210943a44239880e18442af806100b60b7c1a586530bca189c33083cb078a14bc1e182390b61127e30885ad00ba018402d805f0e8614143808741053a065c0f386150be617ec1a48387093e05a40bd81350dd11c16308806100b6017c3aa85050e0a1d4c84cc29d212f065c0f38615212b17ec16c834aa1234244308806100b61aac2fd9093871a0d22848ca4b0eb91cee63785b08c2318443ae46ff843e096a308c6110e76141428186fe8e7718442af873b0a164244384473b8abe1cec848c595149612a435385eb0c4e16c411984ba8c23157c02d805f032e0a740f386110c1a189c25d852d0b49423e26f8f74a11b006c00a81b0a117093c84250898aa61352662ccc509f9421e04d8102a10b060c0e181b8a10706140df4ca7994e0a3c14a87d4a1030a3c14a87d6a0ff1fe414a8a929cab0b7c6634db7853e0a844654ce79b6e339c72a507d88ae0f5a82ac56f0ad63002827c57f0afa0c0269ec30d1a7918c68278d850c623622827d055209d41ee2bf83f904bd41e616c8b429f7f2dd416f8b4080d3009403444419f7e12fa053c0a70881036604c81250112036283bc183037141d62588020a0e70af417e4069810e01a402a413b82763d3236ac08d00a903660ab82ad01b21b52838c44308f141be28184b3066213c23b3c76720de1dec0ca8788a0df06440c9879e8ecf1d943b981970ecd414622d9050821b0564086506d807e01d2835c4c3037541a622e83daa0cf0ea41e250658cbe1a142465063875231a27d7cfaf09194186247905f886611d282ec4950b5d05c6097808902e136de09781231b6d34f678783131e4534ee69c8d3d060a34ea82dc3051a5d3d260ea8f488b7b16f42c350599e1e0c54793505786120c3c78d5055861e0c347984ce38afe338a829cd7b060e35ca828c5090b5d39fe81381ba9cfb39f41868e7ea09f3c8c18b8f26a09b16a4363504b8aa2151420050498aca3d7a26bc5930c05134e26b854509a5411e22e8c5485770aec1945045832e12fa7c8c2db074e3e447da5043894e12e2820c3a71f6940fe2298c46a07b15dc2365035874e0f12819c1bf1fc20372817c57908d940b622a85ae9f233e441e2502b840a06ba814cfef1865192e2b7864b1f6940961d38fb5090e408e7c78682a03b15442aa818aa03711540a950198032007c7a583d88883110408f501782ba026406e500d827a01d2805c3b7059a155a803c16301b9400e13989a4a0031b2434884b89ffb167c2d74ffb87620baa7fbc2db1feb12a425c4ff185b212e27f7c4151fdb0b6c63543c38a660f0c25e4feb8d66146a7eec2a11fb93f9e2d6814f029a00ec03c4fe58666) (ReplayFast.packedGroup 6 0x9cc4fa518984d228d28c3c269147d10f6082843ca2d310b48b4518589be11b28c1c597178913fe26f84fea3030a744a0517f832e0a747be51178b2e445a8bec391208a45ee35a851aa2f3019c61d517781e60aca8bac42d180d45ce2a38fc0a2e30f9c8b7c62b0ced45b62b68a54a2d70a5c14e8902a2d303041ee51678a0e19c28b2c40718d9458e2848ffca2c30a74480515f853a23f28aec29d2267065c899515b947e099457d51598c36455e29a823aa2ab0a743c75153852e0a7448351518afa12c42ab50d3a1a62be28a7c277106123164bc829911892306460829912e945361368f408b4f169c4c0514b88420fea8a4c26904ea21328a3c45f01820f6a8a2c41b0976450e7aa85869047065c41151418ac6141c22e8ffca27f154c14451338dba186c313823b226612f285bd0b70db944f61348a1091f7019c47d513b8abe438a89cc26511b944de2bd8556a26b0afc178513385a202a41ed50938a12424a898c451075e011402083daa25f157c5b790e3123944b61d3912b85b643ba6facdf50d2d44a61d48b8b874e2e2a893c197032a208286ed0dd0ef60a643cb5125852e0a7c14e8780a2470a742d9512184d2292288fc2df19ed447620a82db0789446e2cf8f5e93f70afc4fd5119820a0a3288bc3a919ed235e13488d6a22b0b7c6354837906e09bc4aa50f9853a065c87c5113a1c624ba888c26911bd443e16f90efa1de198c1e250e3853a438a886c2771081442e20b8a3690df1654437510982320a32879c45921e5441e03385b1023607a2865d0cb0d2d209e0ca8826a20b09a446851038d9e17a42625101841a15c42d450ff843e43f62be825e99ef157467b50fb8aba43e62d885e10e0943de13487bca1e3165487850f58af24392879c399093543c62ae886f90de1b72877c5e11fe943b61368976a1d700f403e50e984e61f6a873c54908d91b9e16f855d0b661b7437385fb0c4e0d2c0f08e54a1cb138423650e3832e4262870c4a90b2a341a86fc2a111994376150829b116d436e2b08ffca1b3189c72a50d7843e0a32851c57d0dfd3f966e6899921462b6a6e6cfe51b9943562548ff09b6736cc11d45378d2e1a6430785fd0a6e08ea869c2651479434613a8868a14309cc85045378a6e0f22867cb0b219b09cc4e750cb8bfa0f2a864c56b15d5431e1328a0ea18b09a44f650c384de20aa860c96d04da252a384c2730e1142fe138887ca17b09cc56250bb84ea218285cc277105942de3138ff0a16b09a452a50b3853e202a858d0b1082a2e4a858c40917b931ce63983caa15f0e9c61450ad85be40d2855c59f043e32fa854c2c50671429e2ca8faca14b09cc50f50a384ca287a850c2711139427e41f826b12b942761d4909b874e2e1a84cc5950952405284bc4130b0d42562ba84d8a127158c7fe50918ad615b45164b0988ce3ec24efc9df1611421e579826d146d032e22e82e501951a9e35386271fe941962ac855b138541661488a6a986719d4619482f84ee20ba82bc27304ea21ca0d8c01903613f961398f9784d227ba76ec27315e11bee13986fa93e709a44f94e8f84e22292739c3a70c5d396e1db80209c170f2c1e28237078537461398b029b9f09b44bc4dcd92de09b44a6473b8e7625da66dccdb12e9254613689509b9714a42c34caf852232ba6e4c57b07f536c61e48d598bfa1a5a69ec57d04b51e863d0829b12f1338e050811899b709b44a94c938c12123263ac29f052e1f8a637c7a5053625fa62bc29f1035312621283fa985b129c6834c1387223eba608c29f1021302e359851495ef15d426747e1853e0a5c3f04a9984e2099442943b98772155a525c3a90f8e3e5c1e24a3b85b631ac36449fb808a0bb24f2c16f1f61277e13882731151228625484f90d4e21be3138ff68d0719cc34147a395fe09c445046d98abe1b623b0d08702011d7e2878b768ebb0bdc262475b8b0e15ac4d44759815e32623a7c2db1f111d3620480af02de419464c474b8abe02bc614461584e618523a4c27315c51cc63988b028e871e8c14d897c8e7f1e9c14d89808e7709b44aa473184e62fd2396cbdb04e62bda393c27315e51c365ed826914751c2e0b78fae8e1309d44374707853e0a5c3f2470585b6331a2dac5b512c20a543cb47038722146a099c16f02651c062078b508dfb103c5a946fb84d227da378c97d12b609b44e846e985b612f236cc2910db11b9e2ca84a918ad1b662cc8c0a8d570a4414f82970f7d185613489fa8c2315b44af45f192ca0a543cf45dd882e10244d345b585360a3c3ca45a784da257a238c595139d11262108ce286770e1c69e4261852a1b6211cd05720b1079e2298fe483cb05e464941758052336a0b9c37b02e9059e0b3847082871154224413f88aa30b2036c08700d904d614882388003000428081350eb61c74308805b00c2017c28290990e1501fe01e81b28003000402d806100fe017c6e6407f8e3a04d4308833f03ca01fc286408386760ce41d782bf07b501fe000805f00b616b438e8611067e16ac2d38339057e0b146e48dcb00fe1a2c6e8407f80b6017c1828dce80ab0bac1ea40018e3a04d409f85dd0286079c308833f00f200ec03d88850b5a01740308001053a1bec383844914961c0c3558605087a1f1c1d283db0e01000619f8079007a00cc03d81210b2a157c03f80010106)) (q (ReplayFast.packedGroup 6 0x2c2897ca5504d2273a888d111119943e6420826910a543665be8c91225e266a869c3210871169e2d3826904e62802863cb0b04da2952862d19123394296139899aa09b09b456e49b3812e2fd404b89471366478404b855b1f06275487c8c06a0532754588826514b539ce7398ac89f63454c8ea4fab8a0e0dc272ac2df219639524d9c09717051c9e39389b29f2f3f5c64e4f7fa1a626ea4a8c9f304e625424f9c9f312e539ce863898a89ef476c34b41df8ab61adc28b86b30d221a9467681df09ed37066e0826d214a25326e0cf9712dd1a9e35384f69467464c2ad8a33095224fc9018bc2946728cc14e919b1b822372519c6dd0b663e54302853d146537067ca8676977b065c14e90c50c2a156c2ca90d8918341342c348278b0e3d5467648238d22197c6769209078d1fee283911a8eab0c843fd46e7832e209a34dd16f087508b65de8346812f025c5e98097045a2f7213fc5950dcd08b67ce8097045a32dc7d585950952156c5da892f137a09fc14e86dc8673457c460427f947e2e6481489bc845b3e743aa422788aa044c197822682ab475c5f040979f3a0ce465b822d02aa3eac3aa827f0242460c1558ba117762fc44e28a490756119c2af820d0dae3dfc3398beb0a7a15d404b8fc116dd19e60ca882282ab19e411683390eaa46c465b827f2306156c15581210dae19cc0aa8bc5175a2df429e8467012d05562ad85b102361b5c33986dd055604842548e731b8205dc8b983a923a23d74082809712462c9c0cb846123fd025e36e86611f5a1a142048c991f62121c04b815501221a6a8b9cb57144240a61d58f95841a15cc3174e738952156c2d886dd0bc237042338ff716ad37065c68a3516ba08342b98e728cf3156c11683391f5611c44d489cf0eaa26c48d083ab0dae1b747ae86730cc2263429e846102ee47f4082814c845b3e7411645a3882a40a22d0c5f70d2d13e61d491ec845b08b47d58935053a2712116ccb724223eac11685a30b42460425484f9053a248c48788df07560c8c10685731f2a3d1a27cc4a9135223344c683231e8e19dc33c86270bd613e40ef8cc71caa0b448b4899a845b3eac8c084610eaa48447d5921522e6167c2309167241e12a465b822d1352266c2049028845b168c2d0829d046a08b4491891d11be32641d585731b8109262d185a11352257c1d5853d0ae609247ca4827904e233290ac46723420a7449152118eaa3eac908521388c2459a908c927053a26c28c0d181139d483e4e9829d12890ce67ce8338a41b25dc14c88c2a417041486b8a548dcf0c8c373520981520634121520585b62e027acd0e313010ce614581050672460c7ac8b03126a2e845dd82990a7a18142d9855f1f562712901c29d24053d667d5855b0516041419c9183240a48244918927119a14f48c88f58a4133eac14c855b23061b5c3399209136214f44d452098ab6482429e90e3175948262ad90e31789481690291911301481e5e4853d176148165788aeb24073d6429e50e18ab64382900c0c1085a0f5a8ffc1e900c6053a8fec0a9018232644cd44f7895213da8fbc297053a23fa19cc11308aa47dc3aa8577076a112c85483390032473c03c8427029e039420051f788aa044c3aa83b50b9a0cbc1468227a3ee089a3aac1130eaa30e28fdc0ed01d205328fcc60d0d3147de05e806f02a147d6089828c987311ec61c5029872240a2605c3911fde302a8f9c2db075243ba263c4ab0ae2143c0db84c6a2df45bc1f451f1879235647fa51ef85b60a7488b50d9a1b21b7288cc32305be446452551ed882a44aa742c2df1d0947ae1328a12a133156c84c51e985be419c8f3cd59097d0ffe23c83fea3cb0e341a351e384ca21a235dc6bb090d408e8118488a3b717f48ed51e1843232428efc3b70aad476e8ed83c6a3bb19cc21d51db815209027d3c2d7071610547d390668d77182435d51d984ca28d2358c5d70d61475e2878bd8a3ab0a644bf4f838b2a301a2dec4870d0a197c7c142138ad616f47c441f985ae3e22058c3c7042a084c0fc80b0a3a70ea4191841505ae0e2c1e283470bca198a8e8c3a90875473e03c8150a39b0ea47a751cb8a5633da8c1c595230547268a9897f0532232a861d1c904da430a8e4c82904ee25228e3c5590ad212ac8268f60a38b15b42b48a1aa3870a7463c51c188362d9a51ec415147946fe3088586a37b106c56851bba37226ec20a8998a373106c20c8990a36f106450b485190a209941338870a36b09cc13a826910893cde139827510c53a161d38cf6969f2d3c20a841b23692e5e7988e85090a3cda144c22705112d3e5a78419172d2d3e5a7841316c92e5e2058b96a36b103c5aa51b38ada15a452851b188be45ce060842d22e60f5a8d7c88502a146b620d840f134d30ce29e8467186522e645c829912d946ae45f829912e546a645e829912e1469e255850f09ed46962b6856b129d468e2b68fbaa34326c48cfc4671351427e84f897ea33b260414c88cc918f231c14c897a903b20ac14c881ca21b44344c0519b924a14f44904227844a089c01051998ada15ac4f851938b2e16545e149ff8646464a428c85104e227fa8cbc56b0ada288a8afc29722bd465636b86731e9d45a622f9168a327119c6198f46a3230a5c8c7c29d12113ffe0258ffe8bb703042ed518d874a0f528c5d0d304d2) (ReplayFast.packedGroup 6 0x428688689d48db7118436d509f88aa111254cc841153221ca81bc26f10b13f9e85090d115f13ec64dd883504ee25d27d1c38d18f13e561c58f949eef15a45d348519eee21427cac2d7082a3c4a630c50518c12146428909e9eef46d486144f789ee30fc04b4f5d882626927acc41315d513de65b84f69dbb429456e4e39843e47d26e6c55b21c62752492c71f1eed13de09f8925012e101c27b4925a3c2249409f84191b9937fe76e89b09a5747ac4c74cc78832104c4884bbd88262b32492d1e1124a40a24f9c3530b5d249604b8423027e101c30a892493bf15ec26849b39c7a34ac1868e3892b3161c13990c889ef116c7d080c102f2256465e814c8227044c225413f996e04fa13fc4f713a904fe09f827f1f42025c22d89b31f4632f44acc0c101f9231e8b588c692a324ec0cb89c89183277c4e647fb832e065441246158a923e6a13fc097085604fa113c2bd060104fe67f813f198e086410f861512b212a42ca8cc7043e08642a0820b027e089c3fd88c113e609cc2ca84a913e6156c86082df04fe22fc45983a90ada14e213fc29904fe25424f9c9f3177a44124f9c55b12e625244b683a90ada37fa460c59f012e116c2a085af0ff63e52113c959198e086409f8f5912b2331c10f82190a82082c09f809708b6167c4608227136d23067ae855b13e60ea487184a90b2a156c4a4856d1181256609f8cc70432087c6e646158c2a09b413989588c2b18544bd4f5da20a22da663c13f1922331c85290cd1eb33d6413988cc9eb30a648784cc7961624242ad8f5895bf2c3c13989d2935f0b8411f48dd87520e9c56f470d95b209b450e44f7832e251a09fc4f71eba086404b870d027e2e0c46e89af127e47bc5e149af812e04fc66348dd939a47cc4d7470d843e08641058fb117063e0c46e893f17560a740cb83a705b61c327d8c55b133227344d3895d0b2a12a41d385730b521a3c7fb42278aaa025c22d8113044e112a7cac097022605e47f34f5d812e15247b6475d8a1e1d726e8cadd1336099451049b78a1a16ba09fc473027d13de27b89b723ea47846e88b7b127e2f0c8f789cc9ba347d45c18cc7a3e62f2a5c4c943032e27424dbc423012d26ce0bc809689ef13dc49289b323ea301c5e59119169926ce27b89251f06156c5aa8b7b163a12a4146810502262d6c37d8f4f0cee32dc50f8f9519222662492c097051a044c0f244f789ee23746034921a3ba1b5a46ecbb3225a2e0a46bd1f903d113de04b84f70866079623e81e48e7717a433744f78b3e025c22d916723ea460c5e28b5d09ee44b45c444f7924e077c2ad8b8d17820e9c84788970326438c67684f713611c362ad85b10bc233dc6638b7a8df70ea41d58b5483bf143c0ef462f88be0f5a04bccff012d02c613989c4812f18bc04b80b11f721a6e6e889c48c5f02c404b85dd960609b4524414f8df61cea04bc0b1012e2fd2058c0970162086410f814f0bba1c344db45dd8c5e177404b814f016208644dd855511ae117c496820b0d35235e4d9814f0162087c317913b11ad18be0a780b1043226f20a7c0b1029e18bc46e814f012e301a46ec21f216918be058814f0432273a0a7c925029d177649080b0829f17747d0862f016208647ae814f0c5e02c410f8219041612a42ca855b1362257c4cd83a90ada1afc36491be829f02c446e8455022605dc0a680bd029e1554225822700f13d7620b899a8bbb1774492c0b10c5e248610f8219227644422eec0b10432155446e8c390bba087c31784a90b2a082c2ad89b108be46947d889a88bbb02c4317821f0432082c04b85dd095216548d2855b1352266c1d388c091bb18bc058821f0432169a34dc4a90b2a156c8ae462f93663e844d9845f09521654058821f041615542ad80970d3630e481b88dd124224942b983ab0c5e19dc7ae919aa06f025c2ad80b10416086410f8595095226cc34d8555187240dc22f915ca06f117c4ae89a70ae626bc7d8c3ab0c5e19dc29e8f5d820a030481b469b812e1a6c058821f1f62025c34d91531366117c25485950162082c2aa855b22651a6e05882190aaa025c7ae8c39135d02c6058869b17b9457e2ca9194a273154426851138af6155c83ac4af20e91a6e34d80b10ab6444a897d151004143be168918ca1b3104c4cf50d784de227a519c2e307b51a6e0588c911379181602282eb0493007c0d740b18d36092486c8a3301623e844a085970ab60a7413485b30c0a2eb4905853c8d3709245198c91227632dc88842498492324404b912f0161092664889cf21ae43645198c910162117c0bb80c1029a04147d08cb7233e4694254859713520eac34d82491f75435e86b8c91012e43bc897cfa1235943be86b8c91012e46ea86bd0d721b228cc6488597135243142b58fbaa1b3435c519841b192228cc05890d91362249c5e28b8d032e15ac41345dd882217744c750d79f4202c2519c9b31f4243bc04b8c911466435c08285970ab62ecc4ea9203128d28ce877809719220a344ea8105176610cc1d58a329f6344e44834f5d8b2e26cc2b180970ab6273446589a71f62119c1d58f5d13161fec63d89d0a1df26cc7d089b3012e2f2c86cc3af18710b860d081a9004102c64d990d9192247d465b912f2306105c2ac81210952444487189b10e361c744af91bf075215b436486c721de16a432f82d505c2)))) (q (q (q (ReplayFast.packedGroup 6 0x95480bc1bf1fc2405a951c3df07ca4a8a94cc3111b49422e1ef92991b523dac8458d94a533181c7c0824f01b500de01b9298a55b0c341878da3091e3692955c05f20114aa61898d9ca54f36a418286cd1b394a960778da4a547038c6c752a1860e367294fc6cd1b3a03dc1838da4a53b110c7c2529b85524a660e18d94856f130c15b838305f135be94c8d6f061a3c4a94cc30506123602398c73113894a5e94682930532258294acb0715660a8c52843f394922c0c1518aac87db0fcc1f68556a527242446f82a311e54a4625384c8a51f2b6c3f180af12fd4a3614b829d05222382945c46106cd3efe7df8be8a513006417f528784060814942c5610aca415a941c04301a13a3615f82ec8e170a6c3854e359d1a07246ab4e2d9c5a38d2940c0a5022d49fe5108a8b05462b7289bca93145a0a8c575482b9056449c43550898abe3f72724c30d060a35ca06cce691dfa392474180d91bcd09860b782609ebf0eb489b4df9874e10341e34ce799ce37e2726c50b1ebd37ee033834c9be315e42264d159a2a37c26dccdb91c9a04a46fd4dbb825236ea0cdc5492111004e00985d1033549f60d290cca4f7142433852798ad6450a2e6c01d0776045c2e65143a2863fd203bc07703e549de26c832d09e1171616f8ff480db1714036527589b2138a939c391134949c60be84309eab3d5464e526f8836220a428c5610aca21427efc34d1fbe12fa936cfd7097149ae0578b82a4d310645ab4dc188323702933cb6d082a2f42932c41908362d7a931c1770205498627689dea4bf0cb484a525d8ab63dea92dc20b047d078e14981e29d3731ac6de4d439a860c3c74d467f802e19fa92cc03b00f9495e1c6851aa4ab07248bd84be82870ccc0a15253875a49462bf80e1080148262b1859d24113e2e2b584671f1500ce0198078a49f00f403c4c2f875a30ba926cff70832450a925cd1708ae10748ffc04307a93e4e81a83a71f2534461d58d10a19312b48ff4e5388be0f6a357c3990d5d36be09781231b5d38162a390c885170414140828b1511380622e83dc9bfb13842c84dbf8aba3eb26dacdb50252048c6df4db59b6a04bc7294df39be6365a6fccda51bf204947024df79bee04947004df39be604946fe5249803a038a923c8a3107e065c41249c38322064c4e148b3916625540c888d8916706540c988b2a48b10cc08c524385860baa920c5af06ba147c1cf523f832e48b2051c0a301c548f622b842b094548e600a9238a47708441425239803a0baa757c24f1d5d48de135826712e91766809818a8023085c02082408017002c00885d8a46b0ccc2e6494ba46a27b4139894aa46b09b4134896c8913119c244410b808a042c0d95233808a06ca918d153004202d4120522f895e0bec26a522d8ab633cc2948527202947062b291c0a457166c28186708d6b145435a84b8a453031c122522785b61064912d143097d488e25684d0a4430cd4222501fa03e0a1281fc59d207d487e02291b495332a6490f826704e2280290fc98104d6257a527ca4f160a09944e4458f8a0e142c104416582ca163a90ec38f0915486e2cc82951f75486632f86428d3f141c34f52178da2161a39fc4ad0e7d18ee012863aa42b0c842785211821214f2907c08f0919482e1d383e69d5f0934757520988a216ba716c24d049638b2901c0af079548062b68826992f325c2644cfd841616a263accfd0b0d1cfe28284fc8e0f1c1c39f4133853604ca637cc7518dd47fe28084fc8db701cc36d411388aa044a892c45f2401437689290dc83cf140c0f34c8388a2320a832c55f20c90dae2bc8f6c86d30dac2d68368a0ef092c83b51fd8ab63eb2677c55b19dd1ab602186aca3f3069411f42e980860ba28fac0e3043a09028f9c18d097d41f6215907ca3df0a6415851ed8b320a547d651eb834a0dda8efc42b0e8147760b78488a3b708e46c449cd846e27328ebc0df04bd464e2be84d0a31703dc0a94cdba316336a0bdc17b0dc528f68c98a3ca3ab0ebc1d9811ea323464458851d3876e0b3a8e8c21f189541562bf91de9eef41547bb50bfa17e262a85dd0bb12d9470610b8cbe83c707540f151bf851e22d25dec419177946f60608fc6a3770bdc5d94ab78b32165455b51b78b2e166454e43b98af60ee273dce7b1dfa121478351b5857e00828d6c41b083229fa8cfc293052223328cecb83233a2f8a871d0e3169946766038b4d23a62f2a8cdd1b31f75076627981d8886b10d400751958aaa09028c9c41b236d459e8b38946a3232af41518a5a971709dc13688528df71bec5c58b5aa05b1674816518d913a0e2c43e518185260a6453751738afa44cc2ab516f857a454a8b5c85310be0a8c4395111875e427a79bd11112e209d4432482f9e6e20bc4b749cd92d207544e65167980e075455e515d817200828a9c21b043a0082899c2212265191e01f8646a29f24b420a891aa267088c01051199dbe3c0c1408e6aa22309cc8a750a1871612327f3cb3306462ed27d8cfe71f61415e8509057116209c4588510d882a103c4c75105823e054285ad0b521e310648e050e385ae2e0a868c0e104b1433605f8244a193155412d4a3d947a287a861d0c115b6105457c50c1883246f285acb83082a2f8a250c179094142968d98586972b0e3479e4b6396c6102c5ca4b4b87162d2a2dec55d0b79) (ReplayFast.packedGroup 6 0x3e2a093c4c1024e11742289183025a115c1e783cd1fce2cac203842108ee2c9c2b5846707563e2c2c386c90d8e1b4433a8f8f0c1214f41f3848902460c14709412d88a2101c1918421171a15ac7dd829f052a26c47cf8a9c824f13042289183024e115c22e8b33079e101c59e84a9025a45147dd818d053e0a544c68c5f14f904b62b58421164d049e2289183079e04b41c58127093e2eea096c457025a0e345f08bd309520b647f886970bf60d2c033892f0406081444f827715f504b622b812d068e0b645e9412d8ab217942d8829f05420a544de892f154a3e9462f8a3f034a435a093c4512306101c1c58559024e0d24096852b0b0e3eec3688131192504b60968faf024a457a096c131025a12343418f4e824f156432986510bca1b2c33986890b62161c24681270a563d3a260c81508ba1fa422b8801071611443fe83231016127e16c84a91fc511d666d8f7e88df49cc4cf443f9c6a071c0e18d4887f3105c7dd4385803600540d7438391ae12ea1bfc50503e50df62838f5286e331747cd80a9080e0f2a1aac9ab106622fc68189ac86a7166c640433d8aa6090a195c2e520d1004600886a285f314ac2938c2885730edc17d8400856f085c12d425588ae128a116c4671761076e6b783131af1076625684e2837f129c35a41bb864608b468841858a02490c278418385a2450a0bdc42118a905ce287851482cf1034856416585a247ca0b1c5491921056e14c91fc8223141427840dd8042036e25a80d786661a82050c0211e960b8c72940918aa6151412d408186aa127a026c3690a163e142298370806f0d64442400b8822105c5664009887e0462003cd970012368c0038d1f1b3236ac6cd8379009900260488da9000e347c61b8c350a4201ac1d18d991b2e061400481c1039a06ec6ca86010052170436a8d930932369418a8080801336a40058d97001236640c285211b56024410481dd1b3600dc30186072022173c0ec86391b42364419683df18fe36ac265873f19864a7421981671b4d00de00380a11a3d00266d48521074605ec6d58d9900d6334c19f809100120d4c1ae8da11b3a0dfc27982b906560adc32740099b32366c15580071a3e002461a8ffd022e071c01b400b9b2e36a40c185211b3e001c68f800b1b4202341848d9c811b0d3c1cf400b9b3e060c6d48521000e347c005808d1b26001c68f830f074612646d2400b80c2060c6d58d9f070636a42908091000e347c0048385061e0e8c6d292ad0932369c6c9815b01ae002c12392a28143071c80240919b2e02446cf84c31b5502466d484c10122368c29083030746108c2714091800e347c2608fd2809717442e44007800e36a201bc0051b21001e0df8d93006e368c04880a11b1e055c0258dab06f20aa46ca8d97049e001c8424037814206fc07e80a11b1e00dc6cf8f6b01b63652050d2a50142368c8198037806e4a2408740a18d9a367405080dd07ea4a6206ec6cd20423672050c0a101de40cc6d240a181de36940508da3006e0c0a050c6cd06223672040d2411b3901ae1cf84590745013e0ad837c8013076c6cf8009070636aa004c04f1b2e076c6cf806b1b1e02046d584c3001102060278d9703b6367c0358d8f0126020419e80dd1b5636642f384c30b6d013e6cb80a11b4e076c6cf806b1b1e0f7c1f18da5009e02446d1848f067a11d46d58d990986420c26b8110809f076c6cf806b1b1e0f8c6d283df0142369c027815719be364a027c06b1b1e365c12783df0142369c0278d9102c601846d0844308f9058e03583f91b1d04460278d9103b6367c219844302e63682050cd9703b6367c6d584c303b6367c0358d8f012636646cd825501420592005c63f00160be2027cdab03b6367c6cb84c300d6363c0ae80931b32366c0c292af050209540b183df07c6013c2378da71b4a180c0488fe91b464184088446f83b6367c1c1806b1b1e01740ae83f981263fca0edcd9700d6363c12781da867b01ac6c78d9b04aa365a0edc06b1b1e024c00e8d971b36366417e82ff07be130480380a19fc2420a035cdab1b3636646cb80a10c0601ac260824b210501ae05086031b2e366c6cc806b1b3e092c02740a1814236446cd8d990502365c0c283f9012600748088fe903b6044427784f308660cf46d043f9814236440af8d9a870b071c94d8d1e856f175428841839b464a7c6cf416387ca130c80b415986f24022026c04d0122071c125854d204e4aac0ac81631b26363c07683171b4900de0df8d9303a20fe46d3815b1b560e1402c80190d9a36747b58d950a4213046cb8183056e367c1d182fd006e11fc1ef81bb08de181a15bc3f91b4e4a6c183906b1b4a182c07786331b1e0f9415b43f987f2369424783a30a4236a21fccda907f240ce6cf86cd25410fe61fc8019021e36a21fcc3f91b2d00260048d9a87f30bf41fc90328b6f16dc8415033837e364c6c7815721150246047809120654a7e18692a71a3d40ce6c981bf1a3d40861828d9e9fa73d9c95440db9b36036c9538da2800f181c8138f812012001c7e940db849a06fc6c981571b2e060c0e181b90c0e3e0406d83df07ca369c247847a837f36a40df8d9703a2366c02c80eb0032363c0b1908b05f906fe94f8d9e801b0fbc66f400982c6012c12a800920124084813800d037d0026003800920654abe6cb8d9b030a)) (q (ReplayFast.packedGroup 6 0x216a031c0c7048a01143e48c8d043a36e40318021018e091402282d1191a15247e0821d0aaa3e7c51982bf14ee239c4748aab07161f2c7e1841b0ab2019c7ee859718a22a5c1e6869e80c7031c122804505a21f247cf8c8d0a923f040c6821d0aaa36e403188f1004228cc4738a7b0f9e27861c580671fbd018e06382451f3e3e94646821d0aaa36e403148e7818e3e9422f8fa1239e05dc0a98683997a1a0a031c04505a2063420d921f004228cc4f0838b1a3e239c7ef846508be4444031910493c327642b6922491cf106c2ad84bf244a1784293856d0b62233c15087a88f933e7c0638fa5191a15247e08245031a15544f08aa31dae15b41688a9f1df2489447382d1080e31b460b8a950f92165c1508f7c9df3031c7cf8c8d1f4a15247e08aa31df2278276bcf9f191a031c7d289e10a923f045518ed71df33b6c81b4ed79f3e031c1228c8d0aaa15247e08aa307b2394c3e4840711ce0a8454f818d245936e610d8c8c96db0a7c5b641c5894e071228ac45f07b913d628784f50a2936b67848ef909e63b5a68acd151b7204bc0918daca04346844de4fff9e363c9c1828f3096db480c057866695d301747ff4a2b8ab615745b648939e960f6a432ca2b11262ba41378864912709b4135889294572124515827713e12b3e1d58ace960316742ab83bd877a0eec010406585360a544eb806510a921ae4358a47109a09dc4fb486b90d6228c1358b0090d709bc136886a8f7740843dd87ab04de1f8a3ddc26b04ee1eea810c7690eee09b43b6501785964702808d0bf159140262068417111d1b560e486d4838b17842f185e9097a0c6c0e284c8a00f15e47e047998f320a5c14f87d28f3325b414d8798a00b0b648f25001852a0a443d24fe98b322af2788c505096a13f276dc1a504892cd658b82db166928e651c82f71445342668487d09d07129c0ca84bc972f12cc25a8cc289eb0d0427a49e79ec2279c8d344839e3a3b6c2798f108903120c7418481172d38de1278e368907120c5cb477f85221dfa7f3cf9516793f8e3738fe19082064c0ca88cc9faf102c5d94fd3935210344cd4f7f89660cd427d4f778542238a7b7c245034a1a527b5c6391225309e613813287070a640c9838286db0b7c8658e5c86cf0db483683669ebf102c7c4921906313d4e7a784a71fad3d3e2538ff08c97103c1d584670c953d1625a818a9e17101c07e49638b2e16644b14e9b815205ea739c38f0a351c2e1c8870a81a3007400c80d09cb70bfc8254e13940209bc4394dcb808a19126d4c19f034e0082684cda90fc9021e0438d089b570eb46444da985461ef26d3cdbf0d0a157416b838b082a1444246812f1fa9369685d82732171368e4a58e728ccf199c11d4c43820a310a34fc11708950296052811c8bff158c34f43e7875615ac23383e70bfe485a688c3190c86178c34886cf1a2106ee233838b0375330e05b80c50041194e3298cc2824f117c09345cd8ac63d7a1bdc32f0b990aee1bd82ba98ab115c62a43498b360d226d0c50b207d367e0ee92969467117451946af8a0e1aba6cec42124a5366e2bd922e9b33070c83b4d978b063dda610c4511841365628086e49b270eb49254225844a062a29cc55d0a7123ee14c88fa83bf16540ef46e784561b9a09bc29f026d35de11091509adf0af416383da9adb11642514d6b808206ca0a0c03f057e0d641754009813a050400441db83b635bc187830b060e35b20edc1db1ad60c541888d769ad73c2c18b8d6a83b7076c7864d9188ae10a424d4d8f85be105c74d4d49818e05ea69cc5590dba3eec31385291fe1347e20d8f6f0d0a1a1c34886cb1a23372c7f84cf98d2215647f8852d1f5910e62438439070e0c849454cdb8b423d12661ccc3012d334e2b982f7094e06dc2644cc38a16446a649c9ff206932067dd85870a5a4002614c55d185131ce2ae8cf898ab10a41eb4c3793fe1d3a61ac45708523ecc051c0a301360f5a5e2c42b182d248608489209657142c7fe4a578ab6295a54ec3011e4d295e25390b693ff356425c49fd8aea3e6a4d5c2a10db925ee22b91de922306dc76141db83b63c8246bc59d075e44c433d48c1873e126a45fc3911e7920ee5e4810910311c264608709107609dc4bd46f18de222fc4fe827314ad22fe1328269161921e62d3902890eb3004604850f180d10062bd84008023004491847fd8542441a3dfc45d07a91e0610782910475185630a823e8d6b042491d4683806603e2329c503223519461e08f568c9f0634866463f876a30f231cc41508fe106c8a7840f1f3a244230cc1970d2218648ab84ba8c67105416d8e0a8c170b6c2884603812213422f3c2d124f117561568d388ba30b6c16c8b1a8b9f103c2338fb68b9317243c0828f0efd172614c82930f7d16de150829b11f914462ae8c7289af135c28888788a7b1ae417e451185ae21d2277c0430b7d135e16d88748983137c817449f8dba14b425c448985be47c21e7cf311e360c4c6c4409f813e396a1a5c41305ee440c7b0424388ae031c1eb855507620ecc1708242869314143384323842e4704897412d813a0462093c127025a10b42108bb2825b049c22e812d085a2d32098c6b9060104b6096812708a2115c2038131085a0e2c4ff8bca826310b45f1412da2ea049e0938451178a11745a3845717ba101c2108bad0716) (ReplayFast.packedGroup 6 0xa5c41a51978b322a2a005c00b15c21034568518382de42828b1c46717b1128e34a80fe814f115c2b180c102f210ac05385150946458c3238152a2eb0a6414d87889d03167c740515f91fe0a4c532515d852e2312533c9010526299a3a5c29f0e9530f661e8bf09b5709cc4d148e1889e16ba2e4c5c91b560a5415088e0835f007c00c81ae954f16645534255885605f412a51579e96155a419c80b126a019c59e46798cf220ca8a8c03f02a51f1614d87c4a29f158c2ce83af0aad452e452914584ea2712067c8810822220a05dc0cf017544c622e912f07ae0f541718cc2a25f11741d88f4b19860b941ee5111896215442578cc307ad36ae14d85c89b27364c6d55107a3fe0f5a874cd93083a36ae1758daa93cb0a6c4f240cb8182032a08ec3af21d1027604e811ca007400c57340bb81760082301c57d0c05088e11191d6a1d3158c2ce91310cd91d263a489a08f3f43a43cf497785360a7c4bb51038b2a2fc286bc465185d2a9e2ca8aa68ccf0e9c0578667078d100e10b8fa5080608fa85fcafd04e626fa85dcc5d043208fc0d081a90aca167c85cc09f016a444a85bc3b7222542be19a8110848710ac12150ad883a36aa845c2a123f935b61cc8d6ca0a30c84362503f82f21b8c828837d249d40ce8198073207d420e13690c2887b118421e507788b605e40a68fcd01f941ae1368bbc9a0f156c68341bb808a3d2a031c0c700c606ea626c0c7189941860638fa4a0970cac010503f88be31b41eb83b3220940ce22f8c6d07ae0f741d983b1206540de233848a8197032c050503385d600fc882502b81c603fa24ec5512325029e22f8bc5018210ac0bc849d014e053208cc119025a0e1462f438380ce0e0a584c16f05362c22814c18d21313d6e85483f09ea706346764eaf85be3abc7454ef9817e32d276bc50b0ce13ae616f8d8f1d5f14a42958df509713a2e88a8dbc8db702a4626443d80e61b6c0a8832108793a062b2837c9cc711849154e538a1601cc0f94e498c9e33b271bc29301a9037617182e501b938c689f81109bbf0ef4910802081bb0bac91a811501b9377612985569b7310846364d1f816a26ba688ce5d1ab242b2646c1a105c212cc5804c7588a6140c7fe4c6588a606d2628c5971eb530de17187be983303248ae4bb986123ae23aec4ab0eb92cee293852f18e92ac614a859918512a7e1688f7c952f033460c855507ad2a560e481c71d152a3e1a9809694f30e9c1f44a7786123a02353c1d50d4d29d616d84a7186d29ce23185ae940b114463249e18a1e145a473c595238d216e06691951ca520262ae90ae8f933abc718465993fa139a284c509188d1836126824b1c5d126e22b849a869b38dc75a40d58ab630b2031cc8d048a08741708edb048a06a464685551466239c06a8421085a10ac203818d00c61f2442d89e117a22cec5cf893310120e2c1a682d107b611445dc810918650d36033838b069a196430681e893c3018c76d80d5085a09140d48c8d0aaa28cc473885b0b3206348078b4c93bb16b427849d985b2278242dc293052a1e3a3e4c24503523b6c64685551466239c06a84210856018c2cc8fa50ab21f242b5856d232e289450288d50f620e2c16c8fdc8f9309140d48edb191a155451988e701aa101c0318599031a3eec3e48293052a1e0c16c87888f9316647dd8293052a48943c441bb837632342aa80c7048a1f2436083da8f9306ec06a80c7191a154c6dc82450b5a117422881af0032049c19b84f08d83011436043cd90ea3c220ddc0c7048a32342a7855301aa07b427e8563024e16ba06ac0c7048a32342aa83d9008a45bc1eb845d20fa15247e08db901aa0e6c1e68edb03750f361cd80450d8207340e58630837713b4154863081ab0114103902a80c732ac64685491f8208742aa80c7048a3e7c3e4806307b20f6c72990690842114408e81bb1db606a403e83cd155629ec3e78a91153623c416c838b08ce019c6ee8ddf000e03546da43cd818e09140dd8c8d00c61f247d28f9f031a1554063906907b2101c21083db08a2216c10e89d914e60f3417049d98716276242dca9714ea0e2c42d43cd8ad6161c36486750aa615541f38f4705e60c8416741bb991a1554063806307b611441ec8421080e41a43e485491f8209140c6820b1f4a3e7c53c83cd070e276455589e914f62a4454d855b05b215cc2cb83ab037612fc7a98ab50d1e2ac43398d9506423d1a4ecc85b152e3e2c547485b90b62774539856d10ad216e2b58f8b14ea215e16c9224879b3e7c6468555018e018c729821d07b6114408e90690f9215247e08245031a2a5406383d9080e41a47d28f9f10ae0f344f1826f10b5215e1c5885713b10f360638fa51f3e0f3454f82d910af09bc42b43cd879a276453b82f31a212a565558a7b0f9e0e2c16c8fdf1cc604a4707433b952a0cec7248d7a952b361478b83091e4529e67d2839b09da2a5453c8f17153e09bc42d82d910ad2a7e4ec82d913c529e61c5839114f12a565558a7b05b20e2c78b40638f923e7c0638c8d0a923f04122818d043a15546dc82d1008a018c0108a33152a2aac53d838b097e1a4435982050a362ae254ac7c91f3e031c1228db91f4a32342aa8549043a01140318edb004228cc8b782d1031a106c1e68a77883627644f192251a3e15ac232914b13b90f362b6826f244a))) (q (q (ReplayFast.packedGroup 6 0x1674227850882cb0594518496d962a0e3c5af482ba24e20ac0c988b682cf25c44b6816712dd1e4e14d82970f25298e5b88f4f163105ce1c8817294bf297c0ea88f6850f2bb41438a62952f43543cc4a6987222cb2533c2f717c9293e413818d1ca5290e14d82990f091f5e3eb915c8f530a6c14787a88efb0a6c14c877c827f04fc8764a33948a2904521875d144928ae18082c707a927e62aa920c926347dc86e49218432347a48cc4171d7123b62ce8c6487cf10441f34619853a186246bc4111f152016149923a8dab117c54b402980521b523fac55914551fb61d88a328fd71664490449f8ab6127a2e7c5970b9d14960248fca85f3149417c43238aca0c8a3e6c56311ad01de28280768f87104c93c47b18abe44023c4c9f9149d1d762b7875c827f04fc6cf424384861f7c03187b1042e30943518fa51f72312c851818d01521f0c3c6878919da1a5c2fe8df920fd1ec612187df00c61ec43f590bb0f9a32ac8d682930832106c48947eb8f621f7c03189ea8f631ec43f590cd039a33646cd89ae8fd71f7c3d890bb0486018c3f547b18fbe33644d7801d00c6160c3d880bf219a32ac21881cb20551ec63ef824300c61ec43f5c7cd0f1a1f0c53087888f9b08043ef47b1a3d60ddc62e87b1031a02a42c386c90cbe1fac41387cc8fd71fac5338df90542247a3e6c65f0fda1fd41508fed12311f0e3e182951eed1f0e3e182930f091ec62b5856d11aa0a843d8478d8f1a0a8414987cc8f1b23b414a878c8feb24c415088048fbf090c3ef84070fea29a42e48c910aaa305c20c88e294d3090c3ef87f521763e7c5de8299198d1fd60d2927d23d648a420c8ca68f8b42043e287f48fbf090c3ef8a690b921f547dc90cd22be233c0c6920094d31f7c1218219192224223efc243034a49f48f592290fbe329c5328a61a49a14ac89548e391c623dc1498a5e91c70a6414788e291a31eac15088d08b6f16dc3ec47d791f20a843eb48238952208a481c9d7052a1eaa47ac7d9052a298a3fad08114c11fb63f68df90fe9208e1d38cfd10451f563ea8903052629a23eac299051e23b23e9c8f705421f523c1c7830fa60a8447a478385320a6c3c14909a52e1f941508908970f0b5c0fc9067170d29763e08e8b194d1f063e08a5d052a1f4a3efd24b14d20a543ef524b85360a3c3e647c185360a3c3e0424383ea090a835cfbb20d610642098a12a3470b6458c514d9de6359c1848eeaa22f45347dd508785b6280a538c2db05b229c2828c06f008d179e20985e682cb059442d48a1831a209a121c243104315f415b4243914242444108ab70486018c4f58fba90433e7c1bb818d104227ae2099268848742444f58413083245341218b5693d72adc7dd48a1a10e492c6558dbb2176177482891a305b629544f588df222e2282925c41920a336ec510826d19562b72450c1d5146a414445051a38ada161c36491a304da2c2a8d1c6911fee4132843d0bb156e421c55b90f11f7614ac2b6916d144244ac52450878842018c063824518b206341688f7d210e292420d91a2a46b031c8ca907ca29b45347a1521786ca1b8a05dc0bb05c20912906c21b01760cac8a951619dbe19947654dbf9b7e28628aecdbf15992b3e5678acc935f454c4d74821a45a440c7dd481d903a0a7414b8820918b45748b088c4a3ef025c6cf51bf934a0a5c5735059a3ee483221ec2d10879393e4cb829715b123a6060845f02991e263c487cb054223a23c4c293052a1e223f5c91505421faa532ce4f0f960a6c532496792ce41644be4967851e0a5c4b3519f812e23ba8bac09722bd393e14782950fb537ce5be8a8b15ba3d2448e49afa462006c4d74dbb818e345a0f5c1eb00f1347e68f8c5c99b306a466c48b597620eac5e44795a03a3d2a3bdc8b50ef60a4c3ca4daf82fa040a533c7eb1bf21fca3eeca19081a28923d0c7a1053e0a5c3ee479f92ee1e7a355cd0d1bf22e322dac6ab0b6923ae5338299051e23aa42acdf31b5e36ec727484390aa210a8afd23522bd447e88f8a809b9f14ac2b68569238a373c505511f94322da448a8f4915a5373e88f8a4091ff15a4939476da2ea23fc3ed4765a4961db414c876493f327e41348dce93f327e4139895699630a7c14e8764990f2b941368a2687fb0ed464384450dbe42a41fe4c19990a09024b2d19f1961032606481a903423062064c23f048a03248a948c3a42e259414988c29833454c60c8240919f46fc14c828f119d46fe4eb829311a1367e9468d9f237e22da94bc29b252d2e2e5c58e12a52f0a643c8485584de09b442a52898a6612f245ac2a1052a22d2939c56b0ada289a482c01d24610a1e10881d502120a1a35ec50b0d7923264828299052e2322482c905053a25f241dc83b15751a0e22f8fa1018205dc0a98683029929ae8a980bb048123fe15088fe91df29ac147829911dd29ae482829314d5420e8418a3ca4a714bc1e2524b85420a6c410524393e209cc4a74667853e199a920c44f0d3d48ee150829d0f2948d6147829911d148be2b28c91017e43342a7903ea1db47dc8764b3985ae2ce2915c41915a5488613490eca42f0a4414e88e8a3ff41d426851f3807a01040a951df8b2a2fea8ebc59518090676025819ca39f039c7a851c78b2a22aa804c5691279033e80480cea383330c83e51a78ef20a6c43951a190d2) (ReplayFast.packedGroup 6 0x1eac14f82d921c10a1e4fa891913de3e844f8919908220a1a0c1c6c90d96059e348849e802709b40098b0a825712e429983c8802709b400940659a1a419c054843c80272c0c2d3801300ca03f40958adc827f1b4c60c412b8ada493207ec45d1a9103ee21083ad0f7d01961368013027e03f403280811b7616542ac89090b62178456e812b15950206212817908b602fc371814d006603ec0408fcd249e317a040c4250d8a11cc04084a08257171458140fd84da03f2032c26d069601940c185950ada160c2ac85b91f5a1b742d8826f0d66189c2f5812b0fbe080c8fc85b704162c0c25490e11eae0f0455f84f515a904ae43588630b8a218207ec2691301019616e8651030604fc009856d00ca03f42c3826f07f903f62b686c90d2204ac0b380fd249a2b0a1fec419098d04ae3488167249a1a440b385590fb648ac0958aee81fb1b2434885b70d9e17a43528425089e1b1423983b5064242a41fe8dc91fa247ac07e85c515f9019616e8651030604fc2c18a31040609bc3dd886b098e2184433806507523174054848885bb19440c187990de215b416e4651869649f470945b795b22bfc2e28ac68697160c6d181830ada488416ec5831b820a1e16c91428307060c09f8013215a0b446dd90e12441060e09f80131f4236ec383413f84da04fc2c190c303060b74009813f0696106c3ec88fd0b2a160c2ac85a508ea184c0638f9f1b720a1a1a5c26d0b9243742db84171f3e1f4a16ec26d027e004c7d090c0830709b40c182dd002604fc2c190c3080e160c0638edb18b20b44870886a83070b740c1813f04da0d2c13784c7082e23d48f58868898f329c8f588628697160c0638edb0f763e7c03242dd827e160c20d8474830709b409f818324fa0b7420b826f10d10b7693e80131f4209bc431418380263e8409f858308ea105c7f2413f84da16542b68183027e0b747dd91750ed90b762b682dd0b721e0c2e485b7104e24640c687d3018e317a16ec56d05b904fe2b685b90696004c0c18583027e29948f5886a8257197c0958d0c827f15b42c386c9104e063409f837714b904fe210813e869716542b68fbb030602fc2b68aed05bb161c36486911c91060e0c1856d0b0611d49108fe51b1e252a0c1c56d0b72004c7d0856d0b0e1b243488182802709b400942d382f23be209fc559018e496c09f4133940a02a48ee8c43026507c61688a0481fb2b6456a84c710c5004e07e85950ada160c00982d303e22b8c4358ad3074e10343ef8afd11ce3eec10591f90ed907c613782d3002603f42b685830ab207c41a582dd0b521b242c3840d10ca23e457387df03be321a16ec4a904de15b416e434b895216542c18559069616a43648587081a21948f591f90f8a082c32890e08b53165434886af19da0e9c0c6915d06ee1f121a5c4a905bb2b3456c88630fbe2b54287834a83e30b4c00981f101fa15b416e85a90eaa12a42ca86910fae1c4467645a985a615b43aa856d03e2004c16985a905bb156451882dd0d5e1d563648bbd0b0d1abe25485950d221afc676820b18f904ae33a8ac3214e04ac8e645a989521a4435284b919da0b440c683770b52297c3aa86ae8e2306342b6870d8ab20e9c92d86be8b53197c348882302cd0b7646e8ace85a7004c91a81f0842b115c063919507ad004e2b68583002648849268fe48027488413487110e2625c407e879704de07c422b842b0b2a15b42c1855908261f0c413858705a20b6416e82d30d921b1c1ea8da30d2244bc2d48181042a422c00945a98b2a12a425c90ef0b511bc64bb87da83e303f42b681f104de22847a185950b0e1b2434888b70de2445c3b68ff70fa51bc67a185870d921a44386865f0b2a1bc488b48b78b0621ac7fb8862914307c47a180fd0ada3e7c2ca85590b0e1b243cf85c91f591e7e06385831db648a4450886a8e1b2b8c7fb8acc8de33b6c8f580a91bf2329a0f8c0fd0ada160c7a1826908ea1e5c91085870d9e16ec2c181f10e061bc20f8c5870d921a442c185950ab243547fb908b23da368c7f288b712c211748494183952e1e7a09fc4a90b2a1a4435f8ff5074a3ef2096c12d051903f62ca856d0ab204fc0bc845b0306159405f8241219a31740a9814d23e615542a7820b0aa6454c81f8cbd178a03f407c84070bf23dbc03c87df0e1a07c446e90a5249a1b246598afc83e30cbc18182cf03e24122386ca5f0e1a279c56a418384d204fc2b689712442104c2c1924d1fca030421581830a29208e1df8ff71d710fe67fd851482cf347c569413f8ada04fc005826f1046161c36486910cbe059c4b783f882cf15b409f826f02ce208e2ca85830ab22b44570847510d20e9c05f8241048a1f7c105818d15ea2bcc2558f9687f316542b6858307f23f945698f530489059e2b6813f0016161c364869102ce331c5768ced149e0634866893082cf15b409f800b0b0e1b240b38c6515c5059e2c1813f04de238c2b6800b0b0e1b2432f86c704d216542ac8c9901522bb4411816691c73f9443180bf18ba3b6c4714eb995a62b8c0fc8ac29a3f435455f4cc78cbe25be05480bf04d225bc64c897098cb2b0488a8acc827f3d0c2b6813f0b73161c36485950b7127e64fc8240962b119c21c413f8ada161c36486910182160c576882702ca063409f8e5321aa368a576c58322ea488476d886a9463)) (q (ReplayFast.packedGroup 6 0x392c36985c70b96199413c44cb89ea1e342658c06899b0704155822b048e09e42e585c720261b4a236c243051611b2263c6cb0de1090e655800d099a09141bb828b098e185427a824317de204c5d58b7b156a0b6c1d38599052a33da263c28b098e10c2266c1cd0019132e8b68fba88eb47d407f400d801a11d42768005020240c408144758cb21642006c00d0b51092612482ec801b1e5c0c6828b001a2eac5bd848917dd0036006828b085e11b67ba846d0a920904054847518090036276800d22ee3ea2006c00d0a9e1a92006c4ed09ce10bc3d684cb099a0e8c120821d0aaa10bc2b282b3022e0032266c565047a13323d6c57522ee09043d5c55309b11ea675d83091d810a2e145879f8552091406181fb00b11e661278e4a8ccb093c765400582fa10c45a78d8905562abc7818edf027e39ac76581c700090a2e65587990516090c2c182ab04562d3c6c48edf1d96071c332824b1e051e6614587978b0632ac21842438b06138c12184ec8f27392c765824f22c11b4e6c480871bd10a2e29e86d3056605f45a78431155e3c0c76f813f1cd644641458a91225a2aaa3bec3a31e6114f60fd853c8eab246c2dc89328e2340ec122453d8da613b2266c4cd0a791b4e36986a68e1b071c761830d1d8d1bf60e38ece8d5f0aa435746f18de23542369c6d3048a45dc30a46d38da615d47cd856519560acc8bb8fa9048204fc2aa854f0aa60e8c006d0130aea13641968dcb001a0da41f884630b5e07b428646f19a9a0c146a746d383f6139a365c6cb06260c3475b46cb97723afa012c027004a001a35fc3130612391235dc043008a0912357c61501ea091221ec43d07e11a9e2c8846d0a921a968bb82408ca335fc6ae84f31b1916a68bb824485df0e442d442398472414a153c30d1e690a9617782a5060a0a9a1e8c3d10be70b8c4fc422d845a2f822f5c553059d179e2eb865c83ab2a040ea89148b730b6c8658ff68b6f075448d422d845a2f222d4c6bb0a3516164898b5f0d4e29fa27ad0b10dfa2d82263d08f085e3e7405481cd047e1a8c105847523ae294c5d48bf717da2de42b984a70ab60b6c1d3926c88eb11d45c98b6117aa29d45e6448985b6479c3a744758722146c359865f08ea32645be447596a63fbc5cd443d99760b3a20bc55d0b62178416d83fd897214cc67b43c1a196410a1a0c38d06810db659b8b9b14ce0e3416b8f5e8697129c1b6434185ae0bdc7af42dd97fe495c5a142d3843e0dec8994261997e41d48b941e38ad215ac572414f85f23eea04bc56b08223eea040c341068a3792009d0c7002629240a780130ab202044378a208103025c13085a7029e004c04081e308ea0ff45004081812e004c04085b907fa0b4c4f6852b0b0a443a040c08108e90b4e92685b884c3169c0a785950026160c2ac843d04c228944358a190fba0e9c3ef858714821b2425586bf0e1a082c0d28c9108ea36fa130c2610b4e10f40a7859520d610f404b80130ab2078c23a84c707fa27c42d4840d1b7909862d3843d029e1654009826113ee1f747dd829907fa2362130c0130b4e10f40a780970b2a41ac13084750942131c1fe8c5d13e227b405483a7091109860bc845b017e43340a6818d197a3c2c41341e385a613dc467414f812e48d40a78013012e078c16e85950ab243847d682d10d9242b4921856b212d078e2158fa10182490c2f38514812f169c00985950ab216dc0f180971f5a1b74364862706963fdc2d385b7002616540f180970ab23eb4364858313de09dc27a8a3d0b0d078e2db85a703c6004c2ca85590bd617cc13089f5146e09dc25490e10ca2212c36b83c10b0a33f48fc42618026078c2d385b70bd617cc2c184170ca227dc435834b1db649f48f591f90d9202a406187b513c617b4130915306f628ba328c59521323eec0c6852b048a02a461445f38b2a15644f78a1704ee211c2d98edb24fa47ac8fc85f30152030c3d789db04c2454c1bd8a148bd716e41fe89f5082e17aa1fec58305360a3c13b83fd094247ac3dd43fd817e49f41fe45eb94c227da2dcc9ef053609dc3d7927d108d16de2d381e3002616542ac80fd087a3d042c3879f0d923eb404bc09708e913d600988470fbe4712263c9ef05361eba21ec56b0b0621943ef88fe85bb1e4c4a4829f0f550a1e6e78fba83c70b742ac85950026078c21e86dd0d96131c143834b8026160c435834b0fbe3d84520428785ba004c263828704ee16540f1843d0b0642640c68245015228f40098fbb1b9e0be43ef8846898f15642ca801305ba078c21e86dd0d9616cc2f98583018e3e7c26384f50b6e1ed451b8a0910d623644f187df11f629040848f6122ca28ba2dbd099031a48a227ac5950ab216c42f089ed21aa27da263c0c71db648a4814886a887b10f47cf84a18f52240a23ac77d11a110f6143829b0f661eb43da89190f5d0a1e4fa89ed13ee24644f741e385ba004c2ca8559017e0a1c21e85b1023609dc8668c5d031a42644f1884d1db6078c46c443d80260a1c16e80bf051e025c93e827707fb31744214097812e233a1a5d10b14310a1e4f6828713ed0b762ca80130ab20b741a587930b6217841fe434b8696160c23a894b029e24647f2434b85ba004c2ca85591f420d2c36e86cb04e6253c8d2909687fb252c86a814e86970a5c4af42dd802627b44fb8949050e) (ReplayFast.packedGroup 6 0x432463f839c833b03d420380c3016a02a400285c900261a4c864878d18fe46d43cb839c805f39dc7498dd51da6358c014802f03c206721a5c083048a02a405a80c3047e154c10d80f50fae00148c88407041617243fa834b0f1a301c5fa875510de1f6a1a5c431048a03cc07a8407047e086c06180a905ce0e6c3d483ef06960bec918434b8736138c73d834a8faf0014009878d073600140098431080e172417383fb0f2e1ea41f789af1bbe0b144ee479787e61f5c05d43fba36e0fea3c6c7110d410fee2ac8fad0d9202ec2c382f916dd02ee69c8417163d020e00280c7245209040d081a90aaa152410e87971f82464405d87ed010643ac052887708421e348b7847907f521de02684771cc238346ec81291035020e3f684510d82020c34f4797818e090410e855524520684002801310f61e5c20384210b9221da3cbc2410aa615541eb878d0b5a1e5c278487b8d8202ea43bd091236e3eea3c1c76d0f063abc3e9ca430fa52196679886490d714b429984a718522dda433c2a105321f8a432cb3b16dd218e59d814e8fbf0c1477544f39dee3b542798f048fb72dec1418a888f833abc3e047d7967649fa0dac59b03691f162ce88e08547129c25c8f4f05b629c450182a3157d1ece0f082b48f571f6c6b2479f85b219923bac55b20290e761ce87a88d83007422883350d3d1aee6b283091de11abe6768c9d17f11a9e8948c288ca3143453946458b2e166454d458d97662f8c5c184090b1916fe19a92408b7346dc2888b828b1b301c5a68b831caa2fd2042c1cd03960212198c3310d4113ee25984fa8b0b143c5f5434b96ca2cc45e8834b17ad13be23d844689d72dac6868bb68907166455643b79782119c5d343819e7601365f18bcb08ce2eca002c79f009a30fc1c08205000a3e741c0804d000a05dc03180bf0f6649f407c8cb509da0fd435743b5876e402c2ab8369096614321c0c1ff009a32441c081fb074608f43608553076a1f7c0028f9d24c2001220ecb3916d50ee65af82d716590ed619d84ed212a139a1c0d0cd00990ad616c82db12150a9e5b482d7166d05560aa892b17aa38dc55042a585b20b6c589415582aa16e42c24249883a42b415e8d92809b32ac0ff80051f3a0134153804d0a9e090411f80410b3a166c4d78249057e3e141d182a4854f13b4042424987020ad2026c0051f3a218c0ff82a70d4e00141d1804d048a09048098553043a1aec1b482c518fe0b84930404d8d4e018c15383a3009a31fc1249013008219141b4424983f613ac63f8377047e10fc2a986bb07461f1435088671156429424186510d921b3c1898c770ee9013615380630d4e00142b2857b05f60e8c27788432026010411e824903460ee42df804c849308f40209013074615941c2824920ea444c1b483b519823e12277c2a7000a15ec03185650b1a08fc27781a10352073416487d68b1b001415382fb19b2454a153c1ff0f5607ec27582a70b1a0114432458d854e018c3d581fb09d61634176886490d310649374867915a222c44e88a310ea302a2c6c1f7035d0a9e3d581fb0d4e0014122823f0aaa1524061882322a61194275843f074641bc1538875115e22ac8d9858d02a90a9e79482a71b1921961d1833a8f5700143d58241047e0104432801b0fb91eae002857b0f5521962b2823d2171218e62d80048d4f1a9c7ce80048d4f07ec35342c98aca0fb416492309047208c2024843847e030c8a946d585ce0cea353c84303fe018c36a86a703ee1f7a353c2e70d4d1b56275843f0da9210e0ff80050af6210c120855310c313b4268485d9e7e2d241c58bde9087018c0ff839b09da0b9c36a843f008208f405a8843000a07fc1cd85650d0241d41f6484389da0cea36ac39b05ce135c36a8f16904703a41fd47df835e0bfa3eec57b20ea136235dc6bb22dd07a6150806703d11f6e77d83131dcd1f6602282488d0318c434087d6847308e48ed47a98fb21ea418483131ddd1f667728d5f061a3b8a1dcc59b095a0ee485b80208d4f13a435345cd8b3612b42e647d7879e1f163e28315062236123e2cd73062e3c5a36ac6d507160e4443d46d591360e3443b45f3819a17ca0ddc7ad05ce19fc06686d503760f5a3d9c0bf24c51eb622f846105cd001667f800485fb0bf48ed47758eea15648f6885c8f5335841828d62800b018c00247978d760afc5354793849e1afe4d986bf20b634b23c6d19507b11c4619889ae82eb353c1838d4c800b07ec2368004801b3cfc5a48b7f1f2a2f7a002c00d000a05d411f8245043a030c3784475866a118a0bac175056649c423a8041016a1bc628086a482eb1404159817501e63e6c2a284fc82eb1404120855309f9012e02581748d97070c6aa46af85ce1a9e1cd833a8ccb421c50440058566199435380048d4b094c27e466585660034276866501e61962332c2410aa613ec92f84e68b533514750830d1d39010e02182ec88eb3e9423a453d8a7a35441858d4e8a7b0c3c18b8ebe899b1ea46a944cb8996093c1258e328997327c758428b9aa63b041868ec4801b07fc0064243849e2822006ccab001a1abc14582ab045613d4218853d08da0704121824501ce1e4a236c2a90e21090e154800d9956090c00681d3051613d42368431001a090c0d28d13099a132c0d28cd903820aac1158219051a31743b0809b201a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf241d48bca86db288400282a5a09a2e0a142d191083249fa108c2e70b920fec8c887d71dcd04fe25680a5800a020c217842b080e1724052818d017616642938fe914e2489205dc0bb0fae3df2052c005010610bc21584070b923364122823f015202d42aa834b07f61f5c2dc4083800a172404180a504222adc09f828509c237f48728507207a101c2a185490aea19c4120823f08a602a40c682a507e6075436e85a50cc2184c88f8c291a1a426a152c5c9156e156c36e862705490a1604180a5042210f40418005014a08441b684ff07ea172455b855b0b4a184c36e86610c4e0914054828509030b6c095436d81060294108836d087b2fcc00283f3211e2adc2e48bd3072210f40eac55d197207545b4443d8a3210762c28bf087eb06342e483ef956e156c36e8627193a2ddc7fb8bfa86db084400285c9156e156c2d286130106101c20b82859be6288209fc0a50422020c55b80050b920b9c09f818d050a37f427f839b050e0db45f983ef17a616943098fe7223d0db62ad86dd0c4e1dd464e84a9101a2f545318da7167d0a1600280a506da0fcc14290e50a92090407a857509c2109c04182e7060645321b6c0a5050a101c09f8211010600142e48ab721ca15d42ad86dd0c4e152412080a9031a0a9664e886b0dd22dda142c0a5084e101c108813f21d606340418ab7000a17241cd82a5050a0fd45f983ef0b4a184c88f8beb06da143c4198dda87eb172415143ef8aba25b466843b9956e1b742d286610c26447c5c38b3c85472adc15142a5956e0fcc151c77509523df420b91a2827f029404182e704222adc00285c9048a08fc061820b0a9201f4872839b027e13fc14382a317e62f4c1c88e931df6375476981e10c710a8e1cd8ab70ab60a8c15283b90dba16c47b586270b76298c5c0828302e62a0a1dcc2a3082a0a9655b855b0b6617ec36e862717c20a941f78dd320863b948708343167d0a8e74a8dd71daa1ecc773413f814a08fc2a490e5073600142a7824501060b9c1088ab70b92159421380f5050a04fc14386510f52154c2aa832d087a0c02143c3f3252a49741514285a11e0292108c211047b0a1c122823f0186154c3c64211850a029411e8f9d09fe084404182e7003212cc03e830304360fd420e818d014a37f41cd84ff01060b9c002847709d6076c0e7844d0a9209047838eeb01e212041dc44eb8b9211d62ad86dd0c4e3df464e907887eb029411e861487df40141529043165d08f611e828587de06840d49230847b0294213821101060b9c2b2828507ea423c181823c883b0cd41dd82ce847b0e6c11e43f5800a084400c807d043602942b28083050a12cc00e8427080e1724122823f015215541a583f5083a15745b7441d8dba198475c84eb10161c2c5e943f5800a006403e821b0b92423c435855b0dba189c20b8ff1163d084604180a5000a17241f9855b042213fc94a82a30d2e17842fe85b10b3214bc93f911d15490fbe421824484230294213808304210a16259869308ea0d4a108c00507e6423c94a82a30d2e17f493f874f226d07665bd8b451d0a2eaa0cecaab148e2fbc10883ee820f12cc00e8335077a0a12052c107031a001404185c9033a02940ec43ed86f648c20eccfe90fea301c36e8bf50c4e1c145c140a5814a041c0d481a103b2067400291910106029408381a903420fb20cec0a5020e06a40d08005002606740ecc71103b21a4a0cec0a5000a004c8648107035206840c680830b9206741f6c1d905ce43242cd81a90aca1a4c63f89af066a118c28f823d85521ea210dc59918821f4453e806711e506768d983f3216a33ca052c005020e06342e480a5033a301c84c8bf4833b00140529191020e020c14382e7073606740068efb1dca1f5c933419d8106041c0d081a9014a0a1c0ec839b05ce10c42cd8005232215941f68107000a464411e82a9043502960028107031a020c2e48013033a0a1c05283f5216a335a1fac39b05ce420c7738efb017610741c883b8850f06a40d087110d4207662599230814b020c2188407000a1724083818d00260674173839b014a07642568cdd050d029600280130b36159405283ed84820fb407a87a8814b041c87584070106001400981a90b92155410e823d069646dc05280bb043603dc675880a843700143d483f502fe03e20cec3f3216a48b2083c19d047e086c2a985490416155412280c3016a02a400280830b921d543fa879723223fa4083839d180e0fbc85a860a820f00148c880c3016a1a4c3c6834b1f0e46d45fa87d71dc63b9c1878b4f020e357a3ebc2d905b62c723cbc0050b92004c864834b236646dc8418fba8eab067411f85530416155412280c3016a02a404187551fd200148c885c90fea1e5c1ce86dd0c4e301c7fb8bf48f2f00143fa8fe9232217243c682e707362fd40068fad1dca1acc28d85d08eab00142e480130f1a0d2c84183fa86970a1419a89ae850b277434f419d880e08fc10d85530416091406180a9000a020c2e4834b0fea06748c88fe9050a1e34603839d0c160fbe555828312650e763ed891a850b020c0028245047e15542a9821b08620d2c0ce8fe923221fd407a820b0152172417385a50c261d543cb8285020a0e741f78f5a850b0a1455187cf184e29b23cbc23f04360014122855301ea020c1a5819d23220b9c8ce87558d26) (ReplayFast.packedGroup 6 0xa1a19dc33b06d300240e790cc86770afc04f839b09660b2c004885b000a3e743d483f324fe44dc53a92948597137c57b409f857e0b2c004833b10b60e6c27186d5043610c407a8c9124fa152404f433b857e12cc0ddc85b067606ec267433b90b649d40ddc5490af608fc21881ba858f0b1406442a58b62144467b85e10785090e16d8eea83ab058c87241bb873606ec03e414b9fd23df45fa40338066462a04fc03301ee03bc0a590710809020e2ad81d480fb076c0e7821a8013001466c8083043247ac4908377003a01f404f8009057a0b1c121845900ea44241b486c5088a124c24782a90ec1090e04182190b3e159449080090d720b1c04f807d003a442419d845307ee11120dad26524cd002604f807d0106248400e821900123a0412181b520de0ddc15281cd0b210d2e5c0875f16f90a960028013124208642cf8565054a160427188750c823ca479c83071e390a961bb81cd09a506d603e800908b2027c0418921000a007410c91090776111462e80a91f3e47ac66c8565080e10bc24781b500263e0c03a836905a20a92004c09f00fa020c49080090677007410c910908a60eec23d844486630edc5ec42c9a45a2dba004c08319b23174490809f00fa02a47cf91eb000a00242a2857723a60b4419890b500263e0c152cb831212144204fc07d0106248400e8219065e4422004cc5d003e027c10c859f0aca1904411828d001216bc03a850707460ed2040c59716b901f603e8081010608642b28921058a47ac0fe801d22121f1427d850c84af21947dd42438d8a442210ac29b0f1d02060fe80831f3e0b9c03e8c5d19b20204490801d003e47ac10c8565042a0e7c10dcfff04ae3c5c1858f0e842b167c07a833b092a4174247850d1bbe44220ecc597146901f60fe807c8103020c0e6837680fb020c8f58cd900fa0ddc0c6892118ba3e7c10c859f0aca0764040821b04860e6c17386d501ea039c2268577042a0e6c7ff84150816095c5908b63071a3c5a10ac39b05ce3ffc12b8ebd1c86093c10a425786220c1c791421b800a47ac1bb89210432167c2b281cf0436090e35c85770605086e1cd8f9f05ce076c7cf82e718ba02a41bb818d080e1624074821b04860dc433185e1097e1db428888331889090e1cd82e7042a1e4c263421591a6085450e421b87360b9c10d84c70d7e0b6c16b824284370e6c17384c70d7e093c50182d9143102061cd80831242007c10c81d91f3e47ac66c807d18ba167c10d82e704ae1a0407390b505ce3ffc7988f1b1d9631fc04087990cc9095e07a843105920cea10dc1d909c508565018a19142e1ebc033838f1fbd07660418f9f18ba248410c859f0aca076426f857509fe0b9c1cd86b9042303d419d41d9810642ec1bb8f9f05ce0e6c2188b4f039a0aa41e7419d81ea074a09fc6cd020101a66af8dd30c4201a2083cd691dda0c4c77f40d983a2076a041c1f5010502ee27188751e39029627183cc813b10c45a78477009a3c02041c083013a02942178dfc814b027404180050aca02941be8399047a141c2ce800f00261c7c8c8880304ad02960028cd9010648d405282e700fa1fd42e480d900262adc05d91910fae374c09f87d70b9208fc748820b073a3b440f0886f127d0366041809d0aca0d4c052800501b248d422785c9236e2fd45b78419233503660028083013a15941a980a519b201f491a844f0fea17248db86dd0c4e036417381070fae410c6e98b411276019c4074107a36e466c20c82a5144103668db8286814b001404192350fea027486480bb09ba0b9c05240bb802646440ce40a5800a004c8c88083246a1f5c775409d8106027411e9235000a029405d8423085e18540c685c907de0fcc0ea8ab70b921b742d2862d0c2628cc5818bf1155a3d2449a40bb956e001400985c90fea21d435b8c08814b020c06c8005013a02940098083246a1fd48c8819d246a1fd455b85c90dba19843138013232202ec0c69099180d02ee3fa8245047e02a410584810739029666c8711095a1a8204ec083246a001466c809d07e6029421786150b2206840e782e70176335460d8315199102ee08385650f8a02ec2864107800a01f41f9821b0b9216943098a4910162ab435a8bba81b310bc27f40a5813a00142ee8bf4813b020c91a80050b920294083809d156e036430a813f831a04ae2ad86dd21323df431382db14c5036655b80130ab61b743138c07170617145a640bb935e0ef400e85be813b041c0528cd9010600142e4809d0c2a3e6c0c685470a9209044d780b50b7e46dc23a409d810648d41738107014a336403e80050b92138c04e818d01760a1410d8eeb0eea0fec16d84a715a90276002810709c6020c91a82e7014a336403e85c9048a08fc05485530696074c8db809d042203c40738287073e3bac18880d8820f02940419235000a172408384ff0ab6004c7c186dd0cc2189c8c887d71ca2156c122823f0152082c095839c814b020c91a8005080e1094217813f014a336425989ae827f17240098f830fae43840ec4107810604fc10a84ff19b20fd40d0836d020e26ba1fdcf7d07f61e7a1a5c555043a0d2a05dc0bb0b3229c4674436d831a00142e491b7199e0db21fdcf7d04da1f5a1fac005027e13fc04182150ab612b42e48cd9048a08fc05480b50aaa0d2c8db86dd0cc208441b6841905b6)) (q (ReplayFast.packedGroup 6 0x48445b2414b95122a4464c8aa280fb01f408acfb9001102ee1c68a6880fb002462d8009029631740548377031a069416082a3017601f487a858c80fb0a8c05d814b06ee0864160828d18ba0ad408a82e1001202a40c6859f034a15942c685790d5a1ae412e839b00f902ee0fe81a505820a8c004836b05ce438c05d42c18546052c1bb81a9056a086462e8565124202d419a8c8d05ce0c0c18242b582960a9e10c812d18b90a8e7cf814b8012052c14381e0829706940048c2505063fa400285c9037606340a542878af2085c12f80e91f65052e3fa85b1029617847df8c9d17e90a162ad86568507031c0f04257983e33941868ce084872e945ba840917ad001e6da8df7000d085614d828f0f9d032625380c8834b06946128008841701dc01d837e80eb326c650830d182901a622c807500d106960049061034a002410b8c4b13d507ae56282df15a907867d2800883ab16642978a7d01922a2a0d2c00920c206920ddc6a3001106960048fb9034a0ddc0028c5d01520634484825705f20b220d2c009042e34f40d291b7000a17240048fbb18b6365a0d2c0050b92002462d8d970b0e1b242ac8fad037616645568a8b034a3a2c53e41bb8ab21a447d6852d0b32165455384bb150a063436d8b3a834b161c1998cf30306063416881e700ea00ec19e86a0833729bc14a87e482cb165c5e5414990ce0524483415598fe308417f8ccd060505264338214820f34ec73e831314ed033622b8c89220e1922064c2df1b62397205cc4b1031502961878f671e51027e65387c114c9020e1eb8547227101a61cc8f731d1a0d9a006c069001a1aea034cee31abe0c3c773402f810601a2006c315060e3582004c009001a48bc01782191922002204ece21049e39b2017c00901920274017800d0012159404f8423014a0eec3e2830301723b6c120850d0a920cbc7cd909f0596124490b40b9817e0022052c09f001a002405f842f20ed027e017809d000a004c8c880a4813b003400480c9003202fc8668179047a07ac37140839da23a440f08dd2805f0034017800908b602fc8668179029a32f40e580f8805f00242b2802f0b3e08641bb8c5d019206a405c90b6805f0024648857b001a00242aa802f0d8a11cc06482c5189100be05f842520ed003600491e10019003e9038be0801b0024064800d04060014004800d03aa003c041801323222adc04f82d1057a0b04017809d0f5a03341eb83d10291027e002801310b607548c88bf504862e0a007c00d000a002427084dd24fa020c0098ab7013e003c16885f3013b1fd45fa8c01208605147bd400f801a027c283800908c249f400280830026003c27084dd0aca216c5fa810717060b6c665868b25160b14771809d09863ab2083ceed1db20b6c083409f8012003493e80050106004c00784e1013e0b9c3d680cd029309048d7820b020a2fd455e81650d1e407c0a2d181128d027e009885b17ea1f5c8b38ed0813b23ac8708bf88107006400e86f0801f001427084dd23224a541f980130a0212cc27882bf10b60a1493f8a3b1ec100360028009001a41bc007809d013e051416880831e1205240cd4145801a002404f800f028a05520cdc41d17e50556002906f002602948738c90828b002442d800d20de027404f800f000a0fcc2ad927f252a2adc16d8f1d208605147bd4149956e05143278f7c820f2dec2db8a88813f00240e690cc813b0694729408387e6156c94a8ab72526410c2f080830ab616c40ef87d481072adc8cf85b0801f003c6cd800d001200148378013211e464401782bd10b62d3c2188f02805f066c648400f801a0024002906f0026137c8c8800f058e0af417d885b169e10c45fa84f31dce0b6c5bd400f800a0024006906f0026137c8c8802f0be60afc007904906ba30240418b4f086213cc77d839117b5020e00c801d0fb900be26f84af0032007c42d802f23a60b3c1de809c805f137c00c801d065e1f7404e400d801a027c15e802f0012216c1638083020e3bac7848dad054e0b6c1a54107800a49f41434083813e002416384fa801b027c15e800910b60b1c00282fb073613ec009908f169e10c4006402f801249f4004809f058e0af442d81bb09f600bc002800909c6216c1438083156e0e6c30a818d039e041c2d2812b0c262f4c88f84150f55041e0a28106805f002404f82c7057a216c0dd800509f6138c286839b001e0bcc2b281c1080e162465d86b90b5e40b41058287010600bc0c681cf020e3e740a282a30771051647787d50a1e23aa017c85b01062adc1158245015205140a4815522be2fcc5e985b10722178c01780510639055655b82831dca3ba40aa84851ce90a0e16d8a7105b20ad41418b18850f2adc14341bb857a001417d84df07362d3c21884fb002600368c8800d1df5027e004809f0376003c19d856505990cee0dd800905963242182c5470a8a0b3a166c7ad05ce033476d89b6859715542f541bb859a06ec1658009057e216c04f80050aca0c1493e839b0a1a0dc4816836c860b002493e81bb013e14341cd82cd0596002415f885b000a1594816836d06d21ea20ddc009057e0b3404f8005002646441cd81bb10ea3bd477f83051dd9027e04f84fa82c7058c226409f867612cc04f82cb00120afc42d833524fa0e6c002836d06e33bcc3ef8efc86db46dc143d2932302) (ReplayFast.packedGroup 6 0xc8c2c386cf0b76147a162c41b04d2266c21e82c509e5156620d82690ada25ac90d87a6883732ac20d843d12be1ef414f82010ab1106e20d8a3e8ab3257c91f88de81bb45042b185030f8a0e8c06e45538b3617fa291c4a70f6103761d780dd1f19147e8a0870313a50e164cd874f1351052e2ad8fad19de258c0cb814a85830ccc71840b181620e14160419b83360a6c14787d0899f2bec14d880089771fc414d8adc870b0014058410b8b2e225a058c10b016244f2085c98d0163169c058843d021609a403b818d0ab2080487588df00ce073462987fc82170e140858611137a13bc10289d3091e12ea1c2c10b00ee0634247922c8217042c21e82c5840213ba085c43d040e01dc10090eb119a019c1c2818d1336042c16f8c451ef90a5633f9232816343dc3d3407780ee02c4004829504ee2292058c295016201de03b8b03052b0a5435180770e0e133c16244f385b60b32109c4f304e62afc1098ac089e7260c1098984858b01dc1628acb04e62632162c2950d4613cc1628273091e12a2279c2c500ee13ec57d43ef92ea025c4b842c5852a0fbc12484f304e6313416289a889e701dc14a83ef049213ca28cc533081913ce1628aea87df13cc14a80770d460fbc41744f3852a01dc00490d1059e12a2267c6a30529124616f83c8849309246ce441188663e1a14ac077052a2e2a162c41309510a5603b8583036b002443c4077858a1a8c03b9145036a229403bc1b500ee0b143518295082209d44c64411905a0a7c3b7429589220b143518cab099e09d42798295043e274c62589a90ad6104425dc4bb0b0d0a561628077099e1a8c13a8519052a25aa28cc2c50d46133c13a87a689e709d435189bc899f0b1403b81b5099e0a7c3bc44cf8d462102248c2c50d4601dc10284ee80ef0b1435184f304ea263427d8cab00ee0b1435184f304ea133c24889b90ab23e8a248c57d0b2e16642ca89cf095a12444d8896b043e453a267c205099d13ce0da887f09e613ee20d84a889e732ac0da889e80ef06d416286a300ee09d42798599196e25aa279c5590dba189c19b4077908213cc2cc8cb700ed13ce43f8a57114d133e0da8cab058a133c35189bd083613ae7f0922c858b06d4162843c899f09d4240841b113d0a8641888bd1a06268a0daccab054206d45e9880b083600244e2829f167a2f4c2ac820717e60e3c1348a49099e2fac8518aad0b32025c7db90d71741133e7b084bb8d9e16ec73942a1854232ac27584cf097513be277829f053a1e42277d0df0f4d13ae004848f053e106c40044cf840232ac1508407036a0024247841b125e133c0cb852d201d134e0cb9178899f200414f892f032e019c3ba8c3b0b2e3f0c6418bb48977106c599448f883626f2150c48f036a0a8414f829d195e1e4401f881504d208cc3de88272146087c6258d968543123c00487a705420804466448f8402123c254923f121d123e00484a9131906d62478cab0b0606d424784bb216612ec247880b16de02bc43144bb891e00244e2448f995643c424744958a0a0f42247c49509760a7c24787e8897748b42548b1f046e218a254c2d90306161c2938d38892b00246558491937a266c48c898c891f3abc3f844818dce48b2109c2db042511d61d5840c88b7452441b444d917a0a843ce43ff87fe17c221ed0f904ea09bc4af41bb894e06ea05cc19f017110961d786c086e312c41b8441d876230da10cc2190cd910662cb864a881b0a543f5415d82ba2ba2202cda520210cde4c68f4f1395082e14f82910ed504465ee891916f901de13a885e807f01dc01f820b0032281489f833702210ffe14f82910f950fee21287408427106410943f78b3a0ebc8b943f5a1ba24c41f9c0c102f210ac28a88850dc50fbe20c82d7059902f605e915087db2a4c53e8b9515750f4690a91e4879f21b413a897885c33d0c13982e0879b330c50243c3964e2e6457591830ff10ef62cb8926831744cc0c58020877316545d642cd8ab20b3436485870a4e472a166c65f0599078e3f08742819f15ac2b48dab03c5002e0058277019d0ede2c19056801f20ec007433d88360cf2182c3af08a20c148a743b588be176a1cec9d305222aea1c2c39f04a90dfe3bd8805053e1dfa1b8c22103150db61d684210afe03841ff403381ea00ca1b4cf6724a10d2e8048fba867b104c5cc433b8b32217a197c32f053e0a743c2432f91760a843cd4323a30e26f218ec391071a2cca183c1d11b5d0c1694084ee85c3106c86c406d80da021a167cbbd04e63f4a01fc077007e0dfa166d2531f590b2e5c09257163d0b2600482c7911a103444a42c5800a0b060048b8a856b09ac58842a38b363772143c25f01d23e92141c3bd064508f62428c78843300242b2867a842b108462c41e1895a49da08cc2190012046414641bb8ae206dc64b8d0283531dc414a8858834b124c29141a185ee24420a5c5970b32239208ac3850d4901a656d829b0fdd00260348821001101f610a87e3052a29b2034c00903c20a1c55781150012316c141823d000a002461285c9034a3fa403e81e1015206ec0d081a90fea01a45a786dd0dae198433983ed02960ad415140698a0e01a215ac6a704b908f60dd818d034a08f443a8005001230942e484e31a323fa436e86270d5e2fd211ec23d00f90a8e3f787f719321ffa12ecb5516b6))) (q (q (ReplayFast.packedGroup 6 0x1a443598cc10339075e0ad8e050d19067613989cf1eba104c4f089a282b7074c073825881430b840ad80cf0b0e1b24348858309c60704005803721ba156c05082c90b6e1674005803721ba158c041824703e20314169815503ae065c4bc8975033a25c20ebc90111f223f40cec2f719f6025a050c2e1019e161c36785bb0d921a4400590dd0ab60abc0c685b70b06138c050904305a2320c0ce8a0482b70b84005803721ba020c2be8223014e056c0eb923f091e0fba0ebc58311f223f40eb82138b2e025a0adc2e1001643742ad848f0b623eec2dd856b0425029e2b1859d075e0dec05390ab1aee330a053c5630b3a0ebc1bd832b043e098201bc0830016160c06087ed006e029c170815b035a3cdc2b5822f1056209c38490c9079e13a418082f71d3d08be05382e11e6e09dc40e922d0ad6161c36886090d9219d405385831f62141c060822f05a2451c50283a5162a19e2117c81d1901056e0418037014e0b84060800b048e070406580cf0b0e1b24348815b059207c617080cf0b0e1b3c2f486c90d22160c0f8897912e209e425382f70c461324300908483e3065c48084a7208607c4117415b814e0b8406785870da218243638f8f0d920c8c13980a705c203041689147140a0e9433a850707e60ce42cb843902b6119c45e4339933e0ce44da43f3933a26b419cd0211f690c8e2c386c90d22410c4628c80819715f426e849d2326088c25880ca822309cc13b8703107900de041800b006e0b840058323019e161c364869102220b269168c9d11890abe64e80a082230c8c0058083006e03042c182af02220b4425b8a05045e25d44b88973059225f2117c55b032e08bc48088f911fa10640eb42af8646033c2c386c71f1e1b3c2dd800b010600dc060827302220b448a38a05074a0aba191c00b010600dc2be809f031a04741918273231e48b2191d22d067223248d491ab05930e4446b4037818210ac0bc8bc5237a14542a890770dc600dc35084f6855f084c8108fb50141084e801827308de146a088c0830016063404f80cf0b0e1b2436786910b76410c0508901032e25e2050c273136a1c0c4e3409f818215f40f582e504460dc405040838016020c04f8fb9059201dc0c68783245902f626e9222813f020c00582cf0426431425440838016020c2158457013e002462680c70c0a0f7204fc08300160fcc03b842b052a38146444083a0c2027c1708083019e184404180cf05c2002c03b80c10b0e02f436488c50d2232747a78233117102f622f8563151e0442041c2e10016020c0c690c907ea48b2041c5630016160c03b845f00663cdc20280bd05b21f0c1a988c68067117c06084dd03a600cc04141118b0e1b240c181f1029502f62c18fb109f6101204fc00b013e044422f857d044607ac1578323017a0fe607682588647117c060857d20ea0bac6b784d8855f381460b41eb9c0a451a088d0dd0ad9027e2c1800b019e138c17085870d921a4427985f3031a027c1578fb0813f117c06081d300ae00cc1fc8c168017182c002860b0d46316c15385650016027c004819b022206340f542a7801217720f5c2c9104e489c2f5419b88b2318204fc60b000a182c7d286a30346316c05a8fb902220634020800903d60a0c15391b70336027c5de827709ae3df20f5c0091b2e0b242c386c90d2212fc26b832304ee07aa088c00b246a182a005c60b000a002c28585050221002e3058fa5018e02a40048c5b0016118c08842838b3a0a0a005cda10015044630580090d4606347dc8fa5018e044484c84bb099e469c48c82771595118e3058fa5016a1a8c02082530806085c2b2859b20aa031c0548009188e118c476800a88c7182c7d280c7016a1a8c020825308063ee485784628c1707dc30544d188ba15f426846399822272a318c5fd223918b67e280fe8c4311642be842b09a3444426842af8b0e1b4430486cf0b761b242c1840519f2428442b8233055e39cc4be42f385e60faa0d2c0771ada069487946158856107454e43cf879e09cc13b88388c2306342f9454f8f7e473c1ee45418a9e1504726460b8b0607d482b444988ba11222ffc233138d13ce27980768be7161c3648691193a215c2f94569844615a2038c05700e113ce0c684f28be742f44c445f18b36405c6ca45eb95ae09dc44442c9977a09dc164400b801617762b58aeb04ee2252005c00b0b0e1b2432f86ab15ba09dc446409f813e48b2171c0fb1b3a30bc17182e5226641ea2edc4b9208614cc1e28b168b7316e40e88073067e07040ee8431064a3934627806d185516e628584610ac6080c27185b90b5d172616d82d9157d17162dc85630afa088c02b85c5043e1e5413045c5818240cc2dfc0ef04b116e62a78d3c83c314140f045b7891e3eb22d3c9590eb51636215841d0b0334f4702822123810dee2ce8563075e0dec6bb8cc3209515b603b818d05c248b2038c071018a0b940234569a0de00822accfbb245a08dc59d451f846e0f2a279cc9d0f4248b2247c5971bfd0bb601c82ec8227044c2a880d685fb18c417e86470da510f636e91590ee902c667f80b086cb118406083b5029a0d948ea90688837150c60e41138666044a0d8c01f036104460888b46816302c416243239eaa3d82162c583036a2e2a058c005083609a40588cab091d02c620d82690ada02c42ac82c51956) (ReplayFast.packedGroup 6 0x106c2a08f688063005c018819f034e3d2c060845f112648e490f91250ac6002c01982030736138c630808510ea18f479a8f2d1bda3cfc1a18b488067030422f81a7033e224c1758d6f058615f426c4031a362005c7d0845f0ac6002c0188477009a00cc10184e318c221d479d40339f42013423b80c108be158c2be85c504460c9c2d781ef196e4412018c017018231b42ce845f0ac616bc12c80ed03de054a00bc0c10ac600240e0800b048e00cc15591b1076a081c13e86250b26005c19f87ed00de44cc018807f00360624099914f01ae0fdc2198a05209e21d427181411e520aec79640318182005c3f68033076a01bc899800b0382091c155827d0c4a3f6410391b11f42048401e8477009a04cc04980df21fa138c75480311c3900f622f81770ac6167471c83650b5d005e01983b5002e00f40c940178066117c0608177029a0ed400581c1048e0aac13e86251fb2081c8d88fa102420efc03c8885002e00640119147079a475423b804d2146138c7548e1d046e02ca03bcbbf16822e941c585ce806700cc0058083019601dc04f9169128d01de0c680770012367c8db8947153e45a2065c00b0276251a041c0330ac6194c041409f81821fb417282888107002c0198083013e381406541458aaa34f2065d1b70012367c0c680c1153e41a204fc0cb0f2a027a065c0c100ae0b94828409f813e032c09d816500124724060906905a200da069c59b0ac6034c2ab409f82763e84004809f01b904ee2169125203a44c206ec477009a138c754819713a9020e06080330012002c6368a05010610b416881451fd20374065803681bb0304636842d001600cc0418fe9028a28141688e51018228141728c6d085a0ebc2ce8121077e07040058247013e138c06e854501ae21d47558e1f032e0664059827b0ba6177a06ec0c10fda44cc2b180090aae034c43a8ee11d56273470f40d3896a15a2050c92d121a39cc4a140378ab645fc61689c8806700240058037006601dc4a3842d22d213fc16890c5077a156c616893c80ef0304636842d128d00de0608fa10012063403b91c9014201340b28cef0eea3df433585290a660b448a38515080e00da050c0c1052a281203bc009052a45a201bcf5101a60fa45d940338182117c004800b0ab600cc20383dd18da0b4401b90f5239205940504037818231b400591b1001247240b291fd00ee1acc4e889bb1ce6262a019c009001600dc87a80dd02ca27542ad800921ea47242d885e122fe065c64e803302270b645a040dda1ea00248e480c11f42156c50283af05a230e47f480a1985a45fc01989c8806f46c47d08009006e4724026816523fa1a1403b89d1137604ec4c54077a2fe0b440f5403781823e842ad8c6d140a0ebc21682d1187247247f4917f13a23cfc63c400b806e00140058cab006d002e0508077001621a413a91b88157065c117400b8016028411084ef03e10286050807721e1028603b81c1044200dc155800b048e02848e8837f245a03744cd871d0e36233413c87a712d60b340cc818f0c4a166416a858b0156053a06ed22d0226037411b82f91239028603b82210016028485184ef1b2e161c364865f070a037608985591239028603b800b034901de005807701420cf203bc00b0142088403b84ef01ba26f44d4821313610376005822100ee13bc06e90a30306044c2cb834a81bb0884005807709de02848db8113125e025c4914077814213bc06e89bd1352025c0ce922d08e2063403b40dd89de044c4978923012e48b42cc8595031a23cc4a0807781ba01da117c55b0879088667f803683e3120427541a592ca48b40ce8113046e248c48e8b3b101106764de89a912d6166404b419380f20ed20c1c927022626c2099c0c102ee117c0a68cb7023d044e14e923e806f434401b41118d22197c70540a185c60282067c221189502867d090610afe092403b811d06d900de01b80a1054e3ee40678bbd0012002c2c386c9022221ca067c037001202840678277058d033e005803700123ee413b8765054e033a088c111032648b47f687d282233fb447b40cf9f7648b42cc818d06ee217a050d061006f00dc16785a714763b72041c11309ed00de00580cf035a020c0508507006e160c088842b226243cc0d2801b09d2029c23e4111819e3cdc2b584130b0e1b2434880370106002c2c18fb102220f3c17b83e702660d541399127193904ce22e83af079e160c7d886d10c121b242f68691030632741688767026620aa088c0cf1e6e15ac005803721ba020c2ad819d0222161a0cec57d0446029a067c0a10106033c2b1842b083a10d41be40cf833a033c17085870d92002c01b90dd0ab6060c16885b705c2067406780a1006e020c0058a05018a07c40c681b3104e036c86741f188ba320c50280f503a614847e48faa830743740c1419d8142002c01b90dd0106156c2be84dd0446134405384070b4e04462db86c88143028479b856b006e020c005858309da104c08886210c2a0bdc1e741118b0e1b3c2dd90dd0b063ec4088882b245902860e080830b060284215858d09c6075c0c6819d1eb21074180858309c6033c005845d048e161c7658edf0d9215343488601097e1704168854f05f90676041842b226206240c6841d0602160c271800b006e437491681f105a206720f8c45d0a9e08e20cec083097e)) (q (ReplayFast.packedGroup 6 0x662df800f00324344817843080e3156c6cf85b100af16645384023897e1a4435986970bee3df42cc83ed05b9006600781cd21a210c42c484df1c0a003c00486ff1b3e024400c85ad08aa13f40a591b702561acc00f80c10ba2278401040198dfe088c00c811f23f6096200cc00f21a2002c00482471872096412d80ed003244cc011803d85b60b6458f40239b3e3dfc55b801f8256438406040198012367c090839b05ce00640118301003e172408382ad0f51008616c8b34803f0e6c17380090382156c00f84a7185a07542cc8075046e25aa00fc39b098e041c3d481bd021a175430385cb04f9003e0078cab03fa07d4007800b004210ac898836b0b1a138c0eb8189031a107400f81cb007a38146628c8910ea0b442208c08807b138c21580cb190621d479c80a51b190086005800f00420dac00f80092392138c01e8165010900f6215800919060a540ad4021803e031405b9075085615f470280cd09b1007e7e3836b02ca10ac22b83dd05a200248e4803720fa0ec42c0400f83f6003a00bd0011579003e00f8203003e00f400780170042031400580b3085a15e420e913304b500868378020802f007c101800b002e007c01e800f00ae401c1cd84e310ea217479a40578a0a2e5c01080571b3a31fc2784057996e00242da8425200e01c2010c0b7018a330c6d491331e89003e00f82030142002c00b803d016e015c053801f018a41d403c8645001231bc041855b0dae19cc010800f0839015e00b801f007a031405b907500f2020c02b807680f315f42b1859f043e02e48ab40778142002c2ad800918de3e0c2d885e10afa0c1460390d500ed015e041805680ef2c9459887e714f62ca42338474807b007c101803c80e3156c03b81650ab61b5c3398a57012500f600f800b00f21fb40108071016610b401e868c8167138c43a8d1d0d79027e23b838080e3007c03c87ed00e20b9404f9133085a44c40cf8f4480e31fb422e90690aaa0ecc6d480711e8a224a04fc00b003e01e422e856316563fa43f6817b0042138c00b800918de0b441729133013e11dc0268e1d0ab63df461682371391027e1d780d70a8a034a010c57d044636a40388371004101e600f80170012002c03c809f200e0e6c2ad8c6f09c621d47c18e1f1e6a16c479f85e113a22ff411b8c9c813f027c004800b0a0a401c1cd855b18de138c05982d1140a11dc0b2804d00ee3ccc70e84a71e7e1dd411b89d08167156c0598165185a01da059c5630ab611447fe8fe9185a300203cc0170012002c2ad80a118de01e40b285b10b7602cc067814507b2049c1ed40cf8016028400b800918de0b4400490e1168a273c3968e73180502ce2be90d103c2007a03cc00b0142005c0048c6f21a2007c50282d100ae438460340578afa078200fc00b00ae43d4004801f180e37344a3401f80ae154c00f4057803e002c00b80b30892002486e8079019e02a4803816500ae063406e8946819f002c00b801f00f202cc224800921ba1fb4067842d0af23804346913105a20b942a885550766097c671811301be3df2089d1b7030e062a06fc18d2039033e23b90dd0ab6059402684e3006e16c470e82d10bc2380420380cf193a203c5eb89e51609033e0c6823701ba232a03cd00700f103064e78197128101e605980c1019602a400490dd1f06015c0c6807881972e5c06b40c1875e112400490dd18da1fb4834842d06020b44271803719f646ec60040b38afa088c05380a10012437405980a902ca251c05589d4816702842be8223014e002486e855b02ca16c42f08145128e2754834819705a212fa050c42d09fd024e5928b3114f61f9c9088b288107033c6ce82fb1985007e803801e80ff43847be8c2d139e065c49b40578ab616c42f08c9d045e272200fc0170016002400f805724b2020c049807f10362f8c4a38b4d031a2762049d0dd010b00dc0428112810702dc06284dd20ea464a02bc01f0016005c00490dd00ae020c049809f875a10841b48214812743742ad816500ee02162ad85b10bc200dc64e808505b2243203bc07717ad020e50282d1052a3f0c01b807f903627544a384d31699015e26e86028063074c02b91fe803f005c005800921ba01fc054803109c6007c0b2803706da156c0b285b10b7617841cd8477009a028479980851e7e08bc4e8401f89c603141cd800900f20a540d9811d1906007c827821080f3138c0ad4031816e0314054800921ba4344018816500f2063411789d480f3002483a80310ac601e42cf821f04c20ec40c5403188a200c203fc39b002e002c00490dd0ab601fc0c6829521d608545028477009a05942d885e10106138c25f8f331bd632741a28b408107002486e855b140a059436b86730106087c87f8ce30519020e50282150ab605141ec800f880e0594007881b17c61c2c588407f802e002c00490dd0ab601fc27180830b6200dc2dd82d1042a281406e80a0810709fc65240378ab600dc616893a80ff002c00b808308a20024868807e810b065c25b8ff11315020e2be8223001205ec018807fa14601e686e855b02ca1b5c339804d08ee0e6c4a389d5032e3a8c79f881717be2ebc55c9211178d00c62be85630b3a0ebc904850d095a155c10f869f065a136200bc017006600c2037c42d224a00f6898819f203900ce060845f0ac601cc0a8850b0b5e) (ReplayFast.packedGroup 6 0x15e47d98085080e01dc083813b13a60e740ca80dc828b0a4420b413b9f66101c08641079f66101c2b08b8113362d5c0ca8107053e33fc3f841078722156c2e7909916ba2df44768cb7163e0b640834077801e22bc0078077111904ce0538cf6825726441388ad0823f274c1388b0e822733dc2998d06821b0b6c7f783910c86495418f40b38ab602ca049c09301a715e40668f9a819f071433140cd842e15e41434093819a034c80381271f3a136c2bc8f9b080e003c095811f012609c42ad81130532033c4cd4093821a2b7416d848912e22b9414e8092825720742ad80cf1119049e0078208823b047408fc11f04e2267c2448990823f2b442448ae0823b220c244888e822722f424488ba821b23dc24488f8820f156c05991971ef903762ad80ce81a7003c7f140cd819a0aca067c2db016503361fc8fb2817b20040578b6681732a546a340a5a05e003c27340219efa1dd42538020810336cc64e402f85b2336c7a740198d1a0bac1ec400f803232ac005800900320dac0178cb7001d01ee20580de80f3129c03d4037874e102c895400f8016003c00c90d106d62e0c7f48fd7082d00660078019006e01e47d985790102021610f903905650206100800912c901e60058cb7001201d403c82050012020414889bb00ee2742040cab900ee2a8a03cc99905222a2203ac07511960a4c4b44075853a0a444784037806e081c00c407185b6029201bd0d1006d015e1d3874a806f0064100800b001e002402b8071006e034c16d80cc806f002403a856113362ddc5c084a7123a065c0ef8c9d0eea2df42f0808118ea00da03ac4e301ba2dfa038c00f001600242ad90a3211e2d3c5c18fe90dba19843a782db134e3fa404240578016156c00f8fb3080e015c16d807120861a5c31385fd078a14bc36e40718016007c84782db0012033406740578016007c847839b05ce002401e8057132a26444c189970722339452b40578016007c847839b05ce156c03a805700e230b203ac39b05ce245c5b9807122fd007e1cd82e70862007a00cc00b001201d400c90f50406472203ad0d100f20b6c03a40798032080c03c40a5894e324a041c46100e616e40608f2680f3003c00c807521ea0024005807901062f8c00480b90012024c4ea40838afa02f203ccb4f1f0602144ea4075801e006487a80a4805f275414b8b108033003c017801905b6002403a401980f23e7400c407b832e1dd200cc07b005e00640078107021a0b6c5b38b570722156c5bb80230b9e2d745be80830582465a086c02f05b6003c5c04107805e0b6c007802f00f62d9c90280091336041c48b8995032e0e446778fea8047008c0b94107923a065c0658c9c81bb2d3c2188b6507221df203dc4c100f300bc007800b05b62e0a018cda9006100be0178f9d00f6003c017801900120374260807881bb158400481e30ca6259a03dc02f1f3a0064017807b0982037406690e1020e03542cb859914ea2e145c982c11519041e5c880ed88163e2420b80e18cc614b468240df874e15bc29c40dd9f3a002406680d3819e29d45cc40cf936a2e444948197091103362ad80a70dba19842d885e1097214cc88e40c1865a41cc1b7407b805e0064007807b018203345b390e10ab6034c070842716ee30b45be8081019e035a069c39116ee2d5c821840f0b423cf2067c4b31cb503365b984a70012265c2ad84b90bc216c487087530b2e2de454382c116b103060048b8116ce03044ca904301970e448bd40c1a2fa247203dc4c1005d00de3a98a8a805f003c004800b006e00bc03d807713760a5c57c40b98ab6254412180b3854a14b429780919bea12f201bc00f0012002c04880a517c6029c20a8036814b002c5c1409181220064007800b014a2f8c007855b014e16c42f083fd21a22d3a053c52d0a5e27fc88e40a596ca0e448688b650ab62d542e78b5b21c22dec25680d68127105404290430a5e18c434b409180163022042c55b0a2208dc15240838ab631e203dcadb052e2662017cb0d052e274200cc00f007a0062011c6b10eb90066011800f003200bc2608f9d001201e603a807914ea01dc5cc4079801201dc57a8297136901de1c88fef1fd501d656e8297133500be26080091c9e3e748df840b206a198c2f08489208617fa00cc023001e00642608f9d07360b9c02b8071005e3df2038c31d19c900be004855b0dba19842d885e50bc2035487084b9094a14cc03884f50a0a01d41e48237005d01d61e88b1680e312e429984a5078a176c24a8b7080af0e6c173805719ca2d2c5f040578ab616c436e85e10cc2410c5d18f8916e5011e6358fea8047003c00590e305ce0e6c42e802309c63c5a011c00b001e008c8688430806f156c2d886dd0bc219848218b751c16272200cc00b001e006401190d1007a002486280471be22d3c6898036808f3ecc271402fa21a26d2011c39b05ce434427f801fa1c62d3c42e8f128033003c8688431205e16fc00784310b12088c26f85610012006486e807b039a008c10f825f207203a401e82e7008e167c098839b04ae0b9c2ad8f7d003e30b47a2825305461e2c5808f4d000d008e03d822300124374203855b022e096407480ed0046008402b8071094e3eb42f085bb0eea1a1419b83c3059608dc40440238012437417381c10ab6001c011802f0fca1e2c1568c8b1859)))) (q (q (q (ReplayFast.packedGroup 6 0x13605d804d01063eda05dcfaf010702ec5f9406f8b3a114c76b40338af23ecc0428fc1080e000c2418b6f213a27143a5880a803f007c010820101d9007e001801f1f3a2fd200fc003003e43d4398801f00630814010401f8042000c019808300de00c4001839b169e007c21880c10ad6161c364865f16de07e459e40c185ce2e3c5a88f951645027e59681f916bd020e03780310982000c08840738b2e40da037c003200e04543984031804200c4001803384020dac398403180062fcc001802101860804285846100e60304037811f024e103c2dc80330862020c2be84d5044612bc01840838006049c08f840f0a16020c17b90bf17d100ce019802080df000c5d0800317a60084061800300de1304039850b013e0e445f58b6f00460bdc0838bf11ebe04745dd40c3800604540618730824f1d245cf411f8e4e2f42061c003022a00842b090070016130408f8bcf173a2dac4e0880717ce078c04f83a7015e030c5db845316562ac4554411f800604665e9880b174227145818b6f07221d3208ac2010043000c08a869b1956008208ac02106d602e2088cba117e62dbc59e834117d5025e2cb8b0880430084001914b0042025c00182070d35025e04b800317e5041e23383a90ade3ed417b866b0c563e4c33a868705a210e204bc09700062f4a076c0030d35008601080b980062fd204bc003138a4344010800320ca2e8405c90a31186120c04b40b99742103c28984e3017224d4218829d1a26025e04b8bf481730e4449a829d01722fac2ce85630a26138c17b8bf5012e120c67d821f02a9036e3d189c080d3165c5c640218006008403480c996063a3c4e240c38b2e119c334904080d33e740018021200e2f4c87a85790ac2000c03484c117e6000c82c83910b3a027c0058c7b090627145818ba117d62dbc10f82f70e9a04c41778cf1101611941cd8143220501a600190f517e6000c005839100d102e65d085cf1775027e20a870080d301a482c8c7880d3165c5dd402183fe3ecc203857900063f04042800b1186120c0108bf317a60bbc026c23d17e500865e98c1317e5004605c8a950d95003e40589c5015e2dba005c55d0abe264a001c0ed18b6000c2be82b701d9000e0768fb90022000c0058145029606340618fa50152031c064800f14621bec0268f8321c6008404f91f100d101367dc85652026036a007c003001603b40078011028a052c06180c91f4a031c7dc84e5031a013443a86fd05523632064cfa5018e100c0c68fb9042e15940cd81071fd201f401040c3829606340a280ed1f7200440018565001e002c0a4814f0186031c06482091f923e0c01080db86fa0e64283859d1249032610485010229027e5bd8bf901922d12026cf83009a22a487d888a802303b462d80ed00221a8c0d181ab1f4a02a404f8003028a085c00580db1f72100c05a80c70be20a0c7c1812d0df6156c03e86d70dba19cc330812b169e0f1a06dc0ed00221a8c0c68fa50152000c0a2821700163ee420180c701b6041c603909916220a6c40d41078966054206dc18d1fd201f408f404d90e20a6c3bb401181da316c0a5818d0006051400580ed1f72052404f90990022000c00590c9180d004600180ed1f72002c0078145013e052c02681af031a05240838c5d002202a44a388b10232047c2968f831622206c1c180db169901360c68fb902923e7c7f481070afa1f3402690990221041e7f481490299027e0768c5b01da3ee400180ed042e002c0938fa50d4606ac0d1809f016a031c141812d0df601342ad81071035027e07681270d4606ac0c68fa50006003c00584e5016a031c60481ed0d4a21d404f84411b421f5a0a8d0af0259049e0a28126829f3e94076414d8eea129c600414b8d4603b20a2c00501d904ae3f7825d1511047e2ad87750dba14cc253866116ea090c1e340ed801e000c82b8cab01d904468648ab510262f0c2ad85190ee903b6001800b13aa044467f80ec823b0b440f341118006003c82b40ed996e000c00580ed0222156c00b86dd0cc216c42f0811d0ffe18cc3f7411d8006002c00b800f11620654935822e81db002c00180ed022332dc7f440ed8006002c0768c570ab608bc3ba8f7d015214cc168881b196e0854502804d020f2af42068bca81db000c007800b032a22c2066cdb722a9024e057888a80070dac2bc8f9b019a000a03bc4091119000e0498579001e401c03b84db1f363e742038003040a03b408382db0222267c4da80cf8e9e0bdc2b780ce82230b6c1388af515c23a0c6ac874e820f226453a888e81db04ac4414003820e03b400180770af23e6c2038f9d09b604444d482db0e9e198c4e582f70ade0712088cf9d09b609c457582db04e21d3c33185e11d062c1a083c0ed0006401c0a540ed80ee08140494003a00e01dc26d8f9d0af23e6c2038107001e091c42082db0222190c335869d112a229c1d382f70ade482c2538f3d06360fac264846b0726000a052c895006e22aa03bcf9d200e024c00780a500ee047c076812b023a06544cf80370e7e273a076d1a11106223c16d80ec823f05140a6811f021b1054086414d828a052e4cd827115b905160078107082a210443982db052e029e0538112820f003c4464077a00e15e40078fb3080e021403b810716ce26f45cc813b832a1222083c859110620d42cc814480ef) (ReplayFast.packedGroup 6 0x92c006410b899a05d418a830f1d6d03760e8859080233e6c2a38cab0022042c03989fd18e23ecc0aa812d053a07745d38beb17b204fc0cb840f01ba41e43df8b7682ab27f4453810b1f6627f41338a5080230044168810b00e627f47d98155027e2faa0aac10b13fa0a7449e413f827e411449e413f827e065c49e413f8d32183c11d820d14a10046100801080df0a7c87040119956042c1158f9b0a8627f42c88c711f661584366813f02aa0594174806f1c9a40c423b8331250642340088899110e224442784090995059667f80d082ab04fc2c886cd18e23ecc0b0902a827f164436689fd09ce3e6c2a186bd18e23ecc93d923907a640aa04dc09b1f36151c644859102fa04fa098ca5104ce229a096c2011279026e7cd854718aa31c47d9809a821700144fe89ca813305f47b28daf197a04c2039c9fd01323e6c2a480a9048201cc4e54099813201cc4fe8cff015b20440578b76813302a4096807313fa02a47cd85490482272c7cd8547015218bc03989fd1022157c0548f9b0a8e0f64168807313fa31546388c6d06621a3415580ad053e2f645ff8b4317820e3c2cb816b091501ce04c8f9b0a9202a4120859118e20594039810b09c205544408267131d055608580a90259042e638807302ca3e6c2a480a9048216442a389fd16ae18bc63683d900d20b44273820102aa03545d0407382ca02a40398f9b0a9209042a389fd18e20bdc4cd8c5518da0f644de84772042089c2078f2480e701cc6fe8165013202a47cd85450a8e157c106810b02e21a345b3817397022dbc01184a716fa106406b8b5c82e3042c0b2817302e22d9a0b9c0a900e63ecc63889fd1f36151c04c859107b2089c91c82b3205603ac0e782f7046e3a1c1278e2682e32dbc0178b1e82bf2c6c0178b6a821701cc054815e80e7059404c8f9b0a9202a4120818302e63e6c2a480a90482151c1558c550d1a31b41ec82d1030e042c44f884110fe225c2af8235015a04b4457838f00e605ae7ee8fd502d605c20c3cf9b0a8e02a462a8c7118da11dc04c8549048206dc13389bd2042103c764417382ca02647cd8549015209042a381730c5e060e4468267133505ce04c8f9b0a9202a412087a704ce1de20b2c165015e05cc6388cff0ff105ce7cd85490152090467f83bf14ea003a0b2cf9b0a9202a41208c71135229d44e2415f860e1642098c5f919cd04b62c88f9b0a8e1a341ec923909c231c47d98131205603ac15940999f36152405482410a86151c4fe8c711f6628b4528895f013229240af8a21015e04b43de92131421057e62a868d147e00bc50840999f36152405482411f66257c2af8c71145a151c67f87bd015e0a7c5108c550d1a31b41ec8a3f142202640ec82d102be3f54097848a82bf119c5108c6d1469056e4aa80af0f6905666988d8707ca35e20aac44d053a0a7c3c34153808a086200dc0e30036005448240859802000c058808482a3006c8988160829f000c43c414d80062a62088c111076d052e00182c4810f021c4e841499ace071c75a40658cbe19d4032414594ea2d9a0a1c1430006212c8f188348287000c91b89f504e2254a09cc55f224504c67e0842d0c5a151c1ec412d8e9e35647a7412b88b22caa093c19523d104964598829103e065c42640b59fc6229449a819113890266508838f14b1021e4e0807f820e2b7a032c3a900c9012e05f8aaf00fe45ac758804b1aca039c71980b5022e397c32a8ed480972abc03f916b0152012c0b480e50d86132c7198e5f108a12843b4854b05623e0431a85c70bda021c09c404b80a22abc03f916b1d6208ac73c804b0132160c3dd81010dbe340204cc07f155e45ac1158eb11cf2012c6eb80870b8e172c04c84cb04f5026636f812718e2026a025d0131f923a540ee804b005101fe03f8131024a04b40728098824b04c4095807f155e02fc0b48d090286354c0e48e89202604046e286df024a395a0a1c24b038e275c6ad82811a6e1b7c080413180fe039c04cc4cb140101fe81d8aaf10a204ac15680b5025a039405f82ad025a0c9408b80990262354c0e48e8900fe3b2a098c3250386071c6a28d8900ff14840bf807f092d026609881c3038e351469b901301323492098c26b1d8a354c72b8e2b011e012402e815f0a963fe40ac8ecc8133057c02e826b038e362c6988d8106f202640458ff2825b39bc0e38d3e82573ac40e38d64824f1eec8c88d00823f2964528850f14a9047615a8a5a823346d4278411588663d8a088c0030162116a083c003016103b613380d38006296a026c0d30099002e2ad800a81b718341a640d3862e0c3c77740cd8a7a0a2a064c50306cd030e92380c313861fec46540c39146270c49940c1819a36dc3d240bb885e3db42c8857509cd02e62d48d43062e0c2c6a04013800602c400940a5800606d204fc2ff04710216001878881070d444f9407f83da0822026cd610616358a019c8a5014a2232010c55b00fd007e452804d17e9000e00f80330042002400188a50172013613b8b028067034c00f4021800a007e001801f00420dac0194021803e000c0648cff004100c61c890248043007c00180c90062007c01080031f3a00ce8a58bf48043007c001914b0172000c00f802101b6401c08c40218af200840018fb3080e3f04042800b07fe120c019806f0b6617f4026809f171d)) (q (ReplayFast.packedGroup 6 0xc26d809108ce0eac00580b5143628642538fb5083219ac1188619040a234a05ac00309b6024409d8a4881232894513894f1426065416d84a70752024202ec0a5085e10b47ce84070102070413380b509b601744d0898f05b60ea41e286630bc20814150405d89b6099c4de857308ce0eac13380b9018a26fc0db82f700ba3ed47c983210cde0b5c2f489870992141c25284ab09e2273a062c57304ce0b6c7c982f7139502e64c9899519a61cec7da40b5814a10bc13389bd085a3e742038081016a119c05c82ef132d02e60528f9d085a099c21789bd016a02044e984670b46271205ac9a5134204344c740a58382044405280b384ce2752052c1c101370444069409982ee23a2049c197016502060408897000628d404982671361024e0408897000a024a040cbbb01322f2c8478bc1001226c40408099179600447ce842d171a29d45ae4099801226c40019188812709ac578408195e2000c8ec407b841a2db203cc093107d0186002804480bf262c3d2806711950006001806100be000413982770e1e002437a4061800209b402fc05f000a000c00080b10e4609a438c405f8002000c02f87210e2609bc00486f680bf000400182690e4101762338f47075615bc17b840f22e1000602e805f0e3a002437c800104d61cca02fc05d00020994399405d80061c92000c0010ec6016e21780108003017c3ab8763000a1d44008842d00023e74203856100ba018402d80790cfa17d43098099026a020404d873d149604dc03d911b0dd5026e008842d0e8a0eac7ce8011085a01e433e8613026a02042fa86770cc2017402d81370ac244740fc86ef0ca61ce204cc0790cee198438b87150756447438c408180f219dc330872907524474395407980ba01843e38f470e79017e02e805b0ec61584008805f000a01e44de8f9d085a1d1c5b3800121b640b422986ed0e6e04dc7cc81f880f3017c0028561010201e481686f28103000486d920908a61c743a28011080e017402d80af026e17bc33083cb193201ee7ce82d70e69017e002872f00be1c7203cc0050001017e02e805f0db101a6083814a808b01140344073857a0bc2034c421042a01a408180a51f8901a668b8fa102fd0116063814e806f081410084ec80670a7403c402f875e11f200cc0450031008e180822720310046002803318e226a42c88023000a138401988410046001401980111f66257c4e282f7037608144664023800a00440198c7113520bdc01b8f9b0a8a27f44e28069137a103c0178023131a273c06b902108ee0c0c79240698066271463889a90022026c53a899a806f00144e9803398e200cc0348bb1006e01cc205840f00f501ce03480330132083401b855f00223e6c2a2807319562d9c0b9815e80f732ac5b3407380220264106807300f600cc040407b894e0b6c674807a813300cc0348fb314b100de019807300d216447cd854718e232246418477045a1efc062839b006e361c79783131e3100de01b83150622360a01bcf15062e35c2019c5910066138445280331f66099c52440339f36151c0398cab0b2200442a28c711f6600cc1028037013202e468186970bfa099c516874f016902e613388de8133099c51f40378132157c270820d094e225444f802f083221fc06b889680673e6c2a3807319561644270801118e200dc44a889f006600bc3df887e806f3ecc7cd80111956151c0398c7104ce295451f8a2d006e02d60178a210f7e2842039c22b0b223e6c2a189fd18e23ecc03984e10d9a089c67f812d20564a0c1e9927b035a033428e80b5017103367cd854318e23ecc2c886cd025a40ac67f822b25060f4c338407380e602060348bf280e701a47d9807314b20814040409989c2214a040cfb318e2164403984e10d9a27f4113822b035a049429080b880e70b44115859118e23ecc13380730d9a33fc096902b25060f4c2c884e11f36150c93d8cb1002215841a991c701a901ce1068011094e0b4403480731f36159c2a38c71013212f434c860f04761e0414f8081192902660348267115e065c10089448103206455d88b5187e30e2034c59100d21b340668099041a01a4168801100e631c47d982b302ee043c20784150ff22d5c14f812d174240ac2538081032e341c1e9892306920ee2087c09919560acc0bb8073002208341338801113e0a7c5e98081032e0804497404d84960132066c2b3021e32ac04c8069045605dc0088f9b0a8627f46388fb30ac204b481580e325060f4c11382d10a2616bc0a2813f019905161ae839a827f093c7238d3105ee130c18681bf174104b60a89238821f164436680688217065c04040dd849a3bc204ccc711f6628b403482d10022292425384b90d2e17dc6558a3f081e22fa034c0111f36151c6388fb300d228b45248099147e322453a8a20813300bc5088a750f7e2882034cf9b0a8e0264106855f002201cc2a289fd18e203745d084a700d22d5c20a82db219612e2034c7bf1906449459380690ff20a7c52b40dd8a260e4420782f7004603741818f2081bb0bdc207847f06060e6c786847b0f7e3c940b9846705b630f45dd40c587b20314087409984563ecc2c88f9b0022099c085854718e204b409f8145187e037444a81830ef2102c04c4145806a037402c413f973205145e9412d9912074444f410b93fa31c4181800d8216) (ReplayFast.packedGroup 6 0x7241fd4079805e30fc002805b001601e40b9402f92f602a468b802f20f907c6693830d1c4904be0e28102824f04bc0958127211205ca0f7c265139507b608781c507ad07ae0a284670291034e0e280d283cf36540cd41e581aa066a04bc40f012d0786219847c83bb10cc23c4081888e02020ecc44b0101075e1f8808083ab0ccc04041d3866a02020e5c443010107262398080838f0eec04041c588a202020e1c44f0101012e004804a816746f405941bd8af60ae20c3c00b030d06ee001915a836f05bc90e41b58c3606ce11d81af832e02c20d5c42b2261060e1328182834f0dd41b98d74826f083c106813682fb05dc0cb817c834b081402241a3801a053a0d0c00b02c5067e8f0814e833b0eb42108dc8816302c45fa400d8162003202fc0b100bd01e60588078833702c460041998162463203ac0b100e9030605880c0802f02c400b407d816201f20cac0b110b9064e0588fd6832302c47f4418f81624a3a0c5c0b11f05061e058827c830702c4507417d816224320bbc0b1131505d60588ac882e702c43bb41718162205a0b5c0b10f1d05960588a1e82c702c4458415f8162246a0adc0b11285055e058892c82ab02c44834153816230220a8c0b11699052e0588abc829302c45d9414581622f8a09fc0b114b504ee0588b82826f02c44f441358162206a097c0b110f904ae0588824824f02c441f412581621fba091c0b1180d04760588946822302c44ea410f875e0202086c63f010102c600180b0820f28140404103888a0202077c9c500122292076cc3f0456053a061c5070185020e21086a8801b002400640138026020a06dc0131655035e009837c81a7004c7fe40cf80260d5a066c013092d030e00985ae8173114c04040b1829602e405891208173001405889c4816b002c8b540b39f420792052c0130b3e0df204dc0130255024616f92890921022616f828480ff01fc5c44085801622ba009c085002614fc29d856103f607fc43040858ac215940a7403581a2010a009c0350ac2138c0428c0d0ac215940098c01029e022410085610aca251c01989d48113002c2b088b0810b004c2b08bf4802714fc00985ab09f9004e01a8d1b0ac215940098089010a2f92044c0890b0a2f9a044c5610aca0212009c5650026143c03f8bf28027004c5f84035a50e15842b28035040e06b42748ca300d30444061403583fa4a12018c467006100b620a8416803f158c7bc81531ad60f62000c0010a490036458800b801600340e084ed001a0704005801f085a196200fc00d005a007c1358b0f005a007c1358add005a00340e080bb003e09ac57d802d003e09ac0868b02805b00b40348005001a274c0348005002210bc4de805d00d22714086899a805b002c00681c109d9002e00f800b0386092c74b82a90291002e01681f7001601440e08e35035a0014016c00b00a2007c137826b00d2000c0a4802d12fe2abc8c8402d8016014400f80db038200341048e3504d601a404889808017007c13580690016260400f80db005a002c6ab801f04de000c0738cbd18ba40f48c88eb4805b002c6ab801f04de000c72c802d01d6039c7388c5d1c12048c75a91911a1203bc0b1402d81b6007a005c0051aae007c1358069038217e46e3800b002203bc07b80f51c5e39c47048157012a0224097802d1fb5002e0e08d570bf2371c00f8069001609bc34a8059013600d4738901b1c1204bc3d240918006068c0d5903d249248c2006c0a5000a0032026c60504290036006801f04de0ad2006c4db016615dc0068303003e09ac048400d816602940e08549047e1a5405280b30a9208fc00184db0b1207042bb82410096150c062801f0606013400685090fb1013600682e706b6013429e40b3803e09ac58184db003e09ac5838f9b084e007c1358aeb003e0294062826b15ba007c66985e70e9d029600f826b00d207fc4c0409b887e007c07580da81232c1c0d08aea80d309d4052401f803e07040018069000a052c08e84231eda10bc0628a2d0a922884205804b048101a60e0800312be0444052401f8006007c2c180a512be000c00f8a3f018a288420a806914b2136c5288a491f3a0b6c0678a2c803f070406980910382007a048c005022101a60e0800300d2001408880a512ba017405940698382024400fc01f00d2034a048c003012202e406680b5013628dc5b38a071fda1acc92b409b819a026a059c0b313790336048800312be03166478fc08173000c05c8a3f081e000c7e08577145902e600180b9082a288205cc003147d02d67ce80b50aea3f040018a3f0137000c04d8a208167000c05940b5800602d4002895e816b144c0e084e70a26070400182090746163c181870d016a17e415481f2816b35ec6c28391147102ce4a6810d12a9029607680918122099c0018f9d00ba2924510813b1459026e0868a488123099c13880031401017621680108017002c008805d04de02ca032cea7046e386a02ec1c10016004404d400b8102000c20380a51f3a10b4217805d147e000c048800b144a28a40868a128017002c2cb8467016a02e450c8a4507223e9c8e1848714122364342865f00ca056c68640b99442065423385a305b613e43a7812714a6198c5068e630bc21ee425e85350ccd02d64a6895b0b462552048c00309b6024423380b5129a255c7c88954816b))) (q (q (ReplayFast.packedGroup 6 0x13c4299803721a5005600b8c890f7e005400f800d0b2213fc0e88038803f00346fe839a802b32243df8015001a164429083a0802b003400a8017003e15d402c80398606076a00fcf9b0019005688385ad002a0f64020803b03e50056006910700720f4c00a801f1f3500b62cb803708ce2c9c52b8ba0803f003400b85792055003600681a2803b190c3148166801b32ac00680170292007c006801d00aa05140a98391038e041408480990269007e00f814a803b007c001802d001a007403a806300c2048c088813700be0b4487080b080bf00340c8855f0b4a183c08380a900bd018e031801d00cd018e006810f228e0b4400f802d003a01d403180b121c2018409140638006003400e8682803f007c016819f0182015400680170162018c0a281110292054c08e8197081e0e4489d8cef02461a1424381eb00c1018e058819f00c5019e058806380aa00b40888151023a07d409a819700ce0b647ef4061802e11ec0ea804c807f071401f4055840e0682026c10f025d00b6031800d8346074c00f8003023a0154016813b027e052c106800d0292064c026405580aa04d2016c1a3195600b40a2405f83660472016c0b105221664016813a80ab007c1158209033e01540c880b10abe16c42f084bf05b604ea02ac0ed033e02c40cb815f032208ac104802d02ad01360d78666808b40d490c8f3c807f045c0ec4037a2c62e9a00fc1a3003b002c10081628033005c56e400d833e007400f80a50162000c0068017003205d409f820d04ca08ac0608155031e2b740cb803e8033007400f8003001a00640a880370016081c09540378b2e02c411580c1002e065c01b8535041a02240b240378162065c017822b0182005c01f823b024a187408d81e8803f000c0068017027e083401b80b102a204ec11580c100f208ac00f803f85be08ec29b861f0bfa024201bc00d002e00742cf80c3017200dc11580c10b2e04ec85a8c72803b054c001800d0456053c08e8045007e00740064045807e00342cb8019023a05142ca81230a5e165c11580c1002e04ec09a90b507220f1c2de866308ca1794086815105ae37ea01fc00d002e00de115801f839204ea00ec01d001a157c11580c1036a1b7200ec20d027d003600681108033070c0b94017883e011400e8201000a108400b83ad0362007c00c8214803f005c00281b1083e007410284ed022210847d080b1198606244ef82a9013e0b4417880370a1613f4091401d802e007400480fd018e013200ec41f002e063405883ad0412108484c81230b36007c2bd819b094e1dd42cb810b038a3a6a00bd2290252005c1c38255003900de02a90e0803b107c00e8017032a117401b8fa12452044405880fb02f6051416880610722048c0378170806f48a4094801d002e0e1c20f80b104aa065401f815b01f60b448bf8037031500fe4de8391010d00de20f801d0842005c0ca8037208d00769148129002e0e1c12a8fa1245201a4102805e802f107c00b801d000a0ddc0398fa1018e01f410a82d1007d01ce07e8dbb0735007600e801701f60d7c1a7835d03e6117420f80fb05a205ec058820921c2048c5cb84f0803b005c20f8003003a0e6c0d281290d0601a620f81a50162077410480b121c2048c280807f1efa01cc0e0806880ff165c069819080e7081c093403f883e02c4870812302f608540e28597022a03540f3401d995604a200bc01d08ba352420f80fb05a23e840bd80b1007e018409190e101b6005a030c50b172e07cc1ac84f080bf450407d82d1083e0644058820921c2048c06a90c9033500fe00e845d1a92107c0bd80fb05a202c410490e1024600de5cb8cc0803b007420f8fa1007e085404180a9018e16b40e28597006e030402f4037883e00dc022405f8162156c2d985fb00be0b641a390e101ce0c84372812280bf05f41178176807f107c0308fa1007e107c0888055853e04d201fc12904aa0b4420f801d01624384091803f00aa138c0d280e680ab01cc0ce403f883e3e8416880b121c2048c91c867f0ab6000c23280550b2e3df468380d50a66066c62885cd064208a46ca803f18f201fa02ac4211f42107c0e2817b00aa44d40c1805f0dbe00fc0ff81fb035904a620f814e80e701cc0bd85ad038a104437240e78162066c06a8ca100f2044202fc421083e0eb40e2910700aa06f40c284e2803b107c1d68ea5003a0714210817b01063524798807305a23c8c1878d8501ce1004058819b094e343c68382330221007600e841108423c8c798821b061e0afc17580391b09007620f800d1e56107c0a884211e62066400e8ea5083e02c416c8f17057a3c8c1878d8500be01141008fc480bf3e842108f311e460c3c6c286e11bce107c68780b1075a030402f819702d604a470c80e7080207920ccc41f0162066478b81dd85b205420cccfa121d248e49228e69086e077479941298252491473441278332049a104c075033e0302085c531023a042c08841fd9bc60c3469241f983f2348418b8de083f30c2c1878d2283ef07dc73283171a6507de185830f1a69067e67f819e83a700140884055875a441c02a415b82ae0e440ad41ad800a13b41cd8069035a3a920e3c40f1865060e0e381d303b105d60c1817483eb054c1c7814480f3065c08e402f80b600bc61f80790012072608880af026900be017813a82e7) (ReplayFast.packedGroup 6 0xe445e94013801a004400380f301ee05a40258f9d000600dc0e0803b19fe007c2038039103229645ff8bf317620a7c106857105b6129c68883a716da14e47e7819700da303a003c04b000e004c16d8bf3001a001c00982db05ae015401b82011f3a00760068009007633fc00f8011080e00040078ba1167a32642fe893502722fac01880b9001a440c241850321b5004e003803704020024009891d16de003401d800916ee007c0ef8033007a2df42cb91970a0602e486d40138012012c5c04007809600240038b81001a00240038f9d16ae003402a8391000e002401b8201000233fc197803b0022101c5bb8f3d003a2dba003c00d00aa012c7ce8cff000e206467f83910ff2003401d8cff0022101c0228810800f003400380370402000c00f855f0022101c9018b6d0cc214c410689ab11bd001e0068055006e08040258f9d007633fc00f8011080e0004003878b0a3e198c2f085e300260bdc18c83911031004e82187f2800f003400f8011080e480c33185e30cba02bc02a80370402012c001803b00ae00bc293852b000e0e440128bf2800f00340c6805500963e746558011080e0c7c02880490056009c0038e231c7a05b4014839b0b8211ec0098e41009e38ea003c00d00963e740018cab002203a465e8e0f000e00b41cd836306c2436a013c00d006e08047ce800319fe000400482ab02c24a0c07c8cbd20da009a02bc057001a007c00884072406198c2f185e100aa3e7401d831900b6003432f86850022101c1f2848680af007c02a80370402012c1c88945032e2fca017c00d003e004420392030cba3e3c02a804b1f3a002401d8cff0002015c02c802f072203e4068830103e2121453c8bb080b3003400f8011080e480c33185e30bc217f401b82011f3a002401d8cff00020c7c18c805100b203e45d380d12086010c48f8c670271015e006801f0022101c90186630bc6178401b82011f3a00ec07480570632016402dcba720862e8202cc03b003e0bdc49e819717d5015e006801f0022101c901865d1f1e02bc02a804b1f3a00ec1c88bb100b20e9c1794055801a32ac0048b671f3a00ec008840700a9012e1038036805f003400880f51f3a00dc017804b040e015a02cc05905ee2ffa02ccf93090a380a02bc0370402015c02c82d117e600340018cff003e00442038009128a29645c08819032e01ea02cc05717e600245c082db1c29015e0068009195600ec008840707222d9c02acbd917a601c45cc404b83a200da017c037005e0e441038038808302e476b4037801a3e740058895001600244468041001633fc01b800d0cba3e3c33185e9074e011c2b98247001600ec00f8011080e04c417b83eb049e4a444524041801a002c02040478016000c4294037801a007c0088407006d00ee006908f09b60214006908f0012002c01d804700422232023c00d0016423c020c05b113d00ee006908f0016229201cccff003e00245c080af103100be0178cff003e002405e402d801a00441598499005a081c1d1402d801a3e740164037a06a1d6416d8772805b003400882b319fe007c005820b0676002424c8169070e157c2038faf16ce223c02b8770804f345467588551b32092c30385cb030d00960cb89390a46236a011c2db0781007e00f80011389007e00f82070002002c420401f801a000402d89bd003e008400080091335008600683910022101c16d8046803f00044e9401b9f3a0032004c05d00190016696824d1ac10006001800d1f3a006c010801f18c60004016800102d2008a000c00d004a00240108005018a007c714803718ba37bc710800b10e6214c42f8895111a094420483a71c6603dc69480270002408c1f44001851e11ac23482b10c6e18249078000806f0034012801f00423884004800b018a0014079804b00ee2252012c00b001200e444f401f803e00240108169004a093c654802d0047101c0118100805b00340b480390012002c0628005155e008c07c80a9017e00b44478b6703522022016c00910e605bc3bc40258016214a00fc0090016214c0068025003e002c06280210072132c127809d01ee352c0798aaf048a090466f8555043a38b408b803703ae27ec1968ead06121f22012c00d001200e400580c5004a11ec71683e11102105444740259092212c2048846803f002405f90cd003e101c251401f8012002c42980390042002c05f801f012a32442aa81210456132c127809d01ee352c012813d028e00b482f80371d65009601285c31b85007e00f8e0680730084006842300463db42ba842f0016150c06280090176035c17384d71dce357c18783031dc500de00488950012119c44f402d88f60202011c00908d9008655780050006002405a401f849e002c001800910a500560068591001a007c7cd8547002a0f4c803845d002e48e4366902a803f003400f80c50022053200fc00d018a117c00890dd038a165c22b845d002e138426f8f9b0a8a00b401080230152007c16c898d0156243a016c00d0b2e00445e989c517e6202c59e8b03005a157c0db4021801a3e6c2a484570022138422e839b09be031422f90dd038a165c00b855b00723df468380d5004214cc01b878b020a10341468ab280730b4406c40218b2e156c36b86731a0e035429980370875007e0e285970ab61b5c3398457002e16b40108d0701aa)) (q (ReplayFast.packedGroup 6 0x1edc00e8d250686282c13280388027070419f81ab065206043268e7f1aa5004600b801503c2016c03688c0800f010402a8009004e005c002800300ae00041d1847b00160044792800700be2ec401e846f07220172003c10f182e001a008c00f004e005c186803500c200a40ac80f1039e07b402f8064801f005400b80a28013006c002800300aa015c0008303001e0044009838707463dc40358179001a151c030800905ee00c401b82db1e1a0c64046864320c6040a01bccf5074e25543a587b48063037472340138022000402b8055000600140078303006a391c06e800100ae015402080030022002c002800f0606004c0bc81d1006100d617b8060802729641c88b67144601c451b4011800a015402b8001174e004c00482db00220e8c00590350cc619842f0802f00520a5c24f4029937a0e444e3401180aa2e9c00080570082000c004801305b60014007830302f20044005803101e2073c01482e7003a384411b8e988063000407f803503b500a6031863905b60bb483791df022500460bc800100ae015400483a700260b6c00283871ee231a4321831f00a203fc06880431c7e3c641f28318801f0c0c07580e501c604b40ed83a302f2003c70880611e1a0bdc05689ca801f004400482db001e0bdc009c0310051003e0078e16800b000c00080130009004603782db0021004e00983df081600dc02c8008800b000c02a805703820004027800b06220c5c185801307be102c2078303001200dc0bc800d00b6151c2a4854503c241f40788c231a5a00140338a45149a013452b8a0d226206046a78075037201cc30381a71f02072c2a581f680eb022c2ec81f880e707041cb8a0d0cb644c481381810372353a033c0051a5a016c00a838d07120e540ae8d33190a072c5248a511422410c04d869101921acc08f85168027018400b801300561054004406180ce00f2027c00300aa015c000838707463dc41cf806b002605e400685470a8a01cc5d3806100de01d41ea801105b606fc027850f020607545d64075974e0e1c168835d011a06fc278850f175901ce02b83a3001a150c2a3806b073e102c004806d07a9013e2cb8ba700de013c06a406f807a289413289a080c300f40308a2880db0d74066406983b2033c89a4067945a09944d4406383b6074410d406184ca269202fc467005501761328a22801b3db4006405b9b22003202ccc350019015e6fe800c80ab13fc0064007800e05fa027c0070e0d013600381e2809731c40064049800e124a023c42f00190116213800c80831644006403d800e2baa01dc00715b900e60038ac48067001c4c04029800e2bf2012c007140100860038b02803310b4006400b80160024006802d014210b40138017003200a41328001004226a44e580b305ee00940154029801a00b4005801900060004004895f002e10b40508015052e28b40138a5105ee33c4790840f005629247b680d50a8e30c2005c0190052002c00082651082003484780190052099400580ef000200cc00c802904ca274c4e582db22f6410a019c00d000e006401482650016000400d84e10b22080c20380ef1352431416d83a71a1e33da014c0030002257c01e840b00520e9c01d85130032002c0018001007200ca014c00d211e00f4205800314a200a4524403d800628b4006803b00320a5c2ae8423084e00ac20a8d0b18f100ee0058003007600f400d8848807b0034001803b007a006c2708203144a235416d8d0f22fd00f6006800300763e74514403b8006011c52c82030816006414b80031492237c16d80928073213441482db052e04ca018c003148209944df402985b6011200cc007001a008c00c842700622baa011c00d000e15d400091850299006600689fd000e00646858001160e2604581802315d60bdc7908227004e3c4c16d8adc8047001c00b8add05b6008c11a8112803300340038001005215d427f8f6d0286103c20a801915d500a60068007000200e400b842315ba105401440398072001c0068aeb08162b7400a840f00060c3c17b83e315ea3db491e854701460f5c0788d2e8073001c575840b15ba0054013800301463914500824f1d7d00de207802a8067003400380010176050a018c00d000e101c2168add16060b6c81a86630bc63cf4017c007160d008601087a6805b001c000814c80570004014c007037626f2013c015002e089c5154021800e003401080a1029900962078f208043271400389cb130200840b4816f137a001c006842d06d6005c0a68cad03a21d82010c007001a129c01089d3002e26a42b78981085a005401289bd06d6257c7b685470a8a0bdc644910705a204b425c868f0d32175c30b84c9098a092c28791ef139e2334788850502310096003800d0ab6005c4d48981085a005401282d107aa025c0874025894e00844e980cb097100860068007085a37f40a6401f801a10a424d808d009900764c4838d138d004e211800c8023001c0068add000600042118d2a8013001c00080031ba1001e00680091956001c0b4801316ce0044203801d0722123463b8688803b00240258b8100270034008800701e603dc7ce8009195633fc203800100260094010801f05ae0b6c5e9800f167a00740188263008100866558b9900422e8200fd035003e198a012ccab00762f640108bea803f178c2f090431e7a) (q (ReplayFast.packedGroup 3 0x1c4510400f80120994000c00b000a101c00089c5003201144cd80711351003616d80a680170024011800103de2942004c0050012011401e4009804600142038001004a00bc0198021041a129c00c803b074e0b6c1e280e101bd001e0238005805a000c025800503a20102002c7610082015402b81c10002000c0028009002a009c007800702f200342a385430a8a41f41ea80f10022007c024800b0026391c0188d79011e005c0e581411cce18ec0fe4017804e41f405b803f1e3e005c0d581cd0449005e00a83d5004e1edc02981fc802700541ea801f002e018483e80f102f20c341ba803505ea01a40e58d7d0026) (ReplayFast.packedGroup 1 0x600240008297000e0014005800d008a2e82006c02b080e0064022800d16ad002e002801900160014203800f1492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29720 : (runProg 6 (evenMask 217) (s29720,get4 s29720 0) p29720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u85 := (R u88 (R u87 (R u71 Z1158 71) 87) 88)
  have u83 := (R u88 (R u87 (R u71 Z1161 71) 87) 88)
  have u95 := (R u88 (R u87 (R u71 Z1163 71) 87) 88)
  have u119 := (R u88 (R u87 (R u71 Z1165 71) 87) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5041 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1219 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2239,(R (R Z5868 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3498,Z7074,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z304 7),Z5148,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,(R Z5545 u114 114),Z1461,Z1461⟩,⟨Z2459,Z6284,Z2459,Z2459⟩,⟨Z3756,Z7469,Z3756,Z3756⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5242,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5641 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u126 Z2800 126),Z6656,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4215,(R Z7791 u95 95),Z4215,Z4215⟩⟩,⟨⟨Z811,(R (R Z5351 u63 63) u127 127),Z811,Z811⟩,⟨(R u7 Z1995 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),Z6874,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4924⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5060,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2272 76),Z6000,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3570,(R Z7193 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z424 65),(R Z5180 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z5568,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2505 u128 128),Z6383,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3789,Z7557,Z3789,Z3789⟩⟩,⟨⟨Z652,Z5283,Z652,Z652⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨(R u88 Z2923 88),Z6724,(R u88 Z2923 88),(R u88 Z2923 88)⟩,⟨Z4319,Z7823,Z4319,Z4319⟩⟩,⟨⟨Z892,(R Z5384 u114 114),Z892,Z892⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5806 u63 63) u114 114) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 Z3183 62),Z6895,(R u62 Z3183 62),(R u62 Z3183 62)⟩,Z4947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5087 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5494 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2334,(R Z6067 u95 95),Z2334,Z2334⟩,⟨Z3651,Z7269,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z479 76),Z5201,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1694 65),Z5599,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6476 u85 85),Z2613,Z2613⟩,⟨Z3837,(R Z7614 u83 83),Z3837,Z3837⟩⟩,⟨⟨Z685,(R (R Z5309 u63 63) u127 127),Z685,Z685⟩,⟨Z1925,Z5745,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6799,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4567 u114 114)⟩,⟨⟨Z970,(R Z5405 u114 114),Z970,Z970⟩,⟨Z2138,(R (R Z5831 u63 63) u127 127),Z2138,Z2138⟩,⟨Z3351,Z6942,Z3351,Z3351⟩,Z4968⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5116,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),Z5512,(R (R (R Z1392 u83 83) u92 92) u95 95),(R (R (R Z1392 u83 83) u92 92) u95 95)⟩,⟨(R u126 Z2394 126),(R Z6188 u85 85),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,(R Z7367 u95 95),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z529 76),Z5222,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1732,Z5618,Z1732,Z1732⟩,⟨Z2710,Z6603,Z2710,Z2710⟩,⟨Z3878,(R (R (R Z7687 u52 52) u85 85) u119 119),Z3878,Z3878⟩⟩,⟨⟨(R u7 Z720 7),Z5327,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1965,Z5770,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6849 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z1082,Z5424,Z1082,Z1082⟩,⟨Z2196,(R (R Z5851 u63 63) u127 127),Z2196,Z2196⟩,⟨Z3422,Z7017,Z3422,Z3422⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5045 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 (R Z1234 u72 72) 88),(R Z5458 u114 114),(R u88 (R Z1234 u72 72) 88),(R u88 (R Z1234 u72 72) 88)⟩,⟨Z2243,(R (R Z5872 u63 63) u127 127),Z2243,Z2243⟩,⟨Z3505,(R (R Z7105 u52 52) u83 83),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z336 7),Z5153,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u95 95),Z5549,(R (R (R Z1495 u85 85) u94 94) u95 95),(R (R (R Z1495 u85 85) u94 94) u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6316 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3761,(R Z7497 u83 83),Z3761,Z3761⟩⟩,⟨⟨Z609,(R (R Z5246 u63 63) u127 127),Z609,Z609⟩,⟨(R u36 Z1822 36),Z5648,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2813 126),(R Z6672 u119 119),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4239,(R (R (R Z7796 u52 52) u95 95) u119 119),Z4239,Z4239⟩⟩,⟨⟨(R u65 Z847 65),Z5368,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2036 36),Z5793,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3105,(R Z6879 u52 52),Z3105,Z3105⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5073,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1282,Z5478,Z1282,Z1282⟩,⟨Z2280,Z6012,Z2280,Z2280⟩,⟨Z3586,(R (R Z7218 u83 83) u95 95),Z3586,Z3586⟩⟩,⟨⟨Z440,Z5188,Z440,Z440⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5574 u114 114),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u57 Z2512 57),(R (R Z6415 u83 83) u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,(R Z7564 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z657,Z5293,Z657,Z657⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z6755 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4383,(R (R Z7832 u52 52) u119 119),Z4383,Z4383⟩⟩,⟨⟨Z904,(R (R Z5389 u63 63) u127 127),Z904,Z904⟩,⟨(R u57 Z2089 57),Z5811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6899 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1344 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2345,Z6079,Z2345,Z2345⟩,⟨Z3658,(R Z7285 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z483,Z5205,Z483,Z483⟩,⟨(R u65 Z1701 65),Z5606,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),(R Z6569 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3859,(R Z7627 u83 83),Z3859,Z3859⟩⟩,⟨⟨Z696,Z5314,Z696,Z696⟩,⟨(R (R Z1948 u46 46) u54 54),Z5750,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6804 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4599 u114 114)⟩,⟨⟨(R u28 Z984 28),Z5410,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2161 u46 46),(R (R Z5836 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3357,(R Z6974 u85 85),Z3357,Z3357⟩,Z4972⟩⟩,⟨⟨⟨Z268,Z5120,Z268,Z268⟩,⟨(R u28 Z1398 28),Z5517,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2406,Z6208,Z2406,Z2406⟩,⟨Z3716,(R Z7390 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z576 76),(R Z5229 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1760 u100 100),Z5623,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6615,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4083,(R Z7773 u95 95),Z4083,Z4083⟩⟩,⟨⟨Z758,Z5338,Z758,Z758⟩,⟨Z1972,(R Z5775 u114 114),Z1972,Z1972⟩,⟨(R u57 Z3020 57),(R (R Z6855 u95 95) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4906⟩,⟨⟨(R (R Z1102 u24 24) u54 54),Z5429,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2212,(R Z5855 u114 114),Z2212,Z2212⟩,⟨Z3443,(R Z7032 u52 52),Z3443,Z3443⟩,(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5050 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R (R Z5463 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5960,Z2248,Z2248⟩,⟨Z3530,Z7148,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z343 7),Z5160,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1507 62),Z5557,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2487,Z6332,Z2487,Z2487⟩,⟨Z3776,(R Z7531 u95 95),Z3776,Z3776⟩⟩,⟨⟨Z625,Z5268,Z625,Z625⟩,⟨(R u36 Z1829 36),(R (R Z5652 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6688 u119 119),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z4261,(R Z7806 u52 52),Z4261,Z4261⟩⟩,⟨⟨Z875,Z5375,Z875,Z875⟩,⟨(R u36 Z2047 36),Z5797,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6885,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5079,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1291 28),Z5484,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2289 u100 100),(R Z6024 u52 52),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3610,(R Z7258 u95 95),Z3610,Z3610⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5192 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5579,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6432 u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3826,(R (R Z7601 u83 83) u95 95),Z3826,Z3826⟩⟩,⟨⟨Z666,(R Z5299 u114 114),Z666,Z666⟩,⟨Z1903,Z5736,Z1903,Z1903⟩,⟨(R u57 Z2944 57),Z6760,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4455,(R Z7844 u52 52),Z4455,Z4455⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5396 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 Z2117 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6920 u85 85),Z3319,Z3319⟩,Z4957⟩⟩,⟨⟨⟨Z141,Z5100,Z141,Z141⟩,⟨(R u28 Z1350 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2380 126),Z6087,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3671,(R Z7298 u95 95),Z3671,Z3671⟩⟩,⟨⟨Z491,Z5209,Z491,Z491⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨(R (R Z2661 u83 83) u119 119),(R Z6581 u95 95),(R (R Z2661 u83 83) u119 119),(R (R Z2661 u83 83) u119 119)⟩,⟨Z3863,(R (R Z7652 u85 85) u95 95),Z3863,Z3863⟩⟩,⟨⟨(R Z703 u94 94),Z5319,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1952,(R Z5755 u114 114),Z1952,Z1952⟩,⟨(R u121 Z2961 121),(R Z6813 u83 83),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u88 Z1015 88),Z5415,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2177,(R Z5841 u114 114),Z2177,Z2177⟩,⟨Z3382,(R (R Z6980 u52 52) u85 85),Z3382,Z3382⟩,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5125,Z292,Z292⟩,⟨(R u28 Z1405 28),Z5532,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2427 u63 63),(R Z6232 u119 119),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3722,(R (R Z7421 u52 52) u83 83),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z583 76),Z5233,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5631 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2732,Z6635,Z2732,Z2732⟩,⟨Z4107,(R Z7778 u95 95),Z4107,Z4107⟩⟩,⟨⟨(R Z779 u12 12),Z5343,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1976,Z5779,Z1976,Z1976⟩,⟨(R u57 Z3033 57),Z6860,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4914⟩,⟨⟨Z1121,Z5434,Z1121,Z1121⟩,⟨Z2222,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2222,Z2222⟩,⟨Z3455,Z7054,Z3455,Z3455⟩,(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5055 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1268 121),(R Z5467 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2256 36),(R Z5984 u85 85),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3564,(R Z7165 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z398 1),Z5173,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),Z5562,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2498,(R Z6368 u95 95),Z2498,Z2498⟩,⟨Z3783,Z7542,Z3783,Z3783⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5273,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5713,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R Z6709 u52 52) u119 119),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨(R Z4291 u114 114),Z7812,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨Z2070,(R (R Z5801 u63 63) u127 127),Z2070,Z2070⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6889 u85 85),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1305,Z5489,Z1305,Z1305⟩,⟨(R Z2316 u46 46),Z6044,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3619,Z7265,Z3619,Z3619⟩⟩,⟨⟨Z472,Z5197,Z472,Z472⟩,⟨(R u1 Z1666 1),Z5584,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6457 u85 85) u95 95),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3830,(R Z7607 u83 83),Z3830,Z3830⟩⟩,⟨⟨(R Z678 u46 46),Z5304,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5740 u114 114),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2948 57),Z6785,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4531 u114 114),(R (R Z7851 u52 52) u119 119),(R Z4531 u114 114),(R Z4531 u114 114)⟩⟩,⟨⟨(R Z938 u23 23),Z5400,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2125 121),(R Z5826 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3331,Z6932,Z3331,Z3331⟩,Z4963⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5108,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),(R (R Z5507 u63 63) u127 127),(R (R (R Z1388 u83 83) u92 92) u95 95),(R (R (R Z1388 u83 83) u92 92) u95 95)⟩,⟨(R u126 Z2388 126),(R Z6124 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3679,(R (R Z7330 u52 52) u83 83),Z3679,Z3679⟩⟩,⟨⟨(R Z517 u12 12),(R Z5216 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u36 Z1724 36),Z5614,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2665 u83 83) u119 119),(R Z6588 u95 95),(R (R Z2665 u83 83) u119 119),(R (R Z2665 u83 83) u119 119)⟩,⟨Z3874,(R (R (R Z7659 u85 85) u95 95) u119 119),Z3874,Z3874⟩⟩,⟨⟨(R u7 Z713 7),Z5323,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1957,Z5765,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6823 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4679 u114 114)⟩,⟨⟨(R Z1046 u23 23),Z5420,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2186,(R (R Z5846 u63 63) u127 127),Z2186,Z2186⟩,⟨Z3388,(R Z7006 u95 95),Z3388,Z3388⟩,Z4984⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5142 u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5539,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6260 u95 95),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3738,(R Z7457 u95 95),Z3738,Z3738⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5238,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨(R Z2744 u54 54),Z6644,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨(R (R Z4187 u63 63) u127 127),(R (R Z7785 u52 52) u95 95),(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨(R u76 Z797 76),Z5347,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1987 7),Z5783,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z6865,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u88 (R u87 Z1212 87) 88),Z5438,(R u88 (R u87 Z1212 87) 88),(R u88 (R u87 Z1212 87) 88)⟩,⟨Z2233,Z5864,Z2233,Z2233⟩,⟨Z3470,Z7064,Z3470,Z3470⟩,(R (R Z5028 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5042 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1221 88),Z5454,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2240,Z5869,Z2240,Z2240⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z308 7),Z5150,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1469,Z5546,Z1469,Z1469⟩,⟨Z2461,(R Z6292 u119 119),Z2461,Z2461⟩,⟨Z3758,(R Z7481 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5243,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2806 126),Z6660,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4223,(R (R Z7792 u52 52) u95 95),Z4223,Z4223⟩⟩,⟨⟨(R u1 Z814 1),Z5363,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6875,Z3071,Z3071⟩,Z4926⟩⟩,⟨⟨⟨Z35,Z5065,Z35,Z35⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z6003,Z2274,Z2274⟩,⟨Z3581,Z7194,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z428 65),(R Z5181 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z5570,Z1554,Z1554⟩,⟨(R Z2506 u128 128),(R Z6394 u52 52),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3801,Z7558,Z3801,Z3801⟩⟩,⟨⟨Z653,(R (R Z5284 u63 63) u127 127),Z653,Z653⟩,⟨Z1879,(R Z5719 u114 114),Z1879,Z1879⟩,⟨(R (R Z2925 u119 119) u128 128),Z6726,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,⟨(R Z4347 u114 114),(R Z7825 u52 52),(R Z4347 u114 114),(R Z4347 u114 114)⟩⟩,⟨⟨Z895,Z5385,Z895,Z895⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5808,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u62 Z3190 62),Z6896,(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1339 u94 94),(R Z5495 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,(R Z6068 u95 95),Z2336,Z2336⟩,⟨Z3653,(R Z7270 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u76 Z480 76),(R Z5202 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1695 65),(R Z5602 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z6480 u85 85),Z2632,Z2632⟩,⟨Z3840,(R (R Z7616 u52 52) u83 83),Z3840,Z3840⟩⟩,⟨⟨Z689,Z5310,Z689,Z689⟩,⟨Z1928,(R (R Z5746 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6801,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4575⟩,⟨⟨(R u28 Z972 28),(R Z5406 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,⟨Z3352,(R (R Z6962 u83 83) u95 95),Z3352,Z3352⟩,Z4969⟩⟩,⟨⟨⟨Z247,Z5117,Z247,Z247⟩,⟨(R (R Z1393 u83 83) u95 95),Z5514,(R (R Z1393 u83 83) u95 95),(R (R Z1393 u83 83) u95 95)⟩,⟨Z2396,(R Z6199 u95 95),Z2396,Z2396⟩,⟨Z3712,Z7372,Z3712,Z3712⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5225,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1743,(R Z5619 u114 114),Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u114 114),Z6604,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3879,(R Z7769 u95 95),Z3879,Z3879⟩⟩,⟨⟨(R u7 Z722 7),Z5332,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1966,Z5771,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6851 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R Z1098 u24 24) u54 54),(R Z5425 u114 114),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2198,(R (R Z5852 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3425,Z7018,Z3425,Z3425⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨(R u36 Z2244 36),Z5930,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3506,(R Z7112 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z338 7),Z5155,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u95 95),(R (R Z5550 u63 63) u127 127),(R (R (R Z1497 u85 85) u94 94) u95 95),(R (R (R Z1497 u85 85) u94 94) u95 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6319,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3762,(R Z7498 u83 83),Z3762,Z3762⟩⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨(R u36 Z1823 36),(R (R Z5649 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2818 126),Z6675,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4243,Z7798,Z4243,Z4243⟩⟩,⟨⟨(R (R Z859 u83 83) u85 85),Z5371,(R (R Z859 u83 83) u85 85),(R (R Z859 u83 83) u85 85)⟩,⟨(R u36 Z2041 36),Z5794,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6880 u119 119),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5075,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,Z5479,Z1288,Z1288⟩,⟨(R u76 Z2281 76),Z6014,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3589,(R Z7223 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z447,(R (R Z5189 u63 63) u127 127),Z447,Z447⟩,⟨Z1606,(R Z5575 u114 114),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z6416 u83 83) u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3808,(R (R Z7566 u52 52) u119 119),Z3808,Z3808⟩⟩,⟨⟨Z658,Z5294,Z658,Z658⟩,⟨Z1894,(R (R Z5731 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6756,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4399 u114 114),(R Z7835 u52 52),(R Z4399 u114 114),(R Z4399 u114 114)⟩⟩,⟨⟨Z907,(R Z5391 u114 114),Z907,Z907⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z6900 u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1346 28),Z5499,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3663,(R Z7288 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z484,Z5206,Z484,Z484⟩,⟨(R u65 Z1703 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z6572 u95 95),Z2642,Z2642⟩,⟨Z3860,(R (R Z7628 u52 52) u83 83),Z3860,Z3860⟩⟩,⟨⟨(R Z699 u94 94),Z5316,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5751 u63 63) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R (R Z6809 u83 83) u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4607⟩,⟨⟨(R u88 Z1008 88),(R (R Z5411 u63 63) u127 127),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R Z2162 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3372,(R Z6975 u85 85),Z3372,Z3372⟩,(R Z4973 u114 114)⟩⟩,⟨⟨⟨Z269,(R Z5121 u114 114),Z269,Z269⟩,⟨(R u28 Z1399 28),Z5518,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2408,Z6212,Z2408,Z2408⟩,⟨Z3718,(R Z7393 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u76 Z577 76),Z5230,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5624 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z6616,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z4087,(R (R Z7774 u52 52) u95 95),Z4087,Z4087⟩⟩,⟨⟨Z762,(R (R Z5339 u63 63) u127 127),Z762,Z762⟩,⟨Z1973,(R Z5776 u114 114),Z1973,Z1973⟩,⟨(R u57 Z3021 57),Z6856,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4907⟩,⟨⟨(R u88 Z1114 88),(R (R Z5430 u63 63) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2213,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2213,Z2213⟩,⟨Z3445,(R Z7034 u52 52),Z3445,Z3445⟩,(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1250 57),Z5464,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2250 36),Z5968,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3531,Z7149,Z3531,Z3531⟩⟩,⟨⟨Z387,Z5163,Z387,Z387⟩,⟨(R u62 Z1509 62),(R (R Z5558 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2489,(R Z6348 u119 119),Z2489,Z2489⟩,⟨Z3778,(R Z7534 u95 95),Z3778,Z3778⟩⟩,⟨⟨Z635,Z5270,Z635,Z635⟩,⟨(R u36 Z1831 36),Z5710,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2878,(R Z6695 u52 52),Z2878,Z2878⟩,⟨Z4263,Z7808,Z4263,Z4263⟩⟩,⟨⟨Z877,(R Z5376 u114 114),Z877,Z877⟩,⟨(R u36 Z2048 36),Z5798,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3124,Z6886,Z3124,Z3124⟩,Z4937⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1299 28),Z5486,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2295,(R Z6028 u119 119),Z2295,Z2295⟩,⟨Z3613,(R Z7261 u95 95),Z3613,Z3613⟩⟩,⟨⟨(R Z466 u12 12),Z5193,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5580 u63 63) u127 127),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6436 u83 83),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3827,(R (R Z7602 u83 83) u95 95),Z3827,Z3827⟩⟩,⟨⟨(R Z675 u46 46),(R Z5301 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1905,(R (R Z5737 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z6772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7846 u52 52),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨(R Z915 u114 114),(R Z5397 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2119 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z6923 u95 95),Z3323,Z3323⟩,Z4959⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5101 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1352,Z5503,Z1352,Z1352⟩,⟨(R u126 Z2382 126),(R Z6095 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3674,Z7299,Z3674,Z3674⟩⟩,⟨⟨Z493,Z5212,Z493,Z493⟩,⟨(R u36 Z1715 36),(R Z5611 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2662 u83 83) u119 119),(R Z6584 u95 95),(R (R Z2662 u83 83) u119 119),(R (R Z2662 u83 83) u119 119)⟩,⟨Z3866,(R (R Z7655 u85 85) u95 95),Z3866,Z3866⟩⟩,⟨⟨(R Z704 u94 94),Z5320,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1953,Z5757,Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z6814 u83 83),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4651 u114 114)⟩,⟨⟨(R (R Z1020 u83 83) u92 92),(R (R Z5416 u63 63) u127 127),(R (R Z1020 u83 83) u92 92),(R (R Z1020 u83 83) u92 92)⟩,⟨Z2180,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2180,Z2180⟩,⟨Z3384,(R Z7001 u95 95),Z3384,Z3384⟩,Z4980⟩⟩,⟨⟨⟨Z293,(R (R Z5126 u63 63) u127 127),Z293,Z293⟩,⟨(R u28 Z1407 28),Z5533,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2428,(R Z6244 u83 83),Z2428,Z2428⟩,⟨Z3733,(R Z7428 u85 85),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5234 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1765,(R Z5632 u114 114),Z1765,Z1765⟩,⟨Z2735,Z6636,Z2735,Z2735⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7780 u52 52) u95 95),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R Z780 u12 12),Z5344,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1981 7),Z5780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z6861 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4915 u114 114)⟩,⟨⟨(R (R Z1127 u85 85) u94 94),Z5435,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2223,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2223,Z2223⟩,⟨Z3456,(R Z7055 u83 83),Z3456,Z3456⟩,(R Z5023 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5056 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),Z5468,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2259 36),(R Z5993 u95 95),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3566,Z7167,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z415 65),Z5175,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),Z5564,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2501 u128 128),Z6375,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3784,Z7547,Z3784,Z3784⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5275,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5714,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z6710 u52 52) u119 119),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4309 u63 63) u127 127),(R Z7813 u52 52),(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨Z885,(R (R Z5381 u63 63) u127 127),Z885,Z885⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5803 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6892 u95 95),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4942⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1313,Z5490,Z1313,Z1313⟩,⟨(R Z2318 u46 46),Z6047,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨Z476,Z5198,Z476,Z476⟩,⟨(R u1 Z1672 1),(R (R Z5585 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z6460 u85 85) u95 95),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3831,(R Z7608 u83 83),Z3831,Z3831⟩⟩,⟨⟨Z679,Z5305,Z679,Z679⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5741 u114 114),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),Z6786,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4539,(R (R Z7852 u52 52) u119 119),Z4539,Z4539⟩⟩,⟨⟨(R Z940 u23 23),Z5401,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2126 121),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z6933 u83 83),Z3335,Z3335⟩,Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5109 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R Z5508 u63 63) u127 127),(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R (R Z1389 u83 83) u92 92) u95 95)⟩,⟨(R u126 Z2390 126),(R Z6136 u95 95),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3691,(R Z7337 u85 85),Z3691,Z3691⟩⟩,⟨⟨(R Z518 u12 12),Z5219,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u36 Z1726 36),Z5615,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2697,(R Z6592 u95 95),Z2697,Z2697⟩,⟨Z3875,(R (R Z7665 u52 52) u85 85),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z714 7),Z5324,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1961,Z5766,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6825 u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4683 u114 114)⟩,⟨⟨(R Z1049 u23 23),Z5421,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2187,Z5848,Z2187,Z2187⟩,⟨Z3413,(R (R Z7008 u95 95) u119 119),Z3413,Z3413⟩,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5145,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5540,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6264,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3739,(R (R Z7459 u52 52) u95 95),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z594 76),Z5239,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1805,(R (R Z5637 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2766 u119 119),(R Z6647 u52 52),(R Z2766 u119 119),(R Z2766 u119 119)⟩,⟨Z4199,(R Z7787 u95 95),Z4199,Z4199⟩⟩,⟨⟨Z800,Z5348,Z800,Z800⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R Z6867 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4921⟩,⟨⟨(R u88 (R u87 Z1213 87) 88),Z5439,(R u88 (R u87 Z1213 87) 88),(R u88 (R u87 Z1213 87) 88)⟩,⟨Z2236,(R (R Z5865 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3471,Z7068,Z3471,Z3471⟩,Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5043 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1223 88),Z5455,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2241,(R (R Z5870 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3501,Z7078,Z3501,Z3501⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5151 u114 114),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1470,Z5547,Z1470,Z1470⟩,⟨Z2463,(R Z6300 u83 83),Z2463,Z2463⟩,⟨Z3759,(R Z7484 u52 52),Z3759,Z3759⟩⟩,⟨⟨Z599,Z5244,Z599,Z599⟩,⟨(R u36 Z1819 36),Z5645,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2807 126),Z6664,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4227,(R (R Z7793 u95 95) u119 119),Z4227,Z4227⟩⟩,⟨⟨(R u1 Z823 1),Z5364,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z5789,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u28 Z3081 28),(R Z6876 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩,Z4927⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),(R Z5475 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2275 76),Z6004,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3582,Z7195,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u23 23),(R (R Z5571 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2507,(R Z6395 u52 52),Z2507,Z2507⟩,⟨Z3803,(R Z7559 u52 52),Z3803,Z3803⟩⟩,⟨⟨Z654,Z5290,Z654,Z654⟩,⟨Z1885,Z5723,Z1885,Z1885⟩,⟨(R u57 Z2933 57),Z6727,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4367 u63 63) u127 127),Z7827,(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨Z901,Z5387,Z901,Z901⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6897,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,Z4950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5089,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5496 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2342,Z6071,Z2342,Z2342⟩,⟨Z3654,Z7273,Z3654,Z3654⟩⟩,⟨⟨(R u76 Z481 76),Z5203,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),Z5603,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z6484 u85 85),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,(R Z7623 u83 83),Z3854,Z3854⟩⟩,⟨⟨Z691,(R (R Z5311 u63 63) u127 127),Z691,Z691⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6802,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z973,(R (R (R Z5407 u63 63) u114 114) u127 127),Z973,Z973⟩,⟨(R Z2157 u46 46),(R (R Z5834 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3353,(R Z6967 u83 83),Z3353,Z3353⟩,Z4970⟩⟩,⟨⟨⟨Z259,Z5118,Z259,Z259⟩,⟨(R u28 Z1395 28),(R Z5515 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2401,(R Z6200 u95 95),Z2401,Z2401⟩,⟨Z3713,Z7378,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z573 76),Z5227,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1756,Z5620,Z1756,Z1756⟩,⟨(R Z2714 u114 114),Z6611,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3881,(R Z7771 u95 95),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z723 7),(R Z5334 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6852 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4904⟩,⟨⟨(R (R Z1100 u24 24) u54 54),Z5426,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2207,(R Z5853 u114 114),Z2207,Z2207⟩,⟨Z3427,Z7023,Z3427,Z3427⟩,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5047,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),Z5461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5947 u52 52),Z2245,Z2245⟩,⟨Z3519,(R Z7142 u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5156 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5552,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6324,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3763,(R (R Z7499 u52 52) u83 83),Z3763,Z3763⟩⟩,⟨⟨Z620,Z5266,Z620,Z620⟩,⟨(R u36 Z1825 36),Z5650,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2821 u114 114),Z6680,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7799,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨Z864,(R (R Z5372 u63 63) u127 127),Z864,Z864⟩,⟨(R u36 Z2042 36),(R (R Z5795 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z6883 u52 52) u119 119),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4933⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5077,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1289 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u76 Z2284 76),Z6016,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3596,(R Z7224 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z457,Z5190,Z457,Z457⟩,⟨(R u28 Z1612 28),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2544 121),(R Z6424 u83 83),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3823,(R (R Z7597 u83 83) u95 95),Z3823,Z3823⟩⟩,⟨⟨Z660,Z5296,Z660,Z660⟩,⟨Z1897,(R Z5732 u114 114),Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6757,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4407,(R (R Z7842 u52 52) u119 119),Z4407,Z4407⟩⟩,⟨⟨(R Z912 u114 114),Z5392,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u121 Z2112 121),(R (R Z5813 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z6918,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5096 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1347 28),Z5500,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨Z3665,Z7293,Z3665,Z3665⟩⟩,⟨⟨Z485,(R (R Z5207 u63 63) u127 127),Z485,Z485⟩,⟨(R u65 Z1704 65),Z5608,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6576 u95 95),Z2647,Z2647⟩,⟨Z3861,(R (R Z7629 u83 83) u119 119),Z3861,Z3861⟩⟩,⟨⟨(R Z701 u94 94),Z5317,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5752 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6810 u83 83),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4627 u114 114)⟩,⟨⟨(R u88 Z1009 88),Z5413,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2173,(R Z5839 u114 114),Z2173,Z2173⟩,⟨Z3373,(R Z6976 u85 85),Z3373,Z3373⟩,Z4975⟩⟩,⟨⟨⟨Z270,Z5122,Z270,Z270⟩,⟨(R u28 Z1401 28),Z5519,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2425 u63 63),Z6216,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3719,(R (R Z7414 u83 83) u95 95),Z3719,Z3719⟩⟩,⟨⟨(R u76 Z579 76),Z5231,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5625,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6620,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4095,(R (R Z7775 u95 95) u119 119),Z4095,Z4095⟩⟩,⟨⟨Z773,Z5341,Z773,Z773⟩,⟨Z1974,(R Z5777 u114 114),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6858,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4908⟩,⟨⟨(R u88 Z1115 88),Z5432,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2217,(R Z5857 u114 114),Z2217,Z2217⟩,⟨Z3452,(R (R Z7036 u52 52) u119 119),Z3452,Z3452⟩,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1251 57),Z5465,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2253 36),Z5975,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3533,(R Z7150 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5164 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1510 62),Z5559,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2491,(R Z6352 u83 83),Z2491,Z2491⟩,⟨Z3780,(R Z7535 u95 95),Z3780,Z3780⟩⟩,⟨⟨Z644,(R Z5271 u114 114),Z644,Z644⟩,⟨(R u36 Z1833 36),(R Z5711 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6700 u119 119),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4275,Z7809,Z4275,Z4275⟩⟩,⟨⟨Z879,Z5377,Z879,Z879⟩,⟨(R u36 Z2049 36),Z5799,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6887,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4938⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5081,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1300 28),(R (R Z5487 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨Z3615,(R Z7262 u95 95),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z469 76),Z5194,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R (R Z6444 u52 52) u83 83),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3828,(R (R (R Z7603 u52 52) u83 83) u95 95),Z3828,Z3828⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1914,(R Z5738 u114 114),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z6774,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4519,(R (R Z7848 u52 52) u119 119),Z4519,Z4519⟩⟩,⟨⟨(R Z916 u114 114),Z5398,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u121 Z2121 121),(R (R Z5822 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5102,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1358,(R (R Z5505 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2384 126),(R Z6100 u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3675,Z7303,Z3675,Z3675⟩⟩,⟨⟨(R Z514 u12 12),Z5213,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1720,Z5612,Z1720,Z1720⟩,⟨(R Z2663 u83 83),(R Z6585 u95 95),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3868,(R (R Z7656 u85 85) u95 95),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z707 7),(R Z5321 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1954,Z5759,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6815 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4659⟩,⟨⟨Z1032,(R (R Z5417 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2183,Z5843,Z2183,Z2183⟩,⟨Z3385,(R Z7004 u95 95),Z3385,Z3385⟩,Z4981⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5138,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1409 28),Z5534,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6247 u85 85),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3735,(R Z7453 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R u76 Z587 76),Z5236,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u36 Z1767 36),Z5633,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2740 u54 54),Z6639,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z4131,(R (R Z7781 u95 95) u119 119),Z4131,Z4131⟩⟩,⟨⟨(R Z783 u12 12),Z5345,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4918⟩,⟨⟨(R u88 (R u87 Z1209 87) 88),Z5436,(R u88 (R u87 Z1209 87) 88),(R u88 (R u87 Z1209 87) 88)⟩,⟨Z2224,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2224,Z2224⟩,⟨Z3458,(R Z7059 u95 95),Z3458,Z3458⟩,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5057,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),Z5470,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R Z5996 u95 95),Z2269,Z2269⟩,⟨Z3568,(R Z7170 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z418 65),Z5176,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1518 62),(R (R Z5565 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2503 u128 128),Z6376,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3786,Z7548,Z3786,Z3786⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5276 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5715,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2916,(R (R Z6712 u52 52) u119 119),Z2916,Z2916⟩,⟨(R (R Z4311 u63 63) u127 127),(R (R Z7817 u52 52) u119 119),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨Z890,Z5382,Z890,Z890⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5804 u114 114),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6893,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4943⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5085,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5492,Z1322,Z1322⟩,⟨(R Z2320 u46 46),(R Z6052 u83 83),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z477 76),Z5199,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1689 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u54 54),(R Z6468 u85 85),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3833,(R (R Z7610 u52 52) u83 83),Z3833,Z3833⟩⟩,⟨⟨Z680,(R (R Z5306 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2950 121),Z6788,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4555⟩,⟨⟨(R Z942 u23 23),(R (R Z5402 u63 63) u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R Z6937 u95 95),Z3337,Z3337⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5112,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5510,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u126 Z2391 126),Z6176,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,(R Z7362 u95 95),Z3707,Z3707⟩⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨(R u36 Z1728 36),(R (R Z5616 u63 63) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2699,(R (R Z6595 u52 52) u95 95),Z2699,Z2699⟩,⟨Z3876,(R Z7675 u85 85),Z3876,Z3876⟩⟩,⟨⟨(R u7 Z716 7),Z5325,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1962,(R (R Z5767 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6827 u52 52) u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨Z1076,Z5422,Z1076,Z1076⟩,⟨Z2188,(R (R Z5849 u63 63) u127 127),Z2188,Z2188⟩,⟨Z3417,Z7011,Z3417,Z3417⟩,Z4986⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5146,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5541 u63 63) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6268,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3741,Z7461,Z3741,Z3741⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5240,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5638 u114 114),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2767 u85 85) u119 119),(R Z6648 u52 52),(R (R Z2767 u85 85) u119 119),(R (R Z2767 u85 85) u119 119)⟩,⟨Z4203,(R (R Z7789 u52 52) u95 95),Z4203,Z4203⟩⟩,⟨⟨(R u76 Z803 76),Z5349,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1992 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6870,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4922⟩,⟨⟨(R u88 (R u87 Z1215 87) 88),Z5440,(R u88 (R u87 Z1215 87) 88),(R u88 (R u87 Z1215 87) 88)⟩,⟨Z2237,Z5866,Z2237,Z2237⟩,⟨Z3472,(R Z7069 u83 83),Z3472,Z3472⟩,(R (R Z5035 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5044 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1226 88),Z5457,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2242,(R (R Z5871 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3503,(R (R Z7098 u83 83) u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),Z5152,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1472,Z5548,Z1472,Z1472⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6304 u85 85),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3760,(R Z7494 u83 83),Z3760,Z3760⟩⟩,⟨⟨Z606,Z5245,Z606,Z606⟩,⟨(R u36 Z1820 36),(R (R Z5646 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2812 126),(R Z6668 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4231 u114 114),(R (R Z7794 u52 52) u95 95),(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5367 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z5790 u114 114),Z2030,Z2030⟩,⟨(R (R Z3092 u52 52) u64 64),Z6878,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4928⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5072 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),Z5476,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2278 76),Z6008,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3585,Z7208,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5186 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5573 u114 114),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u57 Z2509 57),(R (R Z6404 u83 83) u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3805,Z7561,Z3805,Z3805⟩⟩,⟨⟨Z655,(R (R Z5291 u63 63) u127 127),Z655,Z655⟩,⟨Z1888,(R (R Z5724 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2938 57),Z6749,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4371,(R Z7828 u52 52),Z4371,Z4371⟩⟩,⟨⟨Z902,Z5388,Z902,Z902⟩,⟨(R u57 Z2086 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6898,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z5092,Z87,Z87⟩,⟨Z1341,(R Z5497 u114 114),Z1341,Z1341⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨Z3656,Z7274,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z482 76),Z5204,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1700 65),Z5605,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R (R Z6492 u85 85) u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,(R (R Z7625 u52 52) u83 83),Z3858,Z3858⟩⟩,⟨⟨Z693,(R (R Z5312 u63 63) u127 127),Z693,Z693⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5749 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6803,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4595⟩,⟨⟨(R u28 Z978 28),Z5409,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2159 u46 46),Z5835,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3355,(R (R Z6969 u52 52) u83 83),Z3355,Z3355⟩,Z4971⟩⟩,⟨⟨⟨Z267,Z5119,Z267,Z267⟩,⟨(R u28 Z1396 28),Z5516,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,Z6203,Z2402,Z2402⟩,⟨Z3715,Z7379,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z574 76),Z5228,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5622,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6612,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4055,(R Z7772 u95 95),Z4055,Z4055⟩⟩,⟨⟨(R u7 Z725 7),Z5337,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1971,(R (R Z5773 u63 63) u127 127),Z1971,Z1971⟩,⟨Z3018,(R (R Z6854 u52 52) u95 95),Z3018,Z3018⟩,Z4905⟩,⟨⟨(R Z1101 u54 54),Z5427,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2210,(R Z5854 u114 114),Z2210,Z2210⟩,⟨Z3428,(R Z7029 u52 52),Z3428,Z3428⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5049,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),Z5959,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3522,Z7147,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z341 7),Z5158,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1504 62),(R Z5553 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2485,Z6328,Z2485,Z2485⟩,⟨Z3775,(R Z7506 u85 85),Z3775,Z3775⟩⟩,⟨⟨Z621,(R (R Z5267 u63 63) u127 127),Z621,Z621⟩,⟨(R u36 Z1827 36),(R (R Z5651 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,(R Z6683 u52 52),Z2826,Z2826⟩,⟨Z4255,(R Z7801 u52 52),Z4255,Z4255⟩⟩,⟨⟨Z871,Z5373,Z871,Z871⟩,⟨Z2044,(R Z5796 u114 114),Z2044,Z2044⟩,⟨(R Z3121 u92 92),Z6884,(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5078,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1290 28),(R Z5482 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2287 76),Z6020,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3609,(R (R Z7225 u52 52) u83 83),Z3609,Z3609⟩⟩,⟨⟨Z459,(R (R Z5191 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1618 28),Z5577,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2547 121),(R Z6428 u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R (R Z7598 u83 83) u95 95),Z3824,Z3824⟩⟩,⟨⟨Z663,(R (R Z5297 u63 63) u127 127),Z663,Z663⟩,⟨Z1902,Z5733,Z1902,Z1902⟩,⟨(R u57 Z2943 57),Z6759,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4419 u63 63) u127 127),Z7843,(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨(R Z913 u114 114),Z5395,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 Z2115 121),Z5814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6919 u83 83),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4956⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1349 28),Z5501,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2377 126),Z6086,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3668,(R Z7294 u83 83),Z3668,Z3668⟩⟩,⟨⟨Z486,Z5208,Z486,Z486⟩,⟨Z1706,Z5609,Z1706,Z1706⟩,⟨(R Z2660 u119 119),(R Z6580 u95 95),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3862,(R (R (R Z7632 u52 52) u83 83) u119 119),Z3862,Z3862⟩⟩,⟨⟨(R Z702 u94 94),Z5318,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R u121 Z2960 121),(R Z6811 u83 83),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4635⟩,⟨⟨Z1012,(R (R Z5414 u63 63) u127 127),Z1012,Z1012⟩,⟨Z2175,(R Z5840 u114 114),Z2175,Z2175⟩,⟨Z3375,(R Z6977 u85 85),Z3375,Z3375⟩,Z4977⟩⟩,⟨⟨⟨Z291,Z5123,Z291,Z291⟩,⟨(R u28 Z1403 28),(R (R Z5520 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2426 u63 63),Z6224,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3721,(R Z7419 u83 83),Z3721,Z3721⟩⟩,⟨⟨(R u76 Z581 76),Z5232,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1763 u114 114),(R Z5626 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2719,Z6632,Z2719,Z2719⟩,⟨(R Z4099 u114 114),(R Z7777 u95 95),(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨Z774,Z5342,Z774,Z774⟩,⟨Z1975,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1975,Z1975⟩,⟨(R u57 Z3032 57),Z6859,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4910⟩,⟨⟨(R u88 Z1118 88),Z5433,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2220,(R Z5858 u114 114),Z2220,Z2220⟩,⟨Z3454,(R Z7044 u95 95),Z3454,Z3454⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R Z5980 u83 83),Z2254,Z2254⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5171 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1513 62),(R Z5560 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2495,(R Z6356 u85 85),Z2495,Z2495⟩,⟨Z3782,(R (R Z7537 u52 52) u95 95),Z3782,Z3782⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5272,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u36 Z1836 36),Z5712,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z6708 u119 119),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨Z4279,(R Z7810 u52 52),Z4279,Z4279⟩⟩,⟨⟨Z882,Z5379,Z882,Z882⟩,⟨Z2054,Z5800,Z2054,Z2054⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6888 u83 83),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4939⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5082 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1302 28),(R Z5488 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,Z6032,Z2310,Z2310⟩,⟨Z3618,(R (R Z7263 u52 52) u95 95),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z470 76),Z5195,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R (R Z5583 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R (R Z6448 u83 83) u119 119),Z2570,Z2570⟩,⟨Z3829,(R Z7605 u83 83),Z3829,Z3829⟩⟩,⟨⟨(R Z677 u46 46),Z5303,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5739 u114 114),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4527,(R Z7849 u52 52),Z4527,Z4527⟩⟩,⟨⟨Z926,Z5399,Z926,Z926⟩,⟨(R u121 Z2123 121),(R Z5825 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z6928,Z3326,Z3326⟩,Z4962⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5104,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1359,Z5506,Z1359,Z1359⟩,⟨(R u126 Z2386 126),(R Z6120 u83 83),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3677,(R Z7328 u83 83),Z3677,Z3677⟩⟩,⟨⟨(R Z515 u12 12),Z5215,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u36 Z1723 36),Z5613,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2664 u83 83) u119 119),(R Z6587 u95 95),(R (R Z2664 u83 83) u119 119),(R (R Z2664 u83 83) u119 119)⟩,⟨Z3873,(R (R (R Z7658 u52 52) u85 85) u95 95),Z3873,Z3873⟩⟩,⟨⟨(R u7 Z710 7),Z5322,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1956,(R (R Z5760 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2964 121),(R (R Z6816 u52 52) u83 83),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R Z1044 u23 23),Z5418,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2185,Z5845,Z2185,Z2185⟩,⟨Z3386,(R Z7005 u95 95),Z3386,Z3386⟩,Z4982⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5141,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1412 28),(R Z5536 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6248 u85 85),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3737,(R Z7456 u95 95),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z590 76),Z5237,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u36 Z1773 36),Z5634,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2741 u54 54),Z6640,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z4139,(R Z7783 u95 95),Z4139,Z4139⟩⟩,⟨⟨(R u76 Z796 76),(R Z5346 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1986 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),Z6864,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4919⟩,⟨⟨(R u88 (R u87 Z1210 87) 88),(R Z5437 u114 114),(R u88 (R u87 Z1210 87) 88),(R u88 (R u87 Z1210 87) 88)⟩,⟨Z2232,Z5863,Z2232,Z2232⟩,⟨Z3469,Z7060,Z3469,Z3469⟩,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5058,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2271,Z5999,Z2271,Z2271⟩,⟨Z3569,(R (R Z7172 u52 52) u119 119),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5177 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1519 62),(R Z5566 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2504 u128 128),Z6380,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3787,(R Z7550 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5279 u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5716 u63 63) u127 127),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u88 Z2920 88),Z6713,(R u88 Z2920 88),(R u88 Z2920 88)⟩,⟨Z4313,Z7819,Z4313,Z4313⟩⟩,⟨⟨Z891,Z5383,Z891,Z891⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5805 u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6894,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5493 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2325,(R Z6056 u85 85),Z2325,Z2325⟩,⟨Z3649,Z7268,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z478 76),Z5200,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1692 65),Z5598,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6472 u85 85),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3835,(R Z7613 u83 83),Z3835,Z3835⟩⟩,⟨⟨Z683,Z5308,Z683,Z683⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6789,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4559⟩,⟨⟨(R Z943 u23 23),(R Z5403 u114 114),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨Z3341,Z6938,Z3341,Z3341⟩,Z4966⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5114 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1391 u83 83) u92 92),Z5511,(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R u126 Z2393 126),(R Z6184 u83 83),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,(R Z7366 u95 95),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5221 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1729,Z5617,Z1729,Z1729⟩,⟨Z2701,(R (R Z6600 u95 95) u119 119),Z2701,Z2701⟩,⟨Z3877,(R (R Z7683 u52 52) u85 85),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5326 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1963,(R Z5768 u114 114),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6848 u95 95),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4711⟩,⟨⟨Z1081,Z5423,Z1081,Z1081⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,⟨Z3418,Z7013,Z3418,Z3418⟩,Z4987⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5147 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1447,Z5544,Z1447,Z1447⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3754,Z7463,Z3754,Z3754⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5241 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5640 u114 114),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2771 u85 85) u119 119),(R Z6652 u119 119),(R (R Z2771 u85 85) u119 119),(R (R Z2771 u85 85) u119 119)⟩,⟨Z4211,(R (R Z7790 u95 95) u119 119),Z4211,Z4211⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5350,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u7 Z1993 7),Z5786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6872 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4923⟩,⟨⟨(R u88 (R u87 Z1217 87) 88),Z5441,(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨Z2238,(R (R Z5867 u63 63) u127 127),Z2238,Z2238⟩,⟨Z3495,(R Z7073 u95 95),Z3495,Z3495⟩,Z5040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29720 ok29720)
