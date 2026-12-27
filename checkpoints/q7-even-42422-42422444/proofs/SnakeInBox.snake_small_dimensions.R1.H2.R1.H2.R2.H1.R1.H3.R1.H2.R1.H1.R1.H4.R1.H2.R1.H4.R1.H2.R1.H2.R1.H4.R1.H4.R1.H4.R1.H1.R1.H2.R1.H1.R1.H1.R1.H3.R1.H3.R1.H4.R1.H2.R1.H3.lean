import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s44632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8560199086184591867974) (lf 90117)) (node (lf 990879889489084564) (lf 98963160465419) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12752142490) (lf 9150449846254446313516) (lf 12752142490) (lf 12752142490)) (node (lf 50033349713947) (lf 7674611221371986198536) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 1335331) (lf 1008923970718318603) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 8265123228703135580212) (lf 13758931077) (lf 13758931077)) (node (lf 1013431976714764448) (lf 7453340366678639755276) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 127555161325704) (lf 8264952076524132401176) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724033677) (lf 9150566950839874437184) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 7305631311597431685142) (lf 16712016103) (lf 16712016103))) (node (node (lf 7895918115861830975622) (lf 819740903148535836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 9150395794262824747036) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 936859781019861066) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 8781541979780278698016) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3473693) (lf 1044953874765250640) (lf 1204359)) (node (lf 10805829783) (lf 100062672109579) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 8486466138791496826924) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 7674755336560062316552) (lf 14832853205) (lf 14832853205))) (node (node (lf 6346382602072256233604) (lf 3457357) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351717) (lf 1117012563684425818) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 864791191127326774) (lf 5436399685) (lf 5436399685)) (node (lf 15906709701) (lf 972859992816402452) (lf 15906709701) (lf 15906709701))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 33538393350157) (lf 8043645190834743672856) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 8191210135125922136086) (lf 892973) (lf 892973))) (node (node (lf 84122774184073) (lf 85769020735499) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 8559919828922833928200) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 8191291207615796346916) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293661) (lf 1116998268757737479) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221944865) (lf 7896026217641687826484) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338079) (lf 6272559594774731063308) (lf 6510338079) (lf 6510338079))) (node (node (lf 1187975) (lf 3473755) (lf 1187975) (lf 1187975)) (node (lf 12148121765) (lf 136347495776263) (lf 12148121765) (lf 12148121765)) (node (lf 58829174317131) (lf 963870382929657910) (lf 58829174317131) (lf 58829174317131)) (node (lf 108203214782563847118798918) (lf 8781388850795878055956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 86321931657349) (lf 702645114081869848) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 9150566961834990714964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040902862) (lf 8781587010278994346006) (lf 16040902862) (lf 16040902862))) (node (node (lf 10404098780955983101962) (lf 963864884028997643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 3691307031) (lf 8486511165991677591580) (lf 3691307031) (lf 3691307031)) (node (lf 135804250415255) (lf 7010438362724686807048) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 8560226090190170095654) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 88521223381137) (lf 112157300195339) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 8043699249423435006004) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 8781325796003048243212) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 8486322024707295297670) (lf 6715389545532692463640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 918839884214009920) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 972886381095862292) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 30238650343447) (lf 981868290710913048) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 7822194192156302082076) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 1117010363385987158) (lf 123159329751184) (lf 123159329751184)) (node (lf 1657384043480219696) (lf 7305649331493499338784) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 18143888187405) (lf 864790093830291508) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691421721) (lf 7084369473998944649260) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 8191075019440519381000) (lf 119311441764505) (lf 119311441764505)) (node (lf 3482023) (lf 8191291214212866113584) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 8781587036667273412678) (lf 155659)) (node (lf 1302559) (lf 1116991672963498036) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 1558295504352788506) (lf 7453367386077380771848) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (node (lf 3422871587) (lf 117654858416139) (lf 3422871587) (lf 3422871587)) (node (lf 6912860231) (lf 8486511179185817124916) (lf 6912860231) (lf 6912860231)) (node (lf 1859683) (lf 972888579582279692) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 7084369463003828371480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1035933474525855808) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076801099) (lf 8560009908611962896406) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1253401) (lf 918820090991050763) (lf 1253401) (lf 1253401)) (node (lf 864788446912544912) (lf 8043600157037493141532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685304852) (lf 1044949470611832912) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958517) (lf 8781587015776552484896) (lf 958517) (lf 958517)))) (node (node (node (lf 1335435) (lf 3211553) (lf 8781695128555888640080) (lf 1335435)) (node (lf 12819095707) (lf 1116992772475125814) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 8486484153190006341676) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980775231620) (lf 3391829) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1315075282931302404) (lf 123154362876000) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436399625) (lf 8265060179407863906358) (lf 5436399625) (lf 5436399625)) (node (lf 129757943185604) (lf 7305604288900155785236) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238057828838834188) (lf 9150449835259330035736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731143) (lf 8486511192379956658252) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 7453367393773962166294) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507017) (lf 810742494416699399) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074901) (lf 8265096193911231774748) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 5903624711100845686792) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8781695104366632828964) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 954875280248963148) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 819754095341912116) (lf 106115624206496) (lf 106115624206496)) (node (lf 105784551419033653416149022) (lf 7305577262904345001996) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1302667) (lf 3318163) (lf 1302667) (lf 1302667)) (node (lf 10846928735012479320070) (lf 6346382606463792283672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 981884781439172662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118569510) (lf 7453250299084138692628) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136316053) (lf 810731499300257803) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 8486484142194890063896) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 1035944469642133588) (lf 6510223439) (lf 6510223439)) (node (lf 131407076245678) (lf 8781695096670051434518) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 1008900883591462956) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617327796375) (lf 9150620974244193681436) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 7674521149379438624776) (lf 135804653068487) (lf 135804653068487)) (node (lf 7449862207) (lf 8560289140584953397286) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1630343) (lf 3227961) (lf 1630343) (lf 1630343)) (node (lf 123705863938193) (lf 963886874261880843) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 9150503893848021368884) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818464) (lf 7453178237092054122508) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 5435957257) (lf 3457387) (lf 5435957257) (lf 5435957257)) (node (lf 11879637129) (lf 7895981166252251250712) (lf 11879637129) (lf 11879637129)) (node (lf 12248998395249496195084) (lf 8265096213702441074752) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9076870068535266394278) (lf 972888580119150612) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517438318590189256710) (lf 1035911486239457304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 8486276978811053899804) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1035947768177016922) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7305703374689027883040) (lf 974947) (lf 974947))) (node (node (lf 10478020867438799962124) (lf 954862082686615563) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120623129) (lf 8043600165833586163756) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930389) (lf 7305649318299359805448) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8781541996272953114686) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 8560289158177139441734) (lf 548883)) (node (lf 6375612447) (lf 954863185621057590) (lf 6375612447) (lf 6375612447)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 8560172030501967134728) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11476967587) (lf 1008926169741606923) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 9150620987438333214772) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 8560226075896518934540) (lf 1892579) (lf 1892579))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11745452195) (lf 8043600154838469885976) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 8486457149184428113996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164705535279146) (lf 7010510428015306260502) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 18143619768329) (lf 963856087935844363) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 9150404801462079504412) (lf 1482931) (lf 1482931)) (node (lf 117112149942421) (lf 5534653800828964536328) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 7305658340891777351716) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 14966841503) (lf 963875879145439243) (lf 14966841503) (lf 14966841503)) (node (lf 4362592317) (lf 1008900881645305900) (lf 4362592317) (lf 4362592317)) (node (lf 14832738461) (lf 1071975467697684488) (lf 14832738461) (lf 14832738461))) (node (node (lf 647185) (lf 3539285) (lf 647185) (lf 647185)) (node (lf 11611185315) (lf 1117015861950873696) (lf 11611185315) (lf 11611185315)) (node (lf 7046995977) (lf 8043735279319965663286) (lf 7046995977) (lf 7046995977)) (node (lf 129757942939812) (lf 7231844334202947633172) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 46732801122309) (lf 3441023) (lf 46732801122309) (lf 46732801122309)) (node (lf 130304007577771) (lf 8265060162915189489688) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 9150621000632472748108) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 7674737329858134196246) (lf 7449960527) (lf 7449960527))) (node (node (lf 119307817394313) (lf 819749693805658123) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148162724) (lf 8265105201110486532124) (lf 12148162724) (lf 12148162724)) (node (lf 12618104422856248573974) (lf 7305577260705321746440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693419988264583272) (lf 8781505954281794551846) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919787536) (lf 981896874993221643) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953452704) (lf 7896071253637961613364) (lf 12953452704) (lf 12953452704)) (node (lf 123710025162911) (lf 8191020978444014092300) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (node (lf 88859811120685952352403462) (lf 7526974227183351070744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 9150593966940080570422) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407277777095) (lf 7453277320681902964756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136283269) (lf 864774695634010119) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243499) (lf 1008889886529028120) (lf 4228243499) (lf 4228243499)) (node (lf 794705) (lf 8486484176279750525014) (lf 794705) (lf 794705)) (node (lf 7449944113) (lf 7674566195271317061658) (lf 7449944113) (lf 7449944113))) (node (node (lf 14698143899) (lf 1116987274648551468) (lf 14698143899) (lf 14698143899)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8781325793804024987656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014103650366) (lf 8560181056392919564330) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 10268844169) (lf 3244351) (lf 10268844169) (lf 10268844169)) (node (lf 123708011454617) (lf 1035944469373550603) (lf 123708011454617) (lf 123708011454617)) (node (lf 5704884293) (lf 8486457135990288580660) (lf 5704884293) (lf 5704884293)) (node (lf 123710025212121) (lf 7231844329804901122060) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9731940489) (lf 3375473) (lf 9731940489) (lf 9731940489)) (node (lf 15637815461) (lf 774702705905336344) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 8043744292016778559552) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 8781587009179482718228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 100615582834835) (lf 1116976279532273688) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719405) (lf 7084360458003596869660) (lf 3288719405) (lf 3288719405)) (node (lf 6107586579) (lf 9150621011627589025888) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 8191210140623480274976) (lf 811059) (lf 811059))) (node (node (lf 88521223397517) (lf 981883680853491723) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705049) (lf 9150404810258172526636) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570708) (lf 7231871349203642138632) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195149) (lf 8191246189211708604484) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 8191291228506517274698) (lf 1138821)) (node (lf 4228112407) (lf 1008906381149601846) (lf 4228112407) (lf 4228112407)) (node (lf 4362592303) (lf 954857686116761644) (lf 4362592303) (lf 4362592303)) (node (lf 999920078253801626) (lf 972886380290555912) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235080355) (lf 119853881704459) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 7896071254737473241142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 6272568606372032331796) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350187) (lf 9150404799263056248856) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 8265105227498765598796) (lf 5436465227) (lf 5436465227)) (node (lf 893035) (lf 8191102048734865047574) (lf 893035) (lf 893035))) (node (node (lf 2214797333) (lf 1008892084880637963) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 8265006121918684200988) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 972886382169604132) (lf 974903) (lf 974903)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293663) (lf 1008911876090232843) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592289) (lf 1116987273641803820) (lf 4362592289) (lf 4362592289)) (node (lf 6510338139) (lf 5682263784414951669772) (lf 6510338139) (lf 6510338139))) (node (node (lf 647199) (lf 3490135) (lf 647199) (lf 647199)) (node (lf 1417381) (lf 1117019159478976519) (lf 1417381) (lf 1417381)) (node (lf 1477237857080344584) (lf 9150539923744552026166) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 57731273252903) (lf 8781370836397368541204) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235091) (lf 98965106622475) (lf 117108257235091) (lf 117108257235091)) (node (lf 130303739076749) (lf 8043735262827291246616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 9150548947436481200212) (lf 16040714443) (lf 16040714443)) (node (lf 909359) (lf 7674755344256643710998) (lf 909359) (lf 909359))) (node (node (lf 972861642219094152) (lf 918828887084204043) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 5682272789415183171592) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905708339416) (lf 972886382303821862) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863954589) (lf 1008918476045942860) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 864790091615698996) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 7305586270103599759372) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3539297) (lf 1695919) (lf 1695919)) (node (lf 12282355879) (lf 8264843990133075312664) (lf 12282355879) (lf 12282355879)) (node (lf 981896882577490058) (lf 7822338327135587500096) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407143526599) (lf 7453367392674450538516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230218758660702340) (lf 954846692946640920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 6641602571436743295004) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751244) (lf 1008923971389489238) (lf 123159329751244) (lf 123159329751244)) (node (lf 1657385143260479568) (lf 8560181047596826542106) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 18143888236565) (lf 819754091852234763) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 8264952087519248678956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 7231844327605877866504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 8191210149419573297200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 221195) (lf 3408193) (lf 221195) (lf 221195)) (node (lf 8265006124671624773784) (lf 1117009265149542484) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13758931139) (lf 8265105214304626065460) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961617) (lf 8560027917512914272268) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10805715081) (lf 3482023) (lf 10805715081) (lf 10805715081)) (node (lf 127555161342116) (lf 7527082313574408159256) (lf 127555161342116) (lf 127555161342116)) (node (lf 121509793849485) (lf 9150548936441364922432) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032807) (lf 8781695095570539806740) (lf 8121032807) (lf 8121032807))) (node (node (lf 118209782161559) (lf 774704907143184412) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215908654132681342992) (lf 8043591149838238384156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 936825696159399948) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 7674737335355692335136) (lf 2023635) (lf 2023635))) (node (node (lf 121506572230797) (lf 1035926879402246196) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819259563) (lf 8043645201829859950636) (lf 12819259563) (lf 12819259563)) (node (lf 1117015867454570648) (lf 8560036922513145774088) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 972891882009526342) (lf 155653)) (node (lf 990879889489084556) (lf 98965375500340) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12752076954) (lf 7822338316140471222316) (lf 12752076954) (lf 12752076954)) (node (lf 1558297154224275530) (lf 8560054936911655288840) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1400971) (lf 3227975) (lf 1400971) (lf 1400971)) (node (lf 2617548835) (lf 1035945568885194759) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 8486484157588052852788) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976714698912) (lf 7674737324360576057356) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 1400875) (lf 8486313005409049673752) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8486511185782886891584) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040041) (lf 7674566193072293806102) (lf 2040041) (lf 2040041))) (node (node (lf 7896026202252887867526) (lf 819740897712504843) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686289) (lf 7084369465202851627036) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1071967769841221706) (lf 14698569875) (lf 14698569875)) (node (lf 135255098540210) (lf 972891879459389472) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1335431) (lf 3490077) (lf 1071975472529522768) (lf 1335431)) (node (lf 12819112095) (lf 1116992771199516679) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 963864885371519020) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 8560199052099731406856) (lf 14832853197) (lf 14832853197))) (node (node (lf 7526974222789667537028) (lf 3490125) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 29140078338083) (lf 1035951066443415559) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047012421) (lf 9150449851752004452406) (lf 7047012421) (lf 7047012421)) (node (lf 15906709669) (lf 8559964871516177481748) (lf 15906709669) (lf 15906709669))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 8560145016600784257046) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307280507029) (lf 1116978478555529244) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187621) (lf 918820093004709916) (lf 3557187621) (lf 3557187621)) (node (lf 990910679573102740) (lf 8781280757807751200776) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130775) (lf 8560226089090658467876) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 53328528744465) (lf 1116998269764829248) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362477601) (lf 8043600170231632674868) (lf 4362477601) (lf 4362477601)) (node (lf 6376087639) (lf 6493920523659648335884) (lf 6376087639) (lf 6376087639))) (node (node (lf 1302673) (lf 3490139) (lf 1302673) (lf 1302673)) (node (lf 11611185285) (lf 136348502524010) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 7674593213570546450452) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 99516339658901) (lf 774702707851493400) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062946280693858444) (lf 8486466127796380549144) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 16040902830) (lf 999917874599149590) (lf 16040902830) (lf 16040902830))) (node (node (lf 85232590831888008332066826) (lf 981879285827190828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1008892085552283676) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 7231799291609604079624) (lf 122609976631495) (lf 122609976631495)) (node (lf 1941725) (lf 8781587019075087368230) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 106113677893785) (lf 1117004866834595916) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161600707) (lf 8265060178308352278580) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 11879637157) (lf 7084324427007554584600) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 9150503900445091135552) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 47830836387863) (lf 981868287690473483) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 7895981168451274506268) (lf 11745452199) (lf 11745452199)) (node (lf 123159329734800) (lf 8486511200076538052698) (lf 123159329734800) (lf 123159329734800)) (node (lf 974965) (lf 7674584212968361459744) (lf 974965) (lf 974965))) (node (node (lf 33537319477269) (lf 918833285130780683) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120623157) (lf 7527091331768779194412) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 8560009900915381501960) (lf 136904298930391) (lf 136904298930391)) (node (lf 3514795) (lf 1044953872617766960) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 999917877820375110) (lf 286731)) (node (lf 2214846491) (lf 864791193073483830) (lf 2214846491) (lf 2214846491)) (node (lf 4362575917) (lf 8486421102795223040044) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287405265141786) (lf 7674728314962298044424) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 42334217707533) (lf 3375433) (lf 42334217707533) (lf 42334217707533)) (node (lf 6644097059) (lf 1117010364392734806) (lf 6644097059) (lf 6644097059)) (node (lf 6912925767) (lf 1008905279691817012) (lf 6912925767) (lf 6912925767)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783047434250) (lf 7527091320773662916632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132676) (lf 9150620994035402981440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076604459) (lf 8781370837496880168982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 954848891969896476) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1071971068376105040) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 999917875270238240) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3244321) (lf 1071978771601277022) (lf 1597579)) (node (lf 14966579355) (lf 918839882200645643) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 981879283881033772) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 8781587002582412951560) (lf 15101304989) (lf 15101304989))) (node (node (lf 139275) (lf 3424597) (lf 139275) (lf 139275)) (node (lf 1315079681447600132) (lf 123152416636939) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7047012361) (lf 918834386655871030) (lf 7047012361) (lf 7047012361)) (node (lf 129757943185572) (lf 7674539170375017906196) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307602444) (lf 7822338305145354944536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449862223) (lf 1008918473831350348) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7674728322658879438870) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 810742494416699403) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557072917) (lf 8486457122796149047324) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672326) (lf 6124985639985762959368) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 7305766428382346068006) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 954875276826345483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953567408) (lf 9150404814656219037748) (lf 12953567408) (lf 12953567408)) (node (lf 123710025195735) (lf 7453151215494289850380) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433739) (lf 3342687) (lf 1433739) (lf 1433739)) (node (lf 10847144907794593103878) (lf 6641530511643681980440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563297027211302) (lf 7674611227969055965204) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 99516339626117) (lf 810731505138958360) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228259887) (lf 981868288764755992) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 9150621005030519259220) (lf 6510223437) (lf 6510223437)) (node (lf 131407076245678) (lf 6272613645666841002010) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537361555) (lf 1008900883859898412) (lf 10537361555) (lf 10537361555)) (node (lf 105015642742935) (lf 1116978477548781596) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 972859992011096072) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640652382) (lf 8781650069469870669862) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1122313) (lf 3277113) (lf 1122313) (lf 1122313)) (node (lf 123708011454621) (lf 981901273039798283) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 7896161325630509187124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 7674539165976971395084) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3288604689) (lf 3506539) (lf 3288604689) (lf 3288604689)) (node (lf 15637815463) (lf 8043555118842196099096) (lf 15637815463) (lf 15637815463)) (node (lf 12249124497688531386380) (lf 8486457142587358347328) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8781695141208057757862) (lf 972891878654083092) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 84023517546404981246148614) (lf 1035911484024225803) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452263) (lf 774704904928591900) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 9150621008329054142554) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 972874287273082912) (lf 974931) (lf 974931))) (node (node (lf 10478020865789331144716) (lf 963869285364187188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362510361) (lf 8264961094718503436332) (lf 4362510361) (lf 4362510361)) (node (lf 123709622493337) (lf 7674584199774221926408) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 8781695118660283990078) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 8781650087062056714310) (lf 548899)) (node (lf 2080595991) (lf 963870384875814966) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 8043735273822407524396) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 8781532959386884407304) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 95118293082253) (lf 3490121) (lf 95118293082253) (lf 95118293082253)) (node (lf 12013838499) (lf 1008926172627337306) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1116991671688314932) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 999917873928060940) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 783720904639398026) (lf 8264961083723387158552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 954875278302806092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355929156955920744490) (lf 7305658333195195957270) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 2214797335) (lf 981870486713761803) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 7527136358968959959068) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 5682227753418909384712) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 7674593222366639472676) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 981890277923356683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260913) (lf 9150593961442522431532) (lf 35738356260913) (lf 35738356260913)) (node (lf 8265136760400524181660) (lf 8560289124092278980616) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 385035) (lf 3359063) (lf 385035) (lf 385035)) (node (lf 12148056227) (lf 1117015860944044043) (lf 12148056227) (lf 12148056227)) (node (lf 7047094281) (lf 8265096208204882935862) (lf 7047094281) (lf 7047094281)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130303739125901) (lf 8486421091800106762264) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1117004865827848268) (lf 16040730831) (lf 16040730831)) (node (lf 909415) (lf 972886381230080022) (lf 909415) (lf 909415))) (node (node (lf 720660063086346376) (lf 819749699509993516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148162708) (lf 8486466129995403804700) (lf 12148162708) (lf 12148162708)) (node (lf 119311441748167) (lf 7674512142180183867400) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 7305793449980110340134) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 11074183301) (lf 11074183301)) (node (lf 87046201075363972785569808) (lf 981896878281670732) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1597507) (lf 8043645206227906461748) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 8559955859918876213260) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3473761) (lf 1695879) (lf 1695879)) (node (lf 11745419427) (lf 7822122132363240767512) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 1035927976967716918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777063) (lf 7674638249566820237332) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6641530511650192507012) (lf 864774700399067160) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 9150593950447406153752) (lf 7449468971) (lf 7449468971)) (node (lf 663569) (lf 981902373625217110) (lf 663569) (lf 663569)) (node (lf 7449747505) (lf 8781370839695903424538) (lf 7449747505) (lf 7449747505))) (node (node (lf 14698111123) (lf 1116987273641295883) (lf 14698111123) (lf 14698111123)) (node (lf 855784546461073558) (lf 7822230229749414133804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 5903651732698609958920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 8191291210914331230250) (lf 3162371) (lf 3162371)))) (node (node (node (lf 684626317392527492) (lf 3277119) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 123708011454609) (lf 116555346771979) (lf 123708011454609) (lf 123708011454609)) (node (lf 5167947781) (lf 954862084163272756) (lf 5167947781) (lf 5167947781)) (node (lf 123710025179345) (lf 7305631306099873546252) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10805715085) (lf 3408241) (lf 10805715085) (lf 10805715085)) (node (lf 15637717129) (lf 9150359763266782461976) (lf 15637717129) (lf 15637717129)) (node (lf 121509793849541) (lf 8265105220901695832128) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 999917874464931860) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 1116976278524854283) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362477615) (lf 7527082315773431414812) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1117015860944126048) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 7305793446681575456800) (lf 679987) (lf 679987))) (node (node (lf 121506840682651) (lf 981883684142137396) (lf 121506840682651) (lf 121506840682651)) (node (lf 1405158271735988248) (lf 7527136367765052981292) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1008925627905638552) (lf 7305658325498614562824) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8560226109981379395658) (lf 1204357)) (node (lf 6375596055) (lf 1008906378532012043) (lf 6375596055) (lf 6375596055)) (node (lf 4228309039) (lf 9150539918246993887276) (lf 4228309039) (lf 4228309039)) (node (lf 990912328639266970) (lf 8191246156226359771144) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112710479093893) (lf 3375437) (lf 112710479093893) (lf 112710479093893)) (node (lf 12013887651) (lf 119856096428122) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575395639430) (lf 8043645207327418089526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638225093) (lf 7231799298206673846292) (lf 15638225093) (lf 15638225093))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 7527136356769936703512) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8486466156383682871372) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 8560036930209727168534) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677893641) (lf 1008892087766876188) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 8486367050803601473564) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217476) (lf 7453115184498247565320) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798679) (lf 8560181053094384680996) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 18143888220177) (lf 1035933476472012864) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356162593) (lf 7084369478396991160372) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 5903624713299868942348) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647215) (lf 3359067) (lf 647215) (lf 647215)) (node (lf 1482917) (lf 1117019160485757030) (lf 1482917) (lf 1482917)) (node (lf 1477237857751449608) (lf 8043744286519220420662) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 61029808365639) (lf 7231862348601457147924) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516339626131) (lf 126452897726475) (lf 99516339626131) (lf 99516339626131)) (node (lf 792728653582860428) (lf 8486457120597125791768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 8265123246295321624660) (lf 14966972615) (lf 14966972615)) (node (lf 7449960551) (lf 972891878788300822) (lf 7449960551) (lf 7449960551))) (node (node (lf 972865490711134344) (lf 918828891312324652) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309043) (lf 8486484144393913319452) (lf 4228309043) (lf 4228309043)) (node (lf 122610110881943) (lf 5903633718300100444168) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712007896) (lf 8191246172719034187814) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 106113677910169) (lf 1035940073541779532) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 7453160222693544607756) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7600842271574581133446) (lf 3359079) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15503581351) (lf 8486204919017992585240) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 7896125303430559924288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407143526567) (lf 7674728321559367811092) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957683957892) (lf 954846689523597323) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 6715389547731715719196) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 9150593984532266614870) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657385143260479536) (lf 8560226083593100328986) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 18143888236557) (lf 819754097556504628) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 8486313016404165951532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 7305631303900850290696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 8781505959779352690736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 3522881) (lf 352267) (lf 352267)) (node (lf 8265006124671624773776) (lf 981902375571374166) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295802051) (lf 8486466143189543338036) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961569) (lf 7453250294686092181516) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879456905) (lf 3506545) (lf 11879456905) (lf 11879456905)) (node (lf 1044931881714614408) (lf 7822230218754297856024) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130305886871693) (lf 8265123235300205346880) (lf 130305886871693) (lf 130305886871693)) (node (lf 991337) (lf 7305604289999667413014) (lf 991337) (lf 991337))) (node (node (lf 118209782145171) (lf 810733703893778460) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702701) (lf 8264952078723155656732) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 936836691275677728) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 972886381901168672) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 1035926877187244043) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819259547) (lf 8265006130714777223212) (lf 12819259547) (lf 12819259547)) (node (lf 1117015867454554264) (lf 8781397851398063046664) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 8560226106682844512324) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 8191291226307494019142) (lf 286725)) (node (lf 990878240020267148) (lf 1116991672695062580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11946770586) (lf 7896125292435443646508) (lf 11946770586) (lf 11946770586)) (node (lf 1558297154224275482) (lf 972881982243979272) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1663115) (lf 3260743) (lf 1663115) (lf 1663115)) (node (lf 2885984291) (lf 1035945571099918422) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 981883681927544884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976446263456) (lf 8560181039900245147660) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7674638256168252833928) (lf 3473779) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58827026571307) (lf 810731502924365848) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323533) (lf 1008911876761583680) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030211084387) (lf 972865490508840982) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 7896026205551489900678) (lf 864776899422322716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751766673) (lf 7822239228152575868956) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 118761215402064) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 8191291205416773091360) (lf 991349) (lf 991349)))) (node (node (node (lf 1597575) (lf 3522845) (lf 8560289163674697580624) (lf 1597575)) (node (lf 14966595743) (lf 1116992772206690358) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 9150548925446248644652) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 972891877848776712) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046280383705464964) (lf 3539277) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140078338053) (lf 1035951068658057312) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294601) (lf 7822338321638029361206) (lf 4765294601) (lf 4765294601)) (node (lf 15637979301) (lf 6272586620770541846548) (lf 15637979301) (lf 15637979301))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 90673421184014633310388236) (lf 8486367048604578218008) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449731147) (lf 981896876067078220) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 8781505945485701529622) (lf 1941709) (lf 1941709))) (node (node (lf 88520954929289) (lf 1116978477548142603) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187605) (lf 9150503880653881835548) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 5534689829625983565832) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8781587017975575740452) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293657) (lf 1116998268757737483) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779502624) (lf 8264961099116549947444) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6376054863) (lf 7010429357724455305228) (lf 6376054863) (lf 6376054863))) (node (node (lf 1433745) (lf 3539291) (lf 1433745) (lf 1433745)) (node (lf 12148056197) (lf 136347495776267) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 8265123229802647207990) (lf 58829979639883) (lf 58829979639883)) (node (lf 108202919607636519910162470) (lf 8781397857995132813332) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 117108525703317) (lf 774702701744422923) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 1008922871877861460) (lf 6510223439) (lf 6510223439)) (node (lf 131407076245678) (lf 1044953870872936470) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10404368998033136959498) (lf 981879282806915083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841255) (lf 9150593952646429409308) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 7305586267904576503816) (lf 122609976631447) (lf 122609976631447)) (node (lf 1933532) (lf 999917875672891430) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1237127) (lf 3178809) (lf 1237127) (lf 1237127)) (node (lf 123705863938201) (lf 1117004865827602443) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235342531) (lf 8486421107193269551156) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7231817308207136849932) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731785) (lf 3391851) (lf 2214731785) (lf 2214731785)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 8560181044298291658772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 47832447000599) (lf 1008889888475185176) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 8043555121041219354652) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1008926170412744794) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7305658338692754096160) (lf 958563) (lf 958563))) (node (node (lf 10477894764999764770828) (lf 918833289358835764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362526745) (lf 7822239236948668891180) (lf 4362526745) (lf 4362526745)) (node (lf 123709622509721) (lf 8781370829800298774536) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 1071975470382039088) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 1044953874094161990) (lf 548875)) (node (lf 2214846487) (lf 864791193341919286) (lf 2214846487) (lf 2214846487)) (node (lf 4362575901) (lf 918828889097732140) (lf 4362575901) (lf 4362575901)) (node (lf 122610379350219) (lf 972885280778911752) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 42334217805837) (lf 3408201) (lf 42334217805837) (lf 42334217805837)) (node (lf 6644129827) (lf 1117010364661170262) (lf 6644129827) (lf 6644129827)) (node (lf 56630687948871) (lf 9150593965840568942644) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181459523) (lf 972891878117212172) (lf 7181459523) (lf 7181459523))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 11745468587) (lf 7822239225953552613400) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 1116998268758081600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164705535475786) (lf 7305649325995941199894) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 13745439023113) (lf 954848888546885643) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 8486322014807327686684) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685190164) (lf 1071984262515638376) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 991351) (lf 1044953871544025120) (lf 991351) (lf 991351)))) (node (node (node (lf 1335443) (lf 3277089) (lf 1071984269159415912) (lf 1335443)) (node (lf 12819095703) (lf 954868679756480523) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 9150566939844758159404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 999917873659625480) (lf 14832804045) (lf 14832804045))) (node (node (lf 253969) (lf 3473749) (lf 253969) (lf 253969)) (node (lf 11611185315) (lf 123154631311456) (lf 11611185315) (lf 11611185315)) (node (lf 7047094341) (lf 9150503894947532996662) (lf 7047094341) (lf 7047094341)) (node (lf 127558517031076) (lf 6272613642368306118676) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390292645) (lf 7896125281440327368728) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 7449960551) (lf 972885281718435862) (lf 7449960551) (lf 7449960551))) (node (node (lf 119307817394325) (lf 810742500255236140) (lf 119307817394325) (lf 119307817394325)) (node (lf 93091568025196665124454420) (lf 954848890023739420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672278) (lf 6272559592575707807752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117028512710705334) (lf 8191210143922015158310) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 87046201075363972919820312) (lf 963882476215304203) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953567392) (lf 7527136372163099492404) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195727) (lf 7674512144379207122956) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695883) (lf 3375457) (lf 1695883) (lf 1695883)) (node (lf 10847144912192639614982) (lf 6715317487938654404632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 8486511180285328752694) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608643271) (lf 8191120062033862934548) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670533) (lf 819738704125280280) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449485359) (lf 9150566928849641881624) (lf 7449485359) (lf 7449485359)) (node (lf 663629) (lf 1117009263874359380) (lf 663629) (lf 663629)) (node (lf 7449976937) (lf 7231844337501482516506) (lf 7449976937) (lf 7449976937))) (node (node (lf 120407060603027) (lf 1035922479140667403) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 8191029983444245594120) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652350) (lf 8560081977201117233194) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9739988966106397196292) (lf 3309881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106113677861009) (lf 1008922873824018516) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 8043735278220454035508) (lf 1613893) (lf 1613893)) (node (lf 1585320401457250336) (lf 8781343810401557757964) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436088337) (lf 3539307) (lf 5436088337) (lf 5436088337)) (node (lf 15637733513) (lf 8264916047727113371672) (lf 15637733513) (lf 15637733513)) (node (lf 12249124496039062568972) (lf 954868681233039424) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076843046387410583718) (lf 8191291198819703324692) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 84023517546408279848181766) (lf 1035911486507892760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1117012562409242714) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 8191147090228696973344) (lf 974899) (lf 974899))) (node (node (lf 10478020867438799912972) (lf 963869282075574283) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8120705077) (lf 8486322023603420708908) (lf 8120705077) (lf 8120705077)) (node (lf 136903762026649) (lf 8560027915313891016712) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 8781695123058330501190) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 981884783385329718) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 7453376393276635529224) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 11476983971) (lf 1035947767908483083) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 7527136373262611120182) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 1044953870201847820) (lf 1859747) (lf 1859747))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 8486322012608304431128) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 9150539935839179931724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355938164155175485482) (lf 7674593214670058078230) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1677910025) (lf 1008892084880637959) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 5903588682303826657288) (lf 121510599237781) (lf 121510599237781)) (node (lf 974951) (lf 8560054952304818077732) (lf 974951) (lf 974951)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 1008911876090232839) (lf 1318945) (lf 1318945)) (node (lf 35738356260897) (lf 1035922479409578028) (lf 35738356260897) (lf 35738356260897)) (node (lf 1826911) (lf 8781695088973470040072) (lf 1826911) (lf 1826911))) (node (node (lf 385031) (lf 3408215) (lf 385031) (lf 385031)) (node (lf 12148121765) (lf 1117015862219309152) (lf 12148121765) (lf 12148121765)) (node (lf 1477237857751449668) (lf 8486457137089800208438) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 61029942616135) (lf 7674566191972782178324) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390243469) (lf 918817893981454360) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 8043744303011894837332) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 8191246163922941165590) (lf 7449927759) (lf 7449927759))) (node (node (lf 7969714099905612644488) (lf 864785690750451723) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 963856089278496796) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748119) (lf 972858892499451912) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712122600) (lf 7674728331454972461094) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 13221666949) (lf 3260721) (lf 13221666949) (lf 13221666949)) (node (lf 88521357631641) (lf 1008918475777507404) (lf 88521357631641) (lf 88521357631641)) (node (lf 4765294659) (lf 8265006135112823734324) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 8781316788803793485836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 12282290339) (lf 7895909108658213191704) (lf 12282290339) (lf 12282290339)) (node (lf 927853687049044106) (lf 9150620988537844842550) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805324288199) (lf 972881983049285652) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7822122132367603810436) (lf 864774695634010123) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 9150620972045170425880) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 9150566962934502342742) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726417) (lf 7453250302382673575962) (lf 7315726417) (lf 7315726417))) (node (node (lf 8043492070650799079562) (lf 1116987274916986924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 7674539163777948139528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1044953872215113770) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 3309887) (lf 1138699) (lf 1138699)) (node (lf 7084274890716363292816) (lf 1117009264881107028) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5704818693) (lf 9150539922645040398388) (lf 5704818693) (lf 5704818693)) (node (lf 123710025179297) (lf 7674566187574735667212) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11879456909) (lf 3441009) (lf 11879456909) (lf 11879456909)) (node (lf 15637815433) (lf 6715425574329711493144) (lf 15637815433) (lf 15637815433)) (node (lf 130305886871749) (lf 8486466149786613104704) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 1044953870738718740) (lf 8121032807) (lf 8121032807))) (node (node (lf 100615985504407) (lf 1116976279800709144) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362477613) (lf 7822230220953321111580) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 1117019159479009382) (lf 14698586323) (lf 14698586323)) (node (lf 13651122103079349665842) (lf 7674728328156437577760) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 86322065875085) (lf 1008905281637974068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058732671028) (lf 7822284272944942678060) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 9150593986187843240088) (lf 7674593206973476683784) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162383) (lf 8560199085085080240196) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8781587038866296668234) (lf 1335429)) (node (lf 6375858207) (lf 1035927978913873974) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 8043744281021662281772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 8560181037701221892104) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552835717) (lf 3391821) (lf 112711552835717) (lf 112711552835717)) (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442438) (lf 8265006136212335362102) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638225061) (lf 7305586274501646270484) (lf 15638225061) (lf 15638225061))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 7822284261949826400280) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 963882477557563468) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 7305766419586253045782) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214797321) (lf 1035913685262712860) (lf 2214797321) (lf 2214797321)) (node (lf 1466531) (lf 864776897476165660) (lf 1466531) (lf 1466531)) (node (lf 990910679573217428) (lf 7674476113383164837896) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798647) (lf 8781541981979301953572) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 1035933474257109003) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575921) (lf 7527091336166825705524) (lf 4362575921) (lf 4362575921)) (node (lf 6510338135) (lf 6051198665889813790732) (lf 6510338135) (lf 6510338135))) (node (node (lf 81605370723245044590002182) (lf 3391835) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351813) (lf 1117019159478976523) (lf 1351813) (lf 1351813)) (node (lf 1477237857751433224) (lf 8265105215404137693238) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 56631493189671) (lf 7453223277486374420500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108525670547) (lf 702645113813434392) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693907620) (lf 9150539907251877609496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 8486484175180238897236) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 8191291199919214952470) (lf 7449927759) (lf 7449927759))) (node (node (lf 972865490711117960) (lf 954857688062918700) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309031) (lf 981870487788011548) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415303) (lf 6051207670890045292552) (lf 135804250415303) (lf 135804250415303)) (node (lf 958525) (lf 8560181054193896308774) (lf 958525) (lf 958525)))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 123705863954585) (lf 1035940071326973963) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161584323) (lf 7822338320538517733428) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 7674521151578461880332) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 15503646887) (lf 9150287705672744402968) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 8191237155624174780436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822230220957885309060) (lf 963853892201398296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 7084324429206577840156) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 1035945569153761366) (lf 114912791199888) (lf 114912791199888)) (node (lf 1657385143260282928) (lf 8781587012478017601562) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 33537319477275) (lf 864790093561856052) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653868811560468630) (lf 810742498040643628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 7674566185375712411656) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 972886382974910512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 614411) (lf 3547567) (lf 614411) (lf 614411)) (node (lf 8265006124671624741008) (lf 981902372551442443) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14295867589) (lf 963869283418030132) (lf 14295867589) (lf 14295867589)) (node (lf 123709622460577) (lf 8560054939110678544396) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940553) (lf 3539313) (lf 14026940553) (lf 14026940553)) (node (lf 127554490237064) (lf 7896017195049270280216) (lf 127554490237064) (lf 127554490237064)) (node (lf 121510062301381) (lf 8486484164185122619456) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016103) (lf 8781343815899115896854) (lf 16712016103) (lf 16712016103))) (node (node (lf 118209782210711) (lf 810733698323546123) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 8486313007608072929308) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 999887086058979360) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8191246169420499304480) (lf 1859795) (lf 1859795))) (node (node (lf 121506572181645) (lf 98963160465415) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819194011) (lf 8486367059599694495788) (lf 12819194011) (lf 12819194011)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 1044953873959944260) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 548869) (lf 3211543) (lf 8560226107782356140102) (lf 548869)) (node (lf 990879889489035404) (lf 1116991671687872523) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 104465551409306) (lf 8043699245025388494892) (lf 104465551409306) (lf 104465551409306)) (node (lf 1558297154224209946) (lf 7305793433487435923464) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 2886000675) (lf 1035945568885194763) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9150566944242804670516) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 7674755338759085572108) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 10994466657705893576714) (lf 9150395792063801491480) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930565173323) (lf 8191075027137100775446) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 7896026205551422750854) (lf 864776894657298443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460881) (lf 7896026204447548293148) (lf 12953460881) (lf 12953460881)) (node (lf 1531287650685304900) (lf 999913474338046032) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958549) (lf 8560226086891635212320) (lf 958549) (lf 958549)))) (node (node (node (lf 1204363) (lf 3178785) (lf 8781650092559614853200) (lf 1204363)) (node (lf 10671579287) (lf 1116992771199516683) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 8265123224305089069100) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 8191291192222633558024) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046286980976582794) (lf 3375445) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1315079681447600162) (lf 1035951066443415563) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7047094343) (lf 8043699250522946633782) (lf 7047094343) (lf 7047094343)) (node (lf 15906414757) (lf 7231817312605183361044) (lf 15906414757) (lf 15906414757))) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651596) (lf 864774698452910104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 7305793441184017317910) (lf 1941677) (lf 1941677))) (node (node (lf 119307817394327) (lf 1116978478823964700) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094074917) (lf 8043735265026314502172) (lf 4094074917) (lf 4094074917)) (node (lf 47834326425623) (lf 5682263782215928414216) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1071975469576732708) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293649) (lf 1116998270033264704) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 8486322028001467220020) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376054815) (lf 7231790286609372577804) (lf 6376054815) (lf 6376054815))) (node (node (lf 1695889) (lf 3277151) (lf 1695889) (lf 1695889)) (node (lf 1368103) (lf 136348770959466) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8486484158687564480566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214755541699262988326) (lf 7231889370199221420052) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108257235077) (lf 810731504870522904) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719403) (lf 8265123213309972791320) (lf 3288719403) (lf 3288719403)) (node (lf 663631) (lf 9150593983432754987092) (lf 663631) (lf 663631)) (node (lf 16040706222) (lf 1071975468637208598) (lf 16040706222) (lf 16040706222))) (node (node (lf 10671595675) (lf 981879286095626284) (lf 10671595675) (lf 10671595675)) (node (lf 105015642841239) (lf 1035913683316555804) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 7453160220494521352200) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986864223) (lf 1044953871946678310) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 1368199) (lf 3211577) (lf 1368199) (lf 1368199)) (node (lf 106113677893777) (lf 1117004867103031372) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 918833287144243252) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818512) (lf 7305604284502109274124) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 3288473609) (lf 3441003) (lf 3288473609) (lf 3288473609)) (node (lf 15637733541) (lf 7822194189957278826520) (lf 15637733541) (lf 15637733541)) (node (lf 12249124497688531386436) (lf 8043735284817523802176) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076870068535266394310) (lf 7674755343157132083220) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84022336846697872777953286) (lf 1008889885857349643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 8264916049926136627228) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 9150593986731289870426) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 7674593220167616217120) (lf 958547) (lf 958547))) (node (node (lf 10478020867438799962132) (lf 954862086109429812) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120705079) (lf 7896026213243641315372) (lf 8120705079) (lf 8120705079)) (node (lf 136903762043033) (lf 6125057697579801018376) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211529) (lf 8560181067388035842110) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 1071975471858434118) (lf 286739)) (node (lf 4228128799) (lf 918834384642424843) (lf 4228128799) (lf 4228128799)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350171) (lf 8191237149027105013768) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 80999653353768227677749252) (lf 3424585) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532131) (lf 1008926172358901850) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1035926877456089140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459491) (lf 8191291194421656813580) (lf 7181459491) (lf 7181459491))) (node (node (lf 5570224147) (lf 3424633) (lf 5570224147) (lf 5570224147)) (node (lf 11611234467) (lf 7896026202248525037592) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 8265096220299510841420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164705535475754) (lf 7674584207470803320854) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1677910037) (lf 963856091224653852) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 819740901202378780) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 5460866824533992112136) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 1071975469308297248) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3195173) (lf 8781695136252470034526) (lf 1597587)) (node (lf 14966579351) (lf 963875882433953856) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 8486511174787770613804) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1044953869933412360) (lf 14832803997) (lf 14832803997))) (node (node (lf 385041) (lf 3490133) (lf 385041) (lf 385041)) (node (lf 1351843) (lf 1117015860944044039) (lf 1351843) (lf 1351843)) (node (lf 5436383241) (lf 7896161326730020814902) (lf 5436383241) (lf 5436383241)) (node (lf 129757540286628) (lf 7010483405318030360596) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292621) (lf 8043699234030272217112) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1035940071595622476) (lf 14027448519) (lf 14027448519)) (node (lf 909419) (lf 8560172038198548529174) (lf 909419) (lf 909419))) (node (node (lf 119307280490633) (lf 819749699241558060) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517816152213) (lf 9150539909450900865052) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 7231790284410349322248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 8560145025396877279270) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 87046201075363972919820304) (lf 981896878013235276) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624206496) (lf 7822284277342989189172) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025162959) (lf 972858892767887372) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (node (lf 10847144912193109417990) (lf 7084252369413516525592) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 1008906379203444790) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 7231916391796985692180) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 117110136348821) (lf 819738698689216523) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 8486511163792654336024) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 8265123247394833252438) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 7305631313796454940698) (lf 7449944145) (lf 7449944145))) (node (node (lf 14698127515) (lf 94565113888779) (lf 14698127515) (lf 14698127515)) (node (lf 135802505322647) (lf 7084360466799689891884) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8559964864919107715080) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640521278) (lf 8560172049193664806954) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10268778629) (lf 3162431) (lf 10268778629) (lf 10268778629)) (node (lf 123705863905425) (lf 1035944471588290644) (lf 123705863905425) (lf 123705863905425)) (node (lf 5704818755) (lf 8265096207105371308084) (lf 5704818755) (lf 5704818755)) (node (lf 193520556703776) (lf 6272613637970259607564) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 11879620745) (lf 8486276976612030644248) (lf 11879620745) (lf 11879620745)) (node (lf 12249124497688531337228) (lf 9150539929242110165056) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870068535266164902) (lf 8560226080294565445652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546408279781031942) (lf 83569997447179) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 6715425576528734748700) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1035951066711900256) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 972881983854592032) (lf 811091) (lf 811091))) (node (node (lf 88521223397525) (lf 981883683873701940) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606745) (lf 819749697295401004) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930329) (lf 7010510420318724866056) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178765) (lf 972886384317087812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 972891882277961802) (lf 1106053)) (node (lf 6375596059) (lf 981884780365135883) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 8486457131592242069548) (lf 4362592311) (lf 4362592311)) (node (lf 999920078253867162) (lf 7674737322161552801800) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 12013854883) (lf 119855827992666) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 7822284278442500816950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007363) (lf 5903633724897170210836) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 819738702179123224) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8043744298613848326220) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 972868789043773462) (lf 1941613) (lf 1941613))) (node (node (lf 18143619751945) (lf 1008892087498440732) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499315) (lf 8043645193033766928412) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 6124949611188743929864) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 8560081973902582349860) (lf 974935) (lf 974935)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 53328528793629) (lf 1008911878707740736) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592305) (lf 9150620983040286703660) (lf 4362592305) (lf 4362592305)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385055) (lf 3424599) (lf 385055) (lf 385055)) (node (lf 11611185285) (lf 126450951569419) (lf 11611185285) (lf 11611185285)) (node (lf 1477224662940811272) (lf 954863183674900534) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 61029942616103) (lf 972865490374623252) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (node (lf 130304007577741) (lf 9150503878454858579992) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 8486466160781729382484) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 8560181045397803286550) (lf 7449927727) (lf 7449927727))) (node (node (lf 972865490711134356) (lf 918828891043889196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12148048020) (lf 9150548916650155622428) (lf 12148048020) (lf 12148048020)) (node (lf 122610110881991) (lf 8559955857719852957704) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712122584) (lf 7674737338654227218470) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (node (lf 106113677910173) (lf 1008918473160097803) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8486367063997741006900) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 7231799293808627335180) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 15503515811) (lf 8043483061248158040088) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300426) (lf 1116992771199942710) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608413863) (lf 7305793440084505690132) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230220957885309074) (lf 918817891967762443) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449468967) (lf 1116976278525526040) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 8486511197877514797142) (lf 123709085556881) (lf 123709085556881)) (node (lf 7047094321) (lf 7674611231267590848538) (lf 7047094321) (lf 7047094321))) (node (node (lf 1286173) (lf 819754097288069172) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161174) (lf 8043591158634331406380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 8559982879317617229832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 972881984928333872) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106507) (lf 3350935) (lf 106507) (lf 106507)) (node (lf 8264866511433774596240) (lf 1117009263874179083) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 117111747289283) (lf 8043744285419708792884) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 8191075021639542636556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14026940557) (lf 3457393) (lf 14026940557) (lf 14026940557)) (node (lf 96768164659336) (lf 7084360455804573614104) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 963875880487796800) (lf 112713566560397) (lf 112713566560397)) (node (lf 860263) (lf 1071975468502990868) (lf 860263) (lf 860263))) (node (node (lf 118208171548823) (lf 774704900767711243) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288702993) (lf 7896017197248293535772) (lf 3288702993) (lf 3288702993)) (node (lf 14295916739) (lf 792710508083281932) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8191237162221244547104) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230805) (lf 1008905281906409524) (lf 121506572230805) (lf 121506572230805)) (node (lf 1405189058732671000) (lf 7896071249239915102252) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1117012018962530456) (lf 8191102041038283653128) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211535) (lf 972891881875308612) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 999917878491463760) (lf 1597573)) (node (lf 10805829787) (lf 1035927976698888203) (lf 10805829787) (lf 10805829787)) (node (lf 12953575607) (lf 8265105209906579554348) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 8781541966586139164680) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552966797) (lf 3440973) (lf 112711552966797) (lf 112711552966797)) (node (lf 8338730055520019054755) (lf 1117012562409111563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 8486367065097252634678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906660517) (lf 7674521155976508391444) (lf 15906660517) (lf 15906660517))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 7896071238244798824472) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 893005) (lf 972881983183503382) (lf 893005) (lf 893005))) (node (node (lf 88520954929301) (lf 1035913683047514123) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 9150449837458353291292) (lf 1466515) (lf 1466515)) (node (lf 972894631594852500) (lf 972854494452875272) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986667575) (lf 972891879727824932) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 53328528777241) (lf 105560230330379) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575905) (lf 7822239241346715402292) (lf 4362575905) (lf 4362575905)) (node (lf 6510338127) (lf 6124985642184786214924) (lf 6510338127) (lf 6510338127))) (node (node (lf 1187979) (lf 3440987) (lf 1187979) (lf 1187979)) (node (lf 99517413499013) (lf 1117019160754192486) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 7674584206371291693076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136283283) (lf 702645106632753163) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062946280693907596) (lf 8043744270026546003992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 981901274113589332) (lf 16040845519) (lf 16040845519)) (node (lf 7449927727) (lf 8560226081394077073430) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 963864887317676076) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 9150566931048665137180) (lf 4228309015) (lf 4228309015)) (node (lf 119311441649815) (lf 6124994647185017716744) (lf 119311441649815) (lf 119311441649815)) (node (lf 892989) (lf 8191291208715307974694) (lf 892989) (lf 892989)))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 123708011454623) (lf 112159246598220) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 7896125296833490157620) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 972859992279531532) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1140957193) (lf 3424615) (lf 1140957193) (lf 1140957193)) (node (lf 127005875298467) (lf 6641602569237720039448) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7674737328758622568468) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1237015) (lf 963853888912556043) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 7527046286976412385308) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 9150621006130030886998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657385142991847472) (lf 999917874867585050) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 15944730714125) (lf 864790088797028363) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362526773) (lf 9150395803058917769260) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 972865489569316872) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 8560181059691454447664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 3162439) (lf 1155211) (lf 1155211)) (node (lf 8265006124671490523280) (lf 1008923973335646294) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747289221) (lf 9150548929844295155764) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764496) (lf 8560081960708442816524) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 127555161342088) (lf 8043591147639215128600) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323589) (lf 981890278997311552) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908967) (lf 7231844335302459260950) (lf 1908967) (lf 1908967))) (node (node (lf 6715326495144419672198) (lf 810733704162213916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460911) (lf 810733701947621404) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1044923082332766240) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8560181050895361425440) (lf 1859763) (lf 1859763))) (node (node (lf 720662262378037388) (lf 98965107064884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752142506) (lf 864785693569187884) (lf 12752142506) (lf 12752142506)) (node (lf 52232909840411) (lf 7453250292487068925960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8781695121958818873412) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p44632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455405e512d869e44b28e7c103239547364408895923622528e5c08306b6036a26bc08509ad472607f8276a2af02f48ab816889b7021426d51c780ce0d7406d51c1842a01e48e051c58a6219828e1c3c32279470608691bf878645da3ffc7ff017946f602d819102d146ee38584caa373116c35451b7862e0de28d0c191234146d63fa80bca25f44bc16551b3832a44f2480c92112021dd28d7c05b235d46c63f48852a35f00ec0365161832203941a4913d80b61fb446488390592003c002913c8fdb016c3f6880d22c145568aa82ce90e723bc4395141817a450412851ada2b2204a8a2c015017a45143eb48439192210a8d5c0d90ac146a6032822f0b760602444c8771111205e46488168fef1fdc05e5147817a451c0e051a7a2f209228d2c10d02cd468e2b786370c090c1e03d8306a343016c072820d0492059c8cfd1591055467637e87b4a3371b5c24e51998f1a465e31c90bca32b09c43435193846a11328c8c7c1121a248448f518f882a11323f1c7e3115d46362b18668a31724bc45ec9211179243e488890e8ffb1ff405e51898a621a1a850c8b911ae24d2454c921115120f641e90a106f1461e484883522594616135844ea3071e5c31e87cea24b03cc892491d923a1f02495c92d125644228c0c53301b5459e0789166a2ff246441e517d850e1afc168517b921220d28bcc82b0fd324243f4517780ba02f48ab816ea2eb040433e827c8fe3246c3f850578eea1f0482b88fea2e745bc3e751718f0a44248b7c7c120ae24aa491c9230f8145b648d883ea2ab455441a516b84d611428b1c05f22c545a615c833ca2cf01fc02280a08ff31fe405e48839212220a8b2c8391192221a8b1c2870595426e22b85a9091d20260ca91288fb7011c84d47d580ba039c0ca80bd0fea1fe43ea87db0fca20248b0c06d0006059a428c91b10a1457e042915d8a5a036a8add1570179215e42b80bca2b3242440451579012455648487f890af1fec84c81668fbf1f7c42b512580fe07ec8924805923220128a9c05d007603940c8912980da02f489487e4902b23bc40a513988da1aba418d139106145461098166a29f018c039514d88860de28a5c9191061204648d881090ff246443f5149817a451e408914592361fda125c827049544de05e91370ff9450e05e9141a252209a89fc11102fd202e40588ef106d44f60b3806d2277201489cc9190fc944de16491358fbe20e2899c92f11cb2484472513181da0922897c839017a1f7c3fe512d850e0b22895c379017a213c894c9190fe9449e1788450a24b013405051238e061ed2890c93311ef1d6c3f0c7e111ed447e20a911d8f1a1f34822d0450f61446e15d83b0a23314ec33050bd8aa21bec85e51178c5a166a88ac5df0f6d444e14b82990f05432e31890ca8fc71f8c48a511180e206ea887c23f0cd144360bc83d8a2171e3c37c87b0a2131e343e751078e2e1f1242dc92110b5441611a8450a2071e6c24585aaa203036432f50ed8f8219ac876891ea1ff1e943db50fd8cd21e1c2b388d11156162287dc7a321f3179c3db50f78f321f3a87ac14321e143ce0a7859ca1e30e441d950ef8cce22a4876c921119d43ae1308145040143a62b985e1212318bc0a2859c90bb1f04848885ca1cf0e440a483b2a1cb188c3e250e38e66122c804490392061dd2870c81f1157244445550df8f421ed286ec8a7117724b445d50db917624b448550d984d61a1a86bc775117e244448150d58b56434e45388b3925a22ca868c40108060e7418950cf92222172866c631012a09a410150cb84ce025410150c98f3e431e0b285aca18b0d8c18950c38c5a1c9423e850aa1831f2c3ac90bf925624b447850bd8f6242ee3338563921e244446845598ab2031c2b150b98d5242de3e1859aa16b1e1c2b38586a167006c017848485270a4c1488404a163100420290af81060a441b28312a15b172c2e18122a1570ebc08a8152a0e3118483850a9810a14d423084daa14f067c0888152a14b3dec2538f82a14738942538e18a1432464427486f923221ba84fc0c701ae09da84ec06909321e9c24b509b80c603e40d58072910b221484cc8ef10151b5624c86cd8d9a1b543c1509787220ec284ac2250cb9424e06680d30065424648889228ba71e9c2e980690a6a1262847c0690a6a125a846c7a30cad41fe031810120fd422e29f80daa1131ddc3be85d4a10f089432c50858f421ee2841c0f90442069413b508181f2018c83fc1b100e541f60d685fa84ff0304067827a84f309fc0618278a0f71ca43e250798cee41de2988560a0eb035413d507386c21d22838c0850a6a134a2ecc5d90ef2174a837c5310ac2030c32e506d8baa174c3d3906aa0c3021422d9060a0d714bc32dc06908b2126232bc65b01ae195a834c52f0ac1419e11286770a621972832c0630a5e1262831c06301fa01ca830c4f10a5a134a82fc52f092d0ace16282b30065417631887c4a0b7130c38d860320b31f0445d9057925a247282ac71b09861c42829c723064641463e0884911f22492827c729209b18a43e2504b8f021de416e83d8a093130c30450478dc640f2822c90b208724b449550418aee15e4019503f8e420dd43b0503d852a0d8c170503b8c6e40e62b78602a06f1c7c273503586ea1c8419147b18f0a1ec2819c54d0aa234b2818c48b0969) (q (ReplayFast.packedGroup 6 0x2a52960c26904b2036a95fc413039e267a95ec375064d4aee09781eaa57301e403e861f0c4e2a549528a70a32346443d852b785220c4a957c07d00ee4aba95ad09713f54ace48788e6a5630e0422552af8a9e13aa956c07900ee103412081e8a5571894954c1cf0c2d4a9e3e6872f156d4a962b48608a547228441052a180be221c44191350ff2002c165529f80fa149443e529d80fe03cc06d50cb8c62432c06d807f04054a6e311861a91ff236c47f52478492491c047529980a2028a8eec22502024772442c05d0b522424442816ea52f20143f75295869610ec20e5293869610ec948c7fd251f21d420e528d8c56081a945c04501454a26329857b0c294a1e3948512a50b031c0628746a5070efc0b352818d2600ca93fc57b0c3e192c30a527d82fe061c2dd81bca4f703642ae52798d361e0a89bc07900be0d5410a91368dbf1b6436f8782a4ef18bc3e2446588ca118c3c1514780f60d448a3527587861fd440582c8a4e7117c24252718a5e1262937c1590c5e080a936c5730b3549ae14191af10620b22934c7770f69499e29e8498a4cb18c490552638782059a930c3c12259497e1de912ca3e701948f9525d8bfa071292dc62d0f89496610a81c0a4af10b41cb8404a4ab108c06d525386be08c48ef508b8462422a928c15502ba04541d8524f81f6453a926c111030d492e3598498a49306040178496a48f1fc441452458036453a921c53f244d490622c8496a1170db4845523f8782454491ec80b059d48ee1e09150a473139404852378c5a167291ac5cb092d48ce297855aa463230c301450381ee07f428180a2a45f1164916c5b7092d48ae22c8484a45316a40b7424b90fa092a913c36d0e91489622c849ea44714f432d4841a1362102910c22d243f04440bf521d90f61f0290dc53d01b54866896880b22a1485e10581d9242b00e48d3450181ee1404052430980f60c5c1428308a427066c0365211809247aa22fc45f08ba1e0a19cc04f0672142405251e586721f128e0c06d227645428dec5090f8946ee8b787caa36b247c8bec8d50ccd4586080855aa2ab228c48f51538ad211c42c3512f8092453a84dd17b225940de0c89150a06b06041edc7ab07a90f4e1e9877b07b524b62548fbe817b03bc05e4309868e0c22494c05f225d249e02f91548dab01a436a4925808e453a490c20d22a5174e2e985d4923701f48dd491986aa4702488c06122f92426291909a920f01a48f24903841a46f247cc20d22c101b602d806c838301e40e042c980be0b220e1c0790385071603c81c4811f01dc04744c980fa1322247c061091d0b3602f82cc85a3017c16842cb80be0b2a167c05f059d05be02e816e82d301740b4416b80ba05aa0b6c05d02d9059e02e8166898f01f4263409180ee0242477c54f206d0eb63c483ac8b1b1e1c2c6458b8f0e162a2c4c7870b110c2e03d830a899701f426545878f0e161a474c40b2069238e488890291bf244446f48b7922222da447c911111d235e4908906913b248444e48479242211a40ec92110391f6648487d890d3242443448039212200a43ec91923691f4e48c87d290f721f443d486390fa218a426c87d1099209643e882491ab235c46a48c391ae230a45cc8d7117122be46b88ae9147235c451489391ae224a411c8d71045238647c88e891b723e447048a191f22282448c8f911211f7649687dc919724b447148c9925a236a43bc877119521b6464886c918f23bc463486b91de21aa416c8ef10591f5e48d87d6905f246c41747c192521f0248fc9270f81241e48f87c0920b24943e04775920e1dd247fc9050ee91f7647f8774802b1f7400a47d98fb200523ebc7d700291f4e3e98014a34f039402d91a6a41f08541a8841ca25b017c8965151821a01748a850eb8c5e43aa8cdc52f233544563d19114a18b020c86250ab80a642aa82fc06920bd41a607e9068a0f3040483c44d3810a134a054c07f0151029603f80a4a08f019c82344d5810a135226cc08509b10b8603382e08627020c189449980d212620bfc06502fd06160328184830f01940c340a380fe028a050c07f0141029e03f80a6830701940c1418180ca06020eac08103a9126e034849a893b01a424e449780d2125a847c461211d48360259080a07b019c81e483d808a03c48a74309907a0c22905c7250f89469e8d3806ca27f0884032819f227d212647c8848a34b019411081a502fd21461a580eb08760de241cc3bd107120fe428883e8feb085402f83c3234902f605e86650fea2464413837504a14826010802f0931481e33e8560a40b089433a8276a40719d413c449f80d2127a900c2250cc147fe8ac8870a3fb197432f91fb8af6186a8d9c1010ab921d64648874a30f039c8d9483986aa017c10a91870839205e40b8838a3f30f0489e4835906a2424438489990ee22628fbc0810456477a8facbd7185a0fb45fc51f38442036a8f8c53f238d47be0b88122a3db012c83146018c02415a8f5c0f9229d02f6077851d017947a637b90c080e7018c03947fb8ff602f2039c5e500e5479e02f83c322a9479608191e38a5e036a8f0c56f20b5477e08191dd8a62036a8c3d18710e1476e02d9128a3b319d42eb51d780f645da8eac63d1aa122064088880a3a71694330519b80ce466a8cfd19f04a146ee22b91baa3a3359431e8d52a2ab) (ReplayFast.packedGroup 6 0x29c2961c325133e236455e85e90bde29c4095896a950f2a1c55bc63d0ace42d455b8666a56b15443374a95903a233a192c4e9064a2a5495a8aa70c7201f403c92e5117a233c99452b591b22af41928a95256a28f403c807d04d6178c2f48a8714e21e5c32192a5118624d48c787cea56b236455e807900fa4ad455385ef0bc617a44b58a8714e21e5c2b38643254a22fc46188b7126a16b43e7815f02ca105450f87a5072e0f5a95ac8d9157a01e403e863925ca22fc45e88ab116e233c3348667048a25ac2f685e714e22a1c2b490b5156f1e5c25085aa864b189419287c4939b0d94216432580ee01ec38b872725f6273447688e1156e2134499872f25860c9c192840f05424ad2961c8d9157a0dbc1ba8a3d0e0646ce22587b5082a1e2c3e64a5d8aea166a49dc461093113a68d9812500f201f403b893b154e4b0c2748a710c5a18bc3108a5d133e2a542a592e511822314450882509d61efc0f552c392764c1c553493b927601d499f9343139a4b0c209840b133e28f413593458d0e1a04228925308994d0e99f931f8e4e1f12961c8d9157a4b0c38187b8a5874cfc9618779263e1f142cd92fb14e223849a0c78712094cfe31384e914e14c9e2cd87790f6d4b0e961847d14e213a403e8077264e1f1299ec78726734cb42c652c388da29748d992c30b324ce43e252c394ba46cc236812500fa01dc538933d258613b299ec89f267722ac2c6533980fa01dc38b92fb25ee13b2983d3070f894cde48287e10ec14c9e27a85091d1146ce8d98aa7260e4c9c53884e90f894cd607b80a4a6671ddc35551b3a64e29c427491b30f894cc63bf86aea65b22bc48f51b3a64e29c4274807d00f24cb49528a9500ee1c5c3928a5d08e213b444f88ab216a2a1c325927f0cfe1a0429691b2a65b230447092b980fa01ec97c8ab689d3236455e84e9154e4ae431488bf14ba22ac238933089d3236455e807900fa01dc99692a5152a188c52e854b08e213a444f88ab266342d4543932f8f461eda996c07d00ee2304450932d152a188c52e854b08e213a2996c8bd119e4cae31c93298aa2199a993c07900fa01dc9918a95264e18b43138a5d154e152c97288c111424b0c27553278b3a1de446c87b715794c9631c8668a64718842ba859ca6430e44202460b8c86182a98ec567263322a42c352f98e324be298ac5750b414c0e03b807b2579236697a890d11ca236497dc07d00f61c5c97d48d9a5ea243445e88d9154e4ae43e252c785820ed2961c71b156d236697a890d117a227446c92c314e24c54963847114b94b1e98a846d00fa4bd448688bd00f2236444e92c314e24a9454a9307122a2354311931926062734963899f08224c72963c09f258d4c0e2079302a6334bd4486878511ae4c644e6931f8e3a2ada98cc07d25ea243445e807911b222749618a71254a2a5440e931f2632267a98fc07900ee07ac097931d93f64c6e16083b6a62b01f497a890d117a01e446c889d258629c49528a95260e4c548728a5ca633188c04f9317839e081298ad2f5121a227403e807726294b0e03c807d00ee4b0c9728a950c421684236847d14ba4c562a584e8a62711f42d05311913a233a987c71d123a232c388530d82f24c2e3d585daa6131eac1eb530780fa01ec38b872514ba2adc95792f725f14c162b9859ea60743c44fd5301917e15a423888ab0b0d4bfe48288e10e254bf63be86ab0d52015c22e8484a5e315cc2ce52d7871e0ed295fc47d0d5d2366092807900ee236455392bf0f7e4b5c0f5899f0c56441a96ec7ab02f20f5a96bc81b257e22ec46c8aa72572441a95fd2bf25ba2734978899f08224b5a978d2f111b22a9c975c62b0f894afe95f8a95024a1e1403c807d00ee4baa978d2bf152a04943c2807900fa01dc39389cd25ba4bae48e891f1176208c95281eb25d629c296ec413081e267c4fd92bf152a04940a792e314e14afe96e92f10f0a01f403d92bf123a232c97d52bfa5fa4bc446c8aa70c3e1e3403e807b156e1cbc97c88e112661f2c31a86170e4e4afc4e652fda5e2049403e807b0aca15d45388589115a238497dcab725f31cbc38852f18e2e4b7646c8aa725b7187c3e252d984d6113246cc1250f1a01e403b855111b229c49718a9525e24b7446788d1119a2074454890f208616343d8846d0de64b6c3df871703d64b644cf86350d52073c3e7877f082a100296dc8d914e2049496e88cf115216243b788e500fa01ec96d52dd824a154446c8a7125e24b8c54a807d00f6199c31a92f5121a207445488e50b121dbc96e92d980f201dc96c52f79196226a97ac78d25e71bec3d852f1a5c62a542b2857b0b122a1c976c8a90c7a4b9a46cc55111b215d49618a95117a18e4973c8cf0ccd23662a8812500f201dc97692e7133e08fc4b5814913f610440f5882511b2199c1f186350c7a287c54392ef8f5605e42f085d4a5db1544092807900ee4bb441288d90cdd4bb60f292eba5ce267a974c69500654b9e0a7814513f60fbc4b552e58c72181a961c07900fa15942ba92c2a5c701e403e92a525c315a445f92df9156162296ec7bf25b71c4c55b52d983d64aac4cf52d793f64b561609096a5a7188c90552d18a9e4b3e38f84eaa59b05342d052818d2a4a02965c8cb12394b262c48587024a11b4963c2070a2a08d42a1866ea58b15d430a52c38c12))) (q (ReplayFast.packedGroup 6 0x36caa33c0d3019e197c2dc91228cdb018c336806528ce51f606080d30ac13f2ea3e8fc91f761ad47e5547da8fa404435b9012a8fb1ae435f902ea8cf3cf40ca8e26a8c71ccc8134fbf8d66034c06880c100d2019c2b087491f7e401435f90268cdb1c0c3364a6f80ce0194a31466d94de19b2542d33f119929be2f385ed28ee437c5379467143929be86f9477019e034c2f3865f01a2019c032947f14de10b4790947d0f3a122c542547d882e28ea537c0cf01a6179c32f947f0bda1ed43bd878b0f4251f4542848b154a29bc33388cf089a22a413181ad224e26741d9812f13f12a1606780d30cbe019c53f8a850cce233482187cb0d7e1ad47e4547d882a5204245947d14fd5206a3e8aa4a8ff01a403380651e6a0f047dd547d8f1651eea3c87ce8cdb2594a3b894d28fa1ed43bd87a312ba19b420a947a8cdb259406780c1080211340df823504ee19b40e788cf12c222f48d1547d929a25944a9841728f743dca3cd17d126951de3d287b4a8cb519486454358322065c74f5433a86650d2a3ac6250f8951ce4b4848b12b951c60338065071e0f62a37c06500c651bc6e481931bb951be0ce81951e0551b639386b0a8cf28645099467142151ae034806728d31a4437654678ace440c333946591662332a31cfbf07823cf294ac20f252951861a48928a3f306548fc545f8efa1e0414f545d872e1002a2dc28328b30d5c1655457803e009401580312082167aa2ad09309312b3e56e8acf07da2b2aa29c0d7018e069c13e5451818e03143a5544f88b6134aa26c0a120ba0292a25c5ff03895126109810d02dd511e2be944588d21e0a0cfc19f0301510e1a782d0865f0d741979441852a0c4aa1fc21902dd50f631184cd251150ee24180530d5d50e613985570d054b069609428a86f23844605435927a25640978946a86750cc4bd812d131550ce095812913cd50c63c787b0a85f1c8c273542d8ae650ae3d58782a85318ac34154278af6185449d85daa84b088c9b254218e3218e4a10876f0ed6508e38691330f95508631c8719269e5042a0fc78d0f6150762099416a8371f0ca0cc2030402013405254178e460234a0ac905114213baa09c7ab0ba104fe1ca813f0769504631c8602a81f4554477540d8e5a1a2c386540b833a19baa04c5eb2645501e02880a8a80b112ca01c36f0eb54ef603f80830e4e4ef2a00c5ed0f6d4ffe138844ca7fb0f047d853fb8256449a9fcc62d24154fde3ce868b20ad4fd62a687589f5b021404086250c31395e7d68e5d09be395a7d6c4e109c63caa790cf2107823eb28a2c45722894fce2a791b4a7e34d9c33453efa65a449a9f6c5f30f6d4fae2f1932ea7d309c40db53e784e211429f2d0430f994f8e092858aa7c31dd44578586a7bf162445787748a2318c428853dd8efe0ec29edc1db03be19bc272858ca7af01fc04093d6a7b3189c2ee92f09d4b1f0441281ea9cdf020c7528e6f03b6077c7564e6f9d4a01fc0418e4103b239ba9ebc62b04d6080a9eac4c30e194f4e2618602a7a315a42c453c9810a020431093c8a79f1e7c0b2812b279b16b48698588a797218c458526f80fe009c00c808124de07fa9e4c5750c354f1e48293c58fc21d627a5c8f712093a9603f80830102398c7a581e11d494f0e965870ea78345bc3e653bf920a1f843ae53bd856a0d029ddc2ef08a14ee637993b785760bf29dac6390c0947ee042808123f54ece131844ca76301fc040862b04ca080a9d7c7e30b114eb60f081d91cd54eae4718930a7530dbc3ae52dfa5be248a9d3d32d0b0d4e9602880a4a7471da43b785aaa74305e42b9859b0baa175c29d865aa73f1c7439d88d7125e4e229cec29b053a1e0a9cdd03b0c6e22f44678668a39b01ec1a387fc8997148422b848f239a132a9ccc6750cbd4e5e29284570d7e123a9cac10d22ad4e4e26a84db2723188c0ae538f80fa148c43e538d86aa08743fc538b81ea0cbc05253898f2a1f329c3c4f50f894e1607f9383844a036a9c0c53d09394dfe297855ca6fb24ac485536f80ca4dba9bdc57b255143ce31585dd0ae643ca9bcd36501b60204202537789c2137c72353758eb64dce3f08912a6e3462c302536f80d217629b6c10101e63932762c349069a3b12796c4af1e594dae0298158a6d31b8c170536791aa247a9b2c08306ca036a9b1c109021a38e29b0c5050abd455e02e9156a6bf0c6c1438306a6bb1a5c9adc7a90f0520fe1a38379107e0c1a9acc2270232061a9abc5b726ab14ec24e493b8a6a24ea8adc20d22b605b29a9c70f26a3105418183fea69f230c49a88c111c21cbc38687690f954d361fd9256a6970cdc9a4c0f501494d1e20f839707fd4d16318809f040d4b0e9618450a68710fc553533fa0861f2a983c5ef0f75464e20a9192a5f709c43139344a587494c34352b984e2267a953c62b263d449e2b38588957b449c3dd4a3d8ace28f2553c63d23062a1e3348a7191aa24d251ed1830b1222ac4984a1f8bde18ac34049fb84c6267e1c0845092d7189c3e244e98c4e166a0aec57b0c2d055e0ae801b02ad0c9603b8079064a267c95c88ed11c2209449984e9081a104451e89fb07220ecc09281e5046a113420a841f143e1e6495348d98e5e1f32274d2b911d613a44118077064a267c03c81e903d6235445c88af11b22af49618aa7047e25ac2f685e7150e) (q (ReplayFast.packedGroup 6 0x103cab889cf039e4614555854f0cd608d4101833301263d547ab853726c1461631a87c30c9609ac54482030f2e0cdc3e78415230955beab588a10f121c5c482556d8a9e199aab5d56700f201f44b789b90f121f0c38b8077255e13ac55585432ada1a1c11a826b2ae226843e0882503d14c0eab389b90f861c5c03c807d00ee230446288a1104a4abc2758aab0a8655b4343823504d655ba4b7c7272ad6559c4b787890e2e273c8289302aad7559c51f496f881228fa452d551114a25bcab3957113721c5c4d08a3f2ad62aac95792a3255955ae4dc87c30e2e01e403e80772ada19fc3408543046a13ac95181e892df559c4dc84dd0f121f0c38b956b039e4decab086170c321e042c08401082a28fc5448a7309aa1024296879722e618f4555896f0cfd55aeab39575155626e43c487c30e2e01e403e8077153228fc2048905123e228446184eb254a150c539956b0cfd55d6ab389b90e2e4abc4508789147e102448249c580fa2a2481d8a98914b5544ab389b90e2e229455592af1136228482188bb2aea1c9c4e287c3039e4dec30b8781080210548c18a88938b1e2438b89c5081e24124e2c07900fa4b944e25575aace1e2438b9571120955ce1b7844eaae310444d048a5aaa2559c4dc87c30e2e01e403e80772ada19fc3408543046a09ac27588a5104a55be4d0841103d155b6ab389b90e2e55ac539896f80fa01dc2a6847109d6227c455858d216a04b454485e512dd55aeab385e90bd62b141f7896eaad301e403e9568aacf559c4dc55698aca15d43048a90aacf1c5c03e807700f64be447588a32acb1534275556384d650a2ab0c1cf2a39557e48288a109d526e63c4871700fa01ec393872514c226e4207955da5964be2aadd051064d55661cb83d4aaaf04b48935555846a554e1b78450a64f1f0c9935551aaa21c944f1555180fa01dc38b854d09d6226c46595471401553e3cb87caaa9b504c89f554b914623eaaa4c70121bd551e03e807b25f155161e98a24aa87064437752138782065408480392426059c05b80ad2a830b3c418806ca42700e44069099226a1fac16780af242554fe3c083d8aa7b0e44200553b830a49340de553981ee029aa9bc53906ce1d12a9ac283059154ce29f953184621972a21c287288554be029815aaa5b1c8460c552b8822104c5ef55298c4e1672a93c7ab0f52126a8f0c64323c1428e2548ff285170a2c8515525880a0cb485854bd9c5e0a2ea5e828aa233170c88c5523a23a25c2a90c80b02d9547e141835505914a2e078928aaa3b15d430b551b8f06117ca8cc699006541163c690450f95545e22c905eaa2b1b449335513852a4312a88c355077a249aa87c19d01ca01b2a86c5370c261972a85c08500ca0f441e491130f0611a40195509845a10b23a1c28f05c11d063a080d90e8546b68d681c4aa0f36d40ca8ea0aa0b012c8a7550388120e3482b54598d7e5162a80c631040d535603294d5094a12a479554ff8c5a1682a7ec5690b0d53ee2b285daa63315a498c54f98506518227ac0d3004a13d426a54f789162a929b3d3670cdd53d633985fd0cb153ce30981d48cf319e43e254f1841a03ac8ab524781c2491aa77c9eb091627e2a76c06500d2176406980cf26461972a75c21b29d316a40b44ff39fe612bc25890069fe73fb42598ff2a9cf034406087270711539610c86eea9c7009400b86230b261212a70c1e101c202421eec7ab07b952de01280170c4e52daa6fc6a929bb1df42d054db8c5a15cc2d054d99bb237742508ddaa9af01a403194d71c0e385c2568e1ca9af52c470884a11c51535603280631b86534e2508dc8a963129ca5854d1a6e61d62a67c021002e056c2f58152a99b0f0c47c54cb8e4a1572a64c6910d51531e39986c0a98b01a4032877d0eee176aa61c733082e4e223f1c7e30f6152a6a5484b4a9831e043bd85daa97f039c1a4887d22ae1f94001806ca97b12a42559020a9770a1c4945163869e458aa5cc0d3018213fc2ae53a18f564e82a5bc629090952d6008848ea96738842718d9ca747073ca2e4f75a7461b027b9c025002e1c942424f3d9ee612a47ba47dd89523cf2145d00309664032144c28b05121f72a58c4a31c1552be34886aaa95b1df43bb85d6a957008400b905d02a952a64498914a94f268c1208a42a387225441946ef86aa470a375c6ef0eee1baa7a7c62d25e139cea538f4f03be39caa53c1e103b2399aa52c61309ee07faa51c7730eda16aaa50c80502cd527e2b993138c5a4c4aa4ec7a728d54e563c687ca9b531ca404f85149b4f084c9ca4d959b2a36a46c781db1b4d3656a4e8d9503be374aa4ec1e103b2364aa4dc5511431526646a91270cd204947dfc235036519b633687030f6a3efca4a54978ace440a76bc069292e12a42578ed6a92f01a40318db1094236baa43c06500c6521aa4ac06900c6524c80884b31c35524e25484a71c6552463d187b4a91f04b42c6548d8aa22592a45c7a3265d519e06980cf00d2019432f94670cb94cbe03480650ae6175a7dfc0d3019e1e8c32f4a6f80c638b2336c66d0f6e19b499780d301821e843d285611f7e29bc50e54678af6175a997c0d3019e4cbc32f466da8ce19b2a43ce97290e0664a44c1931b49521e0328e9700c652166dd818f1b513a5e0ce819b032a3a5aa41c2d1101605baa40cdc90316) (ReplayFast.packedGroup 6 0x2ada04ac6232d0a13340e789b90c2e1df43c090b108021abc1b284f709020c4c101809500465092b57c77f21615ab61cb87a907b15aae2f387a30f714e9e3c393a6ad4f1e1cb53891eac4b4d1c20f96a2812b0254101962504095816b0283acad531eac0bc85d4ad4f22bcaab56a587da2f82b51d5132ab15a86120823d16015a7e02780a8994b0f8c6524be587c62f92b4ec2710d015a6e3bd87b4937318944dc569987c62fbaa22c46728895a5e48288e128195a561f18be2ab5706fc30b522f8e3a1c6c5e85185811a13b27abc413081a2f3a14dcf57230a25bca898085245e073c981820301b2035c26890930c2e0814868829b0ef205640cf82632b555a4e204840f17e95a461c683acad1f0e5c20f8400ad1b1ea4aac56738f82023441281ec9eaf00b40178f56ac7b023448f88a309d958a6b148c752ce633bab14d63d2c5159c61f69670ad170f7c66856899ae634141f68c8aad0f0f7c6565413a616504c0bc85faad0b160c0e98616ad07107c22556818a5a1352b3fc415089559f609792dea6bb0e5c9ae567b8c7a4fc2b3cc4610a6a1352b3bc781080159d61ef83ed197159ce1ef8cb8ace30f7c5c8566f87be332aaccd599146d59b609792e2acd718b4278852d0b3615dc2ba84daaa9b55342ec56698a5a1582b33c7a70de15996296867eacc709047c5566187de2c8ab2fc0852082166c2ce845b2cbb04f4019565b8de61ec2b2cc7970c8645cab2bc3ef16a1595626d852d0a29594e06b842caca3190c6ac45638cd2158c3d8564f8e5e190c8225635ac6a3432ac4ccff207633daac3d5892b0d593600d801f03aa035c26d52cd8c5a11fc96655c18b3616842f6811302a555eeabd8c58aac35584ae0964b94860f8c50556498f0a1e24502564781ae05fab22c8bd25cd590e017801f02b159063999012ac7f0fb41f78b1cac7b0fb41f18c96ac770f8c64d563987c2332ab11c0252c4558de1c08342ac6b0fac5ab5633abee3232b18c2b90d5d58be1f38c56ac5b232c478562b8f32105c3e65629989e0f9c61f5601ac023152b13c3e71885095612a80daac4b09840ac562381a6136a964c631121a245445488d5259158862b486312bae22fc45e88ab119e4b22b0fc9350f9558761f88b04ac371e8c2e855a18d161e54ad04f559eaa1d943b38713286e18227aac91d25fe22ec7aa51b988d246e2b0cc4f30f89585e3d483d4abcf31b4af38c72ac2b15a4aeb95fb117d584e5be840d18ad584639986f52239583e1eb960d844e04640ea560b882e312286bc68b21ad58261f68ceaac0f0a8435756058ee6162289cc2a12271580e0808560ac030f9c62255ff882210245cf55fd9702103462d55fb91560ea42c455f9abde35b2afbd421190d57d637e86912bc157ce38195f2a5c34b84aeb55f385721ac2a64c6fd299157c62a89366abdf4164aeb55ed837e1054471838b080157ae47288f30eb1404e3219012abd31e5439987caabcf508463755e5a1be323aaf1c42b07ad57863d086e6a027122c80955df8e663522aeec35523f1576e31c863d1a695766233802f0f46176ca23839702fd575e2b49410a1b715a4a0890db283d5756019839f297b15fc3c1428b851652f2ae8c5692ba24a92ae9d4112ba343742c355cf8c86355aae6c57f02f64c2aae5cd730c7235b2ae4c77b0801571e8219360ab8b0fb467644f989f21f12a9dd53b0375570e1c28342ab830fb4adfc3df14494876204921d0889531ea6389dcab7b158c33755a1ab421c52addc48b0d811c56345873b0e2956e631e86688e0b1c143e555b785221abaadac8af122a507aad9c8af0f2224543d855b18e5e4472ad7c3df199d55ae1f6956aab5b0fb467b55ab87b210b2ad4d18318f9569e97c872f11c224cc3e655a58902568e16186aeab43238c473559f8f0a1e1c63a559d8e664e22acdc21f01b556661f68ab0ab2f35ccacac3ed1a09564e1f18ccea2b701748ad55918d724112ac7cb1f09162c92ac6c24126cd562e46b890d283d4b2e97c87192595562620884091739561e5bf840d18b1561612081e6930b26144ee840d12f5261620884091309560e1228acaab0309043378a9503cd55fe09782411d6d55f6089815aaaf70f9c6245579991e31f42a890e2aaef04bcabaca7507c62842ab8ceb71dd61994779556f960e2bdc1f38af49d4b1e1c208812f1d4955ae1f18ca0aacf0d9c3a3556193ba2814a63c3e713ad49f6117927ca28f08548a354b18f2a531a9c6c05f27194e862f093a0a29b03ac8a648858436221293ac35524e9461e1a49186a147150c851544b895652c2a10c72f28414f3e10b944aa69f1c649a74a1f84ca287a91cc0e324714dfe081937ea733159c9e752af844a4e62941c2192505182e2b7860aa42f1c7c9574197832e485a48dc521123524461a989109213018448449cf8c4a273aa86c6212ac153ce115950ca9db08aca7954e1a7b253b2a45c03f29c136a63188da8833f08840cf537b8e3250329b4c36b26d14d8620b90f6a60718949bd52a98bbe522a281c04d0a0525be4b79185014948be26b84d508ce4aa28c2c01d003e3d5e18980d909a93d563b78608939f073c30c49b9839e185c3c0840492df0314063831300621352452c53b245d0cceaa889b90f8601e403e807b2ace229431a896f2606181c54c956b1136228482188d32ade)))) (q (q (ReplayFast.packedGroup 6 0x35946188569081e1c849188923123a356445588bb254a06fca2695931ae61e8c2e885e70b1204b45a85593897e359420787890e42247445d92a5037e5654a8dd68f2b2551363be878108ce42c426c87250d5d2ed6019839d2a352bc6a078ba28ae32bc42b8950d2e7618842ba86170f1212fca268bb508da11f422d96791fa613542ac8539281e34ccb0d95f50aa234748718d2e976b15c4a8686210aea185c578944d2e7606fc3c484bf0b42166c09295c11fa6247c41188a311aa2ed40f3823f2dda5bd4b9e8c38addb34cc2f68b34976b2e8c5e5854f0bbe199c31e8bb4ab8315c4310920aa21f18f4887544dae7606fc31085750f1212fc6b9944d0e4a11f4ae096ed0e061ac2578c5712a1a1884b428af11fa65d2eb9d9656ade7107c22655bd835a1132a26cfd32de52bc6b9d8085099e5134310857508fa166c2d087252cae1c845b5878d2e965bb402681470d62145457886f30a8608fcade87b0ae971e340a985e1217a18f461156578f12518e37d958aa78b15449e2544d8c4215d423e85a11552513401981472cad513639286951a130abc95f45719a1215c423e901388b613622b8d0a9097e404ca2684d709b2036428b852d0a7200c423387890ae235b46158fd32bea586c2078d691aa64cfe48e91478f2a1ccc31e933e8ae30c4c3c48fd30ae2103c6068c392a92153c31c946318693f4e38f8721181915c648e9043117640ec2b895f52c363574560c6392bd115c648f88a3123a22ec61c8ac11a66153c31c941125ca13ac7e9876b0ae2022c046914722e55136809872521521e24a268d6d18565324390840f1ad224743ca873320861f2c31e8d532c8315ccb0d544d8c5a1c94854944d0b420494b208721081e5d2ab20cc392992586c3a08c352c82308aba5c789123a22ec49190cf0e4a12fca088773075a0a84ac492beae9316acb28c8b7117d513631687250efa15dc35784db018e14b428a804f2899404e8548789097e35946188d730e42103c80984d908ce586c6ac92318ade247c3219230a02730c43908d6521521c94a648d6f0e82235c399892f202657a4b0d9650a02753246b7857320263562b26c1bf2d1d4e1e9a3841f028a544c2d087792ab134269c38789097e34249fc84d709b203640188313268e0f8c1f78cab17de332458b854f0e3e103c48f88a3118613ac81d808d198243a45c755898c5a11f42d087252c461dfc34a84692e1a136c08980d70a5a4b340ea4d09a70e12fcba18d0909b211a41f6956b19c20e5ca16871f2b113426ba1872508fa593426d84690d521bcc37f83ed17fe342439096c18f1e4642b26c47d0c5a1c9406c80c701ae14b497083890a2a0fb41f7956b164e0e5c82e944d04f6459cb2682bd009a0bdc0d983cb080d4e1eaca97490c5a4e1cb6084db08ce16842cd83e307de333c5a89347083e068ca8983d2ad83035cb6085a107c60fbc6678b512d1e04e40a281d4ad831de43c083e3199e4d1c20f96c0ae93135c26c80d900620c4c9a39592ae8f18e48b9574587de2c9aba1c409081e2ffaac4c78907da247445d9588ae8305142d1573f999e0f845a8573d8bda2bc2b9dc4112e73103c5b556f39a562f0cb798c30ae6f103c5fe5735881e2feab99c4172305586e2ef961aae6318f4b71572f9a020fac5a6572d83de1132b95c4112e53103c5b65727828a17e2b92cccb082e3402b91d6a307fd5c86204840f18015c7e3d486990f055c7621690d0ad175a2c683571b8c8618e46ad566facde3402b8cc3f116055c5e58183f118ad5c1e3be87792e0d5c5662b840b17b55c4e5ec840b18a95c4623f8514a59b18b404292cd0066116c28a970f83ea1682b86c40508020d94189570b87da0f8c1f78b08ae130e5ca16570785be1bc28c8c78523215c1620a8402ae070f8465656f588265bd2b80c12503d55bfe2f592faadfb1a5415786aaadf70f7c5f856f98f4e1e0ab79c91f011a208c45196f2adef0fa461d56f5811a5bce27681eb08da04942d056f1a81a35c2b77c7a92a355bb6310857500ae014c2d055c5ab8a31ca899c73b281a44cc9c456eb872e1e943c152e1a5c20c4ab73cc6d17a631bc638871d2dcd5ba606d831308460ffab73c6392dc542ee85d941eadcb0e5c20356e3a81a44ccb6f55d988ce57627abcf5716b2102c5b84b5d881210442078b5cac431e1c6158c3117fe575c2049058ac3b1e1c6068d2b1a4a103caf755d9abb2179c2e855b784ca587462c52e18d2a56da86dc78d0ad21e1c25f95d721b64b84b1088bf0de60e9427b88e32d9f1a2435456c78ad21e1c345873b0f2a5034b6388e7125e238cb6787ccadc30fb468156c78d1615a43c388bd11ca240495296c70e295b763c3870523ea103c38e890507da2384b6e56df8e761e543e556dda81a33f2b6dc569274d5b661f18beaadaf0f8c662477587c62fa2382c5690f1a1e1caeb863925c25b4446183a5126a1c143ba56d5883e5a3616e968cada70e9482b56d18f0e575cb0a9058ad9f10541c583fead9b03640188312ad9730ac9708c30ad8f0c0cb6356c9837e100ab63c1bf07161012b62c5a91ca15b0e1cb9347083e1e94b60d51307a95afe31e87caad7b1e941ea56bb87da2e42b5cc8c912155ade48988db0d815ad634595bb8e7656ea974c6b10d56120497456b387c632cab58c24526cd2ade46a88b9115e) (q (ReplayFast.packedGroup 6 0x48c41ff4d098c5e3424204840f17f60f8c1f78beb270e2bb2684c78d05361e24af78d0907c6241448e88e1208622ec39793950f9a190c20a95f51952130c9ed55f5a68e0c0ca8990552ab21eac68c4d098c5e1c94289807f01360f8c1f795f514322c4c0a285a10efa342482055f5ad1e4d1c20f81f125c20d6c22455ef8f120fbc1f68b2321d21cbc48e8cf32086190c9ca4bc78f1218bc6188d65081e1c84aaf8d73178e11b423e8d2b0ab21534a0a87c50d421a9caf78fa10c8644546ac55ef8e42103c3c4831f266e1ed437b87a11add56561cf8782978f30c4390840f0f1218bcac98d590c861e5c2b78bc71a0a5b0c667838d123a45cc82b90431176105434495e90f9618146b7872b037e1bf43d086e92a26100a5e3c62f2b2635643cb864318621c8448e904326c245cc5e38cceab2715cc2ef859aaabf30c439094db881e595aa06c7330dea1d62966d68b07c60fb464e51d58dda1ba486dc53d092d0a6e042829b0a6e53cc32e8cc781aa08c4868429b87420a6a5e3c4152b810a6e14d84bf2a1a42a45e38cc721b6590493284d70a7257d4a108c1d18521c64b9850db998e2f1ca86829b23aa30b48fa90db0ee9475625f9420998f2f1ca8690a905361e2425f840f0e3a4754966964124ca135c29c95f52822241448e88e1208650346638d510e5e1e64b5f52cd85362f1c8ea950d0e3a103c3178789097e24143e088e10fc2218ca08872f25964b3438684d90d121dc4233845b0b4204941d682a1062e1ab4379875aa823247445d890511c218e49729411037e1dbc3b5871322e64f161819704a59b1cbc392847d259a1abc35482a10de6557c87494db024a564c1c683ad278a217aac9cccb07de2c42aafd2cd0e4a11f435486f30e5e557c3cc83e31aaa18f42a890c0aabf332c65d863d20894756a8683970e3a103c3178789097e1f1439284d709b20364018846708d20c4c9ae87832e120ffc3c58415226645cc31c91d4978f5434854829b097e2f1c86d955f17d6309c1f18c332c82562660f95858ade190c9a78602aabf543414d8bc721b642a43c484bf081e1c74482891d11c2410c45d955f2c825524a0693db0e5e358c6ab87992acb190c3e5555f8f12247445d9043120a238431784bf27b6557c26c846708b616840a283e307c22d4aaafc4bf0e4a11f496683e30d521bfcb7853dba7b63312a26c3ef16254ce6b6b8d66a1b74d1c86d84d72d9a1362966c77d2b11436e23e87252c465a3c9a381cb25c2031406c831109b6119c2b092cc978f5434b11862f0f1212fc99c8bfb08121c6490584d90062007c23384692cbe241448e90db0bbe238482188bb2dd62f1a99cd50d0f1212fc207871d120a2474470904311764ce467d93db8e5e4be45d1870d060610543b78403037e182299cc4bf081e1e2438e890511c2543448e88bb208642a431790db2c824ce45e3d2f917460c0c20a96c9178d4ce625f95c1246310545d150db87be1e2448288e1097e1f1439284d908ce0fb4b78935d19a134761cb9722978f105c662860b19792eb62f6974097471cbc38687690f992bc620f93470f565a8a35dc701210915c6092823504010a6e14d973b0d7611b42b88789097e2e8c7e98bc7175a12fc3c48fd32e762bc40979338978f30c45e1963d1a552e8e35d87252c310a6e35d845b0ae2499414d4ac18ad2574a14dc4d90c4a0a6c4dc46bba1b65cec2b88789097e2b0435d8fd3175a5d2c7e9973b0f1212fc491891f1156228c5e38ba3025e513489396c32c4232ac68e90fb07c22cd25d1cba308e22bc290ec63d0ccd2f1eb9d878911ae23cc48f88d51146208c49188ab2cf212fc5e3812f246209041ef958503da06fc90e93db181948763c48375011a4874655952d882a5172918cbff24623382a26cc391a6648c62a7808d09d52f1e5b58b9d17962e8c1ba854f0eba1cac39995f5178d2eb67e98c191a262eb42a7808d2abd1aee96986ba977b0dd43ae4ac18d76436cb9d8789097e30c45e18721123e228c9698d2b011a559235dd0db0ae212fc8548ac109ae13647e980d70a5a14e401781d5177a48c4b0d968f0d7548c67e984bf2b2a51325decfd32e761e246a28d65178615a4b3e4ac1897e2b04a96872116d604bcb654ac18e4a48c4854973b0f1212fcba59593158257e4b6195ef177a332409789231156449c1f0961d9aa643ec5a555ef8f1212fcaf74ac19a9a2b04a648740ab275cec3c4961d2b2657e2b0ecd4d2b275324ac95231ae761e246a28d6518622f0c2b487212cf9436e2b890db012b18944dc829b0e4a025286dc571097e42a491890db24ca135c26c8fd301b214b429c80310626586c9a386bb8f122b04b0e854f2c42103c6158c3917de15a431c95d72bea0e343cc9005204e22fc61a86bb11c55886238940e95831e2460c8ac1081e45bab0dd0a9097e5d0c3c4891d20862b04afc95f52b252b066a695f5158158563908c38ab830e5c3d29722ab275d0c3c4891d11ae410c45d88f315825884aeb8d6919fe1ccc1ba85510eb92b0669f8ac11a91436e2b892312b26436cacac4bf09ae13647e980d900620c4c9a383e3196e5b4466450db897e565439296572a5a1c8486d8c2aab2b103c60c96151855564e2b89231097e564c3188fd32899564e2b89231097e1f1438b944d87da33b4b688cfea46342a43c484bf1a8a) (ReplayFast.packedGroup 6 0x247445d90488137026c2ba862f039e186ca868537153616840a693c9198e197c2cd85b914aa5c341cb813d2b2643a431a89cb152e46cc6978033099e2eb47e9840f1a1241be5f8854f1aa71cbc3cc8d529fa71e249f99703166d2eb68d98789175934be5128c0587c225c2554c72f0a9e5b2a495d70d0efe1c9426786a900661bcc068941f21a2242c20a892a939718bc04d950d0aea073c30d85372792331c32f8a9b2b2643a44e54a9b88fa293e22d84d49397166c2dc8a552e1a0e5c2c88b5307c233422c8c3e328990a6e32b862f1536564a04dc29b0b22272c31a878901362a6c5278c05136e597468496a30a962aa46164d098f12303c2079033236930163c489b72da22eb66998c390a962aa620791b4949f164404d8a9b0c6a293c5548d6715e31cbc556c6fb20892aa6527829b0b22272c4db809b153611b46848a529537120c23d86570ae618d4317908d0cda177c2ce813d14aa00cc84980c90cb929561ce86950f05294e3c48d2d1866130c207854d22aa50ba527c29b0b22272c4db809b090611ec32b85730c6a1e243178a4f155230c4556908d0bbe103c2ce891d027a410c5da95e91add026e14d85911396195c2d286350c5e564c529809b136e2a6cb2e8c2d081e295254dc9b7152e34bc20796a3181d2a5e3c690bc8137294c31785910cae564c14d89cb01363424afc840f1865294e2c886570c5e564c14d89cb149e26dcb688d6d1872103c6974a4faabe35ca4e5d06f2185271e2f687ba938718bc5d649bb8de6437a2c8d6150b2126de38c8fd28b232bc423e89cb0f125b3454b8559136e26ec2a585910812103c4e38bf9138630b4b6196210e5e2fa460e87990c7a354a2c8c9bb123e23542a586670c7a26ec48287e1090611ec236862f282a4d9c04382350406081c04081cb0b22165c397875920461bcc3a08a4f0f4251ac5da4a4f953a35543d38bb49377120c23d847d1a4e293c52996210e5e154468b863d204e407c3a0858f0d221e84aca8bb4936f11f43c486391536103ca10872f0986303c4dd89b72c421544602932b8f2e354ea3c87ca9537247c46a932a952f5b34578847d13961e24b648d6d1a4a30ac54b8a9b2c42153c2078d532daf5b5c48f56c98f1218bc31c96c9123e5cc646a9328acbb1cbc2a8965cae47247482196f58e5e4e52b68c789233230ac2079462ad231a2c39d935327112bc657896158c5e441a8d9c7192c294326864871b0e3a303a864cc390e4634ca578d6d1139618bc8648af10812103c6158bf9185a5b0c3e2959317d21c9460e8799180e18f439787cb0a9e51e2578d0c92da2272c3c4862f24ca5bd43978a550c7a1e5c8dd4a558c5e1e24b7a872f14aa564c68b8c1d0a9e241448e87e120861d643ae86f306de0dd48d98cf094ab1e243178c2d15422a746938d55120a1f042a785730fc2218c3ae85a10eb20dd4092814d0de6340452a86ad15e20a84b488ccaadeb35b46929593123e153c6a996d791aa4872864d6d113960a6c3c4862f0c7234bc204840f2d925b5c39794210986303c5f995932d8630145f187970ade0e343e5892f1262240445b868b2192302c57296f18f425002b6bc62f24155b262078c390f8a1c94606854f2a921d0461a87330ab2409a697c6390f12241448e891f11c2410c45d88d52dae34bc39787cb0fa21da43b584150e1e181418196c89a5f1e2448f88d5123a410c31c95e92ada34bab76c6fd0f7134be69995491a5d5b5e86185430ccd5b4631791072d9b272c93291992cae103c6158c070e5e153cb668c1d21d20fbc57556cd8c7a5b2ea3c9394ad5f152c80c56a389865082b2fc78d0e661bd486055c18f520b745e3c6910dfe1ba2549cc2b0e463492547c63d19e1272e3178bc70e32272c5498a8f0e5e026c23e8d210a9a59746b396211a9e57043cb8cfb2d861f1466286a12cbe23c4821967d8f9a10541f0844d04c62d1ab2fc7590dee437c6b1565d8df6588e3ac8a5991ea243ca0f409b8e5e309c38c829b0c5e026c6908a591ace564cae08cfb2d863314b2e85a30bda588ab2ec1452c470f845a355c1ab8257d61ef8cc4ab83309c1ba8d4f0f2e570420a95898f9a24cc3f093398a9a1d7252cc719184e1cbc207878907da33ec48288e12dae4d1c18195130e1e0ca434587a91ac50ca620f95588137103c5478a930c5e1c9486185130a86021c04d8a55257e1aa415086f30eb223cc423832b06520dd41818cfb268e1c0c99c4a558c5e1df434a86932cba16824e5cbc705363424ac4847d0ab2295420789c9139630cc60496210986153460f864320312956ac4847d178e342438c87890e5e241448e88e1208622ec82a8d2d14aa2964afa9621890611ec31785732c82177c978813d2c361e8c019839d0f05586e34a869128a956265e38d090c5e4994afc840f18663024ac984c32b1157e638c87890c5e1cbc482891d11c2410c45d90551a5a564cafacd192a9f190caa750558e5e130c82a8ba30e1a0c0c20a876f080606fc82455ef99be58ac65453db8f4a17b43dc538b8d525abc35853878a661582684c7191a1211b423e8483270e103c604872f0986153437d84e72a961d629c3c7190f120f8c1f795ef270e130c9188905123a0e5c470904311764f6a9c3c62f19522cc49a3841f028a098c103938b089148c626192cb120a247418188e12086))) (q (q (ReplayFast.packedGroup 6 0x42c4b86801d00620c4424292e10d5a1f0c379975d0ad24d6c0928588a6b7080410280f301490f7648f88c3115e0e5c0df83fd276a349c680854b08e25ac485a8b4d1aaa05e41ee5319a1921e2448f88c3072e10141ff81bf082a4ed4693975b08e207cc2b293a694a743246968d7308e2294a97ed0c90f1235046a38d4d1836345420795f6836b06d4918d3472a265a3c0e581c7083e55641e987ab276606028fac56920914376397875897eb4b841898705803a00c424245c58b8a1e0a0dac789072e499404d81b50e2e5dac38283ed24622fd48cc847119b92fd69d3935b03ef15940f941b58f120e5c932809b036a11b40fb870507da47d437992fd17ea07cc0df931926b62a4ca7e90dd27694d6e46b96db121a442c67e531993ca5b6c67d51f5a83e562c48693191525339e3b593a697eb5d5c85886aa83ef1e24932809b2d260fb46748ced19ce2fd466c84c30e3a50420f9c69126b506d61cb9265036a07dc8fa86f303e547d68fa8691057a1aba382c40f08123f4cba18bf317f2130c3824a9395261c6c38e8c06a76b15a49da49e593ca1c6c38e8c0893cb34ac3918c3083ef1e2404d9693136e5da20f9c2bd0d6106d61cb89e524ca026c2ac87c52eda557c34a86932eae51acb6481f703e6195c2f8806300ca5664ab881b5025a0fb44a9555f8d521bcc37f91f587da26dcacb840f1fa65d0cb6e955f23e9565e3c4958aa4631e24acb8cdf246233eabb6c9b72ed71e24b49976987da33b4673923119b15d9e2388d24aecb1bec8c85763ae42316c2058bdeaec31c848c8575f8d2a0abc357575da3661e246b68c2d0e5e154420793c6aeb71e246b68c2d1ad65d66207939ea8d7072c0e381cf01021a54349909328d65b22836d13f20d95d5e3bf86952e195d566b385691a8d5d4e2c58d46aadf51e4ab74cc78192331aba7c5370cbd55e6b2a83fea9a30f8c4a649f784024d640db49f380ca018c0dc49e5810200a4b86429b87c6286204dc321053611f4a68855908f65d3c26c8483013655e42b985df25521e8c52a96c913ee280c4f289f30aa25ba62619016aaf30a6c23e862f29a21564ba7848308f6026c32b96e92c661544336901f0b1e165cb2396c914aa1e843a0849b204e1cbcabc57518c5e05142f6859d0ef25002a68c32105365d3ca6849f793ee27d4b64574f8c5e15d4a8681cf0c3614dc54d54d181360a6c23e94d0ae9b18e46425645a34618dcb22574197a2102c626573b97ae102c629573597aa102c628572d8d161cb438757278f261e4462050eb960e312c1f28c5a9257166cb9385a08537026c317829b0aea4f24a8681cf0b36168431a861b198e04f40a6814f0a6e197cac985b70b722954b86877f072e24ac4db8fe121d61bcca6297178df61bdc64854c58dda1b9c16d8746a1d7154480c974118961cbc3cc90c0a0332a5c6494fe1991a1beca62492bae1a133cb2a892b14090a6e14d83218722053c1d9429bae5a43ac04d862f2b264994b7496330cda26dc4e1829b0ab25c5c2d0814d0aa23fe43338d87094612c446790051c4e235c838883d229e03ec80c8e8f1fc2138c1908bd0ae2f1bcc3be87810d5a42c40409716ae5b026c31790eb2b264994b749633053615643818551204958ce31e863918ed43ae04d862f21d615cc2d0814f24ca5346b1986fb136e53144db94d12c9f1cbca0f9045122618e43f08c612b53152c3ac54d18f1a465c64254c598c6322c397941f0a9a5342a35c65d298949be5ee840b18b143ae31790eb028a593c87581450c5e5d3404d90eb029e499493795a9037e1bcc200841528d55ba66408c7918c6322cac2c4c32b09593e3c0974cabef130ca0855a98efa49bc35681bf216151aeb19964f283e242c82195b12b5149be87587810efa1de42b2809b029e4994ba895f724de51aca0f86f30d5a42c4040910b2ea65c5aa35d7512e9e1054b968400a4df026c93290eb029e1594ba895f70f0a26dcb9d890d028a49bc3be87792e6a1ab4b74946b2e2d5d4ea3589f8aea3320463c8c6319165d442618643269d5d466408c632092322a875c62f0b4643ac2fc5717855e5d42b74d10b2e2d43ae31785a10aee1e043be964724ca195c2ac87c521d6098c10396e90d5a013c9a58450add3136437f96e8ae9f242c821890d117a56a4ba7918318ed5d3e8d1904918bd5ba63a0849b0a8211342288421269603d400e80172dd143ae31792650b421e0487581bf01365d3c87397532bef324c6438c69098657daba9c565136e1e14b9d890d25e95d4615e9040ae9f439cb2786fb191958ce6498c8718d2130cb1957358de65cd2ba6c5f90b355d2e9ac81b2ac9f320463c8c8b2c9e3232ba0c72f20895cd63c2941f121a22f4b9d9735245e5cf63918c66ae7722f446b973508163164626904918a55cd65ee8bd120922f5ab68ca9b0c355b36200840301065952b65c0810106100a937c0bf019209f493756c9acaa00cc0e5970cacbb031c9d24a5394a6359ab2ac39d073e00cab23c08100fe0812b10c27d040551e6afc9478ac2b42a426b96470bb557e6217970b07be0fac58c5479ae1651e465155958aa240fa875c1450c5e0814b8690eb003a0292aafc4c317e551e61f08b28a89b5954289542f8a5a136a591cb2316260fac64e508d86b60c4a591c3df07c22c8a7e9c4092e6934266628ca91397) (ReplayFast.packedGroup 6 0x1e2446b892f198a1e643e687b5082a5722687c09b155206d419392651a12465c397878913ca235c49796c31a1e32a43cc8a230f9a18d420a8095080634841818d3b0bfe4b2a8cec5650c35465e4f287891862103c46b892f0f6a1dec3d084011ade454e20a959c9a8b23244784327a4ca27947e981b50f12026c1938d0911ae247c48e892f1186232c6a280950c6a1cbc829c7cb0fa21da420a91969a8b279404d872f1a8a57bc82a951a9a8b5d5c1cb8d2ba1625c3438286ac9a131c0c5544327a4ca27947e981b52eae1e24554809b186234ac68288d70f82248c497884d11560dd46848327012a18d4af493611ade333c3d0839708025c3420a92570fa10c9e6188d0506ea026c6a28d2b13ca3f4cbab87891aca15a48a9830320a60c9c15080870d561ab43e1846d27c608128a9cd05080a0e5cad74d098de6337e2a69336836b1e24554809b037e073c0da96c324ca279466f8d0922a6103c6048c2717d6130c1c683dd2a9230ba8a9c1bf0f12235c4978d3b198a1e64397967c9a771e2448f88c3124622ac2b490490c0a190c68c90fb2a5934263c48c15081e235c48f891d125e230c4658d3a99bf1e246a28d65186215a4207891f118618143218d5921f65cfa0dac1cf037e1e24554809b1fa649944f288d7123e2474479892f1186232c8a98d3b19be06d46138cfb1a420dd43979338836b1e941cb87890ad2412460481b5233a34a266fcfd319be57d467d4cdf8f12247c46188d7125e15a495290490c0a342466f95ef0f8e4c62a96c569209216240968b309a7734ec82a8d0ea2a735143c48fd313ca248c4558d6522a634aaa8dccfb2c563312a81c46d2db54c663849502a4af1cac3998d6f0dfa0b7c3744aa9802a073c04d926509822aa46468c690a9e324c04a863524ae5a3c6a98c4aa4af026c2608aa917be3234acf955f0816316a554caa90136005426080950c6a4064b7a906fae6224d27f0c41527652eb66638203283601fc06280c721a2495c4b791fc9553499426089b71fc11306932809b002a073c98c968f012a18d4554951b0982103c61c906f181d13063c489b711ae24bc5d684c114471cbc3cc87ca8983247446588d7125e23cc6568a2317e2289c2a7872f21da1f443e5875d041e1da41bb929309821c32a8dc789136e30cc6b98cd1081e1e6439791ba9553026c00a81cf2632025431a968f24ca546ca96840f2d320f8c5548be2aa5b073c3c489b70c4a4fc411a82010406013405280f508a1546e00a81cf26325a3ca8d840f2db1546e00a81cf013649944db93190f12025431a97232a354c663c493192e4254b4aafd2652192026c00a80950c6a235c467955f2ada338aaafc6250f8a073c6638635219255c4aaf854f21da08d4a0d80bf018a5c72aafccad082e557aab8c1cf0c6a43241cb8401082a4fccaafcd330e5e556646b892f0fa154b698c972124ca43243c48d0711ae24bc04d80151ae6073c04a86350e5e4d843e8952d19a151ae29b84d497eb1014200836517e94d4e23890b4a633026c00a80950c6a499454b9318812b073c31280950c314c664f28fd32cad465e20183030e1d44e6a06905ba6e6442a691c12d27a132ae1ef8cf8994b301c0da8d2297cb0a4484648938d221ab23bac4e10eb90f762b496c7060656820dad39f0e761a2c9a94015a4ca0054917809b036a1dd41ee8c6918ea321c64981f78ad207da1eec01524ca026c0da8775245e0f744498c850df6593a449d22f1126294e2b484710a9604c4a7e84c311525d349734893987a1e4c8cb43dd802a49941ee477598c631146468c6f190211c43c994fd0d1b22bc300c91525e500560da9265002904c6238854b026107de238854b098604c62c384e7011722844564015813607dc00a808b081e04c46168c39181e15ae2b484c308e2574a098c40f0eea04c42b486392bf62344ab64131881e5a52045c78903ae1a34864891f1126228c45788d50c02332c6b68c2d1a4e11c42a58ab7274e16349b394150cce139c2b5812d026208d404585230c820f7c68091a70492113425b882b082a220c9cf848e8c031e2448e9043123e230c9da860108e25b6a300c7891a6632b4a0887990c720e34300868f8e121f2a346d65707c600fe01f87230e362fba276c689227100fe655871d17c5005604d81f703ae279400a840f2db230ca00ac789123e228c45788c317ca33446968ab3155e5d546b38d7314a60e34238879920b6415c26184ed2ea6085c347868d007e049c0e0881500292f963c4891f115e0f8c6549153198907de0fb8be519620f8c6a04be598ba32942078be5183532963c48ca51a9a57dc68a4ca58f1232941f195f7196d317662e87230e36306262ecd130e3a300a0fbd6b31a8d06d604d81b524ca0f7462e959f03ee4c64918973aa633567c0fb9319117e4ed40df968f24de5d0426195d6a633567c0fb88ab29fa48c4238974083ef48bc1cb891f11ae22bc461890d263207dc6435319a45e15a49da96db0b1206fc236812525fb5d5c858970d0d5e00743e1935a83ef3184238910b274e07dc641522fa45e5cf45ee4c5d98c6320464589e5098611c4b6d95d12c9a5c4a1eec09b18ba31b463984c32bcd06d693281b507b94b862b4860494a734b4baa8d67209235ca1eed23101364bf48648789072e5c8448f88af14a64c64a8983dd2eae)) (q (ReplayFast.packedGroup 6 0x19bab9ec63d1aa95cee09f83b5072600ca650cca10e76327ab98c7ab0afe0e6c3c1572f8ade190c88156c3ad86341ab91c1792d5217642be8498ae431f449c48d6b0c7235c2288c09f0a215c760bc83d2ae27050c1db56f784ca1a12b61d6f72d85415657f864315f940c62a690309ed710dc21c8f6a9fb3061c0dc4f71a0aa2d1c3218b409edb3db421b84431ee13db67ec84391ed95c2e1a4926aadf701542428159071e117ab7bcd010c72341ab73c115022e1e0aad0c78d2b415b7606380d704f95b6e37e87a10dd95b66112865e84ab098412a56c98f0e46d2943c631250d5b1e3128614ad87338c680868f19dd5a2e2a5968aad67024c10156b18b06185ab4ccc530c863142b4ac71f23215a2e2388ff6a4ab108492a5687809e02924e7d2ab139e160426a567d8e5e4302b37cb0d07be2beab2bc6f30f7559463d386e89e4f3cac6e184a91e4d431e3cf856f0986190c86396510c05593e9ac8200ac9b0fc462c563bae1655be3d7956f07e25bdab13c1cf0c3558769758014a4df5d0c93756158f2a357aafdc0c5018610b2afbc2650d0d11ae2359654abeb116424d55ef85fe44bc17c55e78986347a863c643218d576e20a9572abaf0d7c216556baad60f9c1f68c48aad755ac62c53758e5e4dd4a0f50c78ade431aae9c64b260557261f58c74aadb55b450255af8f2e42843e555a18f2e1e646615553aaa61d6a302c56f0c094dc63cb86430ade4dc43e55599818e1982acbc5ef0f6d55c639793c0aadb56fc52145578aae155406d555f82625852a96c3f113b9546e1f58b52aa331e9c3c186972a31540e0e78400a9230fc458050a1a14216b2a32d0e9160950de1f88adea823057c1e953ed869603bc89550eba8f243aa9f2d6fb18014f8e25185aaa7c35cbc64353bf9a02102c61648e3871a1e644715319a632338a886c7ab22194e2eb458c8ca6771e4c4eb5339a6720fb4b135339ac76314a98cd68718d14c46b378c86a6030f8c66052fd99d20fb46374f4b916e16b2302c79f02ca3d2c30252eda7ca23c2463c7fb118e1922973c5df0f714b863cb856f0c864dc43e74fd39fa65c4a92bccbb07c22cfa90ec63522e5486e0df8200a33b177c9784a87950e1f3a8cbc39f2e1943e62a79366950b2a1433450d78f3245ca82cc1450bda167282ac6390c7a2cfa547c639151d414e1ef8b109e9759442d64d53a54a3446a1b870c998f01a490d44e7a622139a5d6c4c309cd2aa6232849e952717542eb853b0cb90f762a684e6836b0804101804d02b1026e3cf85ac812b031c32f4015a4ca2a4c00a8aa9039e189404d8095198e06d45d683dd1a2106d604d80951552073cbab86251aa61e8c87d857b0ca61e0c30d839f0369354e31287c5039e331c04d865f018e14dca0d861b04c61de49f64a93802a073c5494d3f81ae156a692c11d0305344e69d86669a1351943334cffa6e61d82652c37508164efa098c53709ad0056098801518bb0e4488d4c2b8afa1e0a60cc52d09ad304e45d81bf23e9303621c917298132394821969082631c0c0984c0786ea3d2a549c3912162425a529d05925c115c697690b4826304c404d92650ae248bc5298c6318de32042388c8b29fa22b445388e1208622ec82a4a53a8ee294c61e8c6118ce18e42a88d5294a748bc5498a5318e6130c86f96e6952731b4238854b292231dcb1990ef216915c687a84c18f6a1eec3d185f28263026c1d084c11a12499409881cf180d06d626a801f02b24d6a098c57101360e840da8a93081e04c46158c19180718e4347c4710a9607de87794fc82632a4c2b8809b0742130468481b5081e1efc0988c130c72130cb7190df182d04c63df81f7081e1efca3b878917d21e641c6813129223072098c4710ace2adc31e93e1026224d43474a938ae2026c1d084c11a1206d4601926518121e245498c5d1a7e235c31c854b25cd2a4e549930127692a4e3c48a932ece248c48f933b156e04b4b0e4c0381360e8426092651a12301c0df878901360e8426085710e36247446588bb20863424a3b81b5180641546588a232922576a601c7890e36235c467854b243a1e2438d891d117647d446590430f6a1dec3d087a32d2235422b8c09b0742130468481b524ca300c6898d25181a103c4db8789123a22ec9da81bf0ae1302e31e95e89807437c9328c03181306fc603d69b19fd300ea3b8789194a30242078c0317c6302c6034ca58f122a4c62e803f0e3a302e9da85690f320e3486b8c0a98131e2448e88cb18125a6c6524c098f12302269dc8d511f5081602882049a57152cb584d11a8ee2aa2687c471274d33febab8d2a984f1cbcb154c09923e230c46b892f282218e49da84c32dbe34422b8c789124622ac2b4863918121f0c2c4857127e13026a81938a97eb0f7c67f4bad939a1e043bd839f0c3614dc32f84d5003e4d6c87c8158939b10144e6840093cb0dd43ad43dd839e5d5c04d80950c4a2aa41cb87a52dd62fd4b8685830d422eb400e87b725fa06b40ac432788da4e9a0dacaa9036a0c9c93289e52d861e2404d8d09232e343c2078c09182a2fac1c6879907ba309c31280950c6a288c4988d3b0d165b8c47184bf23390f763c484c307ba34ee86f8c2e9a1f026c55481b5064e4994684919713ca5b0c3c488d7123e247449788c311961cbc68790551a76025431a90529a77) (ReplayFast.packedGroup 6 0x23542b48a9d132e06cc981815a932f08d4131866f134612844b2c12f0b19043e3d387ab021e275c14d89f900ca018c010801707d2251c885891511aa25940ad81b3046a4ad24b2c29b13f2442c485904307d2251c06980d10182019413187490ac21cccb0895e9077e5e22087c29b0f4e1eac21780d301a20304032806307c60fbc50e8a11129a442c486890b122a22a482188d512ca075c13181b30e92526c2b081250e6657a4bc48e2b0cde162408791a092cb284403280630042005c0ad8981036604bc11a858d0cde11b476b429b9b562ac44b28a7f2fc227d44cb87ab0535265e6d58ab1132e5f844fa878100ce01941ec829aacb706ec552c1b904c6056a4cbcdab1562265c552896514fe01a403285db0c6a596c88557e19b562ac44cb8aa50f1e259453f806900ca527488d87810bb618d4bf5965b9216410caf4549d8ef6446aa38c7ab28e129b631a937c94330aec17b49978dfe2594a4e8a7e92cb265c4fa806700c64edc4b286ff1549265e4b28aa51b562ac4034806700ca29b450c87a907a628dc20a97b90de21bcc395911c92cb259403380632fc2265c50c8a6d9b560f8c5584a3780ce01944e4c77f0eee0f624b2c9651432265e033806507a610546d5961115612596b2d8a6d02ca25943798dab15621e44033806305ee0f8c1f389f5146e5c4c1c0899713925fb62099760acb736ac55883e3057627d2a7bc6210c2929b66d58ab114da25941f483ef143227d41c7c38f223529b66d58ab100ce019453689f507c60fb4a7b4a6d94da596c5368dab0b4a019403181b3029217c2bf5cdab1562019c03193b90f61596e0d690f094db36ac558806700ca29b44b283f107d253debf78a3694db53dc6d58ab10f22019c0328063037606e409297eb14da159cbf6814304fe162445789152fe20ef478f84472cb60bfabf8c06500ce5fbeb6d8a18afdb36ac5588021002e27d40ad83ed04c628dabf5c06500c606e40dd8dab156205240a289f504fe0a6cbdac06700ca5b6e20f83d2a9ef019403480671e26018c6df80d3018212a42b08f149b575ed4336863500d2019c03280630042005ca7b96db14fe1e8c954936f0bb6179c3c08965031e06546d5911b02b15b6ebda866d00d2019c2d496db0e062a9437b8fbcaf6b5ed450c97e98e0651dabdac3c129ef5fa4bda896501a603042b0870300d2018c14585e714fe5b6ca7b57e98e0601a40328f372a921bdc55257b58e06019c03197b52fc34edc4fa57b587c251dc50c53afa75e1ec2b6dc69100d2019cb6d578786de112aafed5ff2bf9461e1e091868317062cbc356278f465f82943c09f250d416631296269eaf18bc82c4b5d96ba3d5aad2c7292b4957ce39395f2a57f1c9495f57a78c3e5e9ab58c6252d61565e39397b494bb188452e419f8222067a949c7a52b2d02f610880bc90af017442b450f841e4a4a286c50f0f861432bf3c3bd2a3d5f9635f939722ca0b3abc3c20d2f0d369e41b87eb00da0014165438580f2369a1bec38506fa036abf1c05521660552bf0c5e30f715f7e8839190afbb015424257db82024602becc5eb2a515f5e205837508895a5637a9694a70b0d849c257d58bd65a72b67c2410cd1415e49188ab0b124e9c1d2846d2d9e415abe9c7190e3e34ca9bed37d283d570e31c90f68127024cae157d181aa035c3a35621810201fcb1057cf80fe021428957cd8102021430d57cb82f65f262eb977d0ba95f1e3d482dd02f60f62be2d75527b95f0e0b883d8af5b1de43bd8122ad8f59540198137039615fcbd656018f520b748ea40f181e202927ebc69308f61aa27b7d081040d3dae7b58fd708863dba966d2cd2c0155be31296c6a8f31ac43558693090943ae87594792add5d2eba581feaf831dfc3bb83d6af7f1a5415782d5053d47ee31291faac2b1e34b0a46e18dc21e0abdec26b25195eee2b4858a804b005c0128484ad8f5b1c30d92890456036abdcc7a90dd95ede1338450af6b1a5415886aaaf67081c101811326d55ec602a8158ae7b5c6cb9e8d66a3f747ecbbb8032af5f195c2a057ad82e6048abd5c397221930ae3d58c2aaf5331bca7e8c80858b1c8c2a596d682770b1409d57a78c960572bd2c14528115e8e23e8514af4311ec2bb85a0af3f1c8c38e8ce0a97b1e9ca5e579d8102020c202405982820162b10c0bf01925882bc6c0852f195e6e1188400af3314c432f56b1839a5ac2a15c57b28555e5e8fe8618af2b09147c54d3f818634fa91cc2270301010e0219238af2715ac59b5507aa0e066c0c78dcaaf23089c08c817eabcf3554af38d60af1f22ec972578d88b600cabc5c4d90d26116c35757899e8219947855787821205a2bc2c46709a55e0e3c083b2af031df4357446b8f021dfc235559981865662acfc7892b3d58563cb9614a8cf519c9b7577fae9e186abbec53b09315dee2d48da6a06b40d41e957778c4a160c0e697772ef351ac30d57778c4a5b1c30b84d5039a424abbac1c90c2d04ee159839302755dce3d497550f055dc6391832aaedf11641c9576d87b25dae08e8782827704ec1d95769a022524c81253dd8f5652f21cad3dd0d550e4e1c9839500655d561cc97548a0301442805767845e06eabaec5c10b6a1e0abadc17303655d5e2bd96c6aeab0e6c01957538a62156aba6cdcf0b523872a5fc05f297d5d0e122973f8a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0a144c1951e8509fe5378797019e01a403380650042005c8058fc51e8642542d38ffb04fe075c0a981d503123d7c8a8880d226a48fc16680af000a470213fc79700ce3f140328f4300d2402c2d38ffb04fe19b4b2480cf0042005c144815303aa06247af8213021a4544403881103810a263cb80671f8a01947a180692016169c7fd8a6f028a0a240c8820d07da468400191a685131e5c14d80671f8a01947a180692016169c7fd8a6f1f1607bc0fd8f5f1d26037c14483ef12c10a263cb939b0cd214844669043051244dc3e7427f94de1e5c336806700ca28144f7856f1f8a3d0c7fd89d704fe25ec0a2932684ff0a6c067802103ae0754b47827e84fb0a6c06980cf0cbe01a403380650aea188430b827d0cda263c3cb8a6f133a28148058fc51e86169c7fd89d7152a25ecbda827f84fe598c4ee4a9580ca3d0c84881ef153a251a4ceca6f0cda15d43108617053601944ce8a95134642440f78f4312e22a760c88f8a952b008400b81d702a619b403380651f8a3d0c06780c100ca018c1e081bb144a5ed413d499d94de1e5c2ba86210c2e06fc092806900ce01940318021002e402c7e28f430b4e3fec4ce81d70822054c0dd823503ce2a54334499d80ce3f14034900b212a15d4310861700ca2a74848899d2d5a260254ec0651e86008400b815303de07d47c58e930322083401b83ed234d263e3368a8b100320044f5427d8536043c01080170c7a27ac13e81d702a65004545880187da4fc4517427d8aea18f44c7909114fe0fbc09ac7b71259043ea4a85a5021e2ab4602866d156217c478c810f155a3014a4a80d30b4a033c32f866d1bee0a6c034806500c604d47be8245294e538c4b841358b0a019c602806901a652542d280cf0cbe3c647dd80651e6a018c70d810f155a2ac43368779018209f413d81ad0312075c771956d0072042409a83d32556200420a8a9d100a48ec9704f19821e2ab460294950cda55b43d4848b15752ac606985a5019e197c336829b1bee1de4060806900ce0194558900b1f8a3d0c53a8f19126a2354b6789a3212225c413e9794a92b2ab4602866d292930160878aad1bee0a6ca4c94950f4a1e8c60283df13d552560878df7140a2a2c3d595be9bef0a6c521866d0f46531a556c10f1bee2774556829b0f5e5254a63c63d145d52563d5964a9bef0fb4556829b021e531c3d5863d13d52ab6087806700ca37dc1f683e713ae1ea41e98aad13f137de033806513ba0f8c50587a907a628ec556c4150df24df227ac3ef2a59043e0878df709ea034c067865f05361ebca4a8aad0f5952563c594d7082a4df4379949528f556461e982ff082a1bcc9be4aad80d2019c37f86eb0e562ab2a71c1450365535e033806507a553461f183ef129937de0878df7293318f414d4df79bee13d49f8c06700ca0f8cb6d8a12942b0f8c50a518d8ace16aa6fbc29b021e27ac06980cf0cbe18f46fb806700d23eec0328f3507825b6c4eb4df78536043c4f5863d01a6033c32f84f500ce0194031918d1bee12ac9be8415143a0f4c4eb5327832a251a8c6c78b00ca018c84a89f90f52275c7fd85a71b9a12ac4eb8a1d26f9425635f95909ff7287488483c1214113d6087829b09ea28144f58f258c7a19b2788c3bf1f552ac6034806700ca3f147a1900b1e322a9655b893489eb0a6c27a8aa5021e24b406980cf0cbe29d4545806900ce01947888fc51e86402c78c892f156222a4aab89709e331e2c3e787cb07861afc51287a915753c4627a8aa5021e17c2558c06500c624bc49a88a929312a96087829b0cda2a943d98a7b00d2018c55887c528fa3dcca6b8ff32146512c74ec4a51ff52ac63bb87c329c61aa253dc29b0c7a18e453d4aa58f4a3014067806500c6008400b83e114fe2a94a9d4a7f8c7a25723eec06900ce01947928f110d7e3c7227ac10f0ef20a6c06980cf0cbe29fc3e1947d0fba24b43d28c0507c218f431c895d14f617b430a84f5264d24b631e8a8a8fbb034c067865f0536019c031866d15162ac42458abb0f5228943ee83c1125a37da3eec06500c61f746e64a7f81a6033c32f8a7f05363a74545863d1562122c55d87a90f121e2c5128a1d0f8a18bc8b9841113452ac631e806700ca51fc5584a7f8e2e0a6c06980cf0cbe29fc74ec29b0cda18f431c8a7b1b5718843e24c058c7a284a53fc06700ca29fc558d6db144929fe545863d0f1628742a8947a943b019c0328997877e0ef478c410f8536034c03280630f461eacb24810f132e281451283e112e2178487481bb26de268c11a90950c6a1044310910727e1265e08787a70f56265c14d806500c60f8c1f78a1d14fe25324cbc29b00ca018c4fc899714ff17849b78635037608d48c6910a932f275c1f48946821f01940318021002e043c4cb8a7f128e0564a834a7f80ca018c4fac021002e596a4cbc10f132e27d43d5806500c629fc0dd94d094ff1eac03280630042005c55294d093eb0fbc4cbc10f0f561e8c512899713e630124cbc06500c6008400b815b02b21af613181ba821f1e9c3d587a30f160a6c06980d10182019c2dc810f15761af43a485610e6615447e146bd940a28941f0897114ea01a40328021002e0f041de86bd1e6a18e454e93031346056c0978e9c8d7b29d45028a25071a592403280630042005c35e86bf0f9a24bc49a88a91202) (q (ReplayFast.packedGroup 6 0x12542ec5815843e4722c09c383068560462db908e88cf119c30884dab01f5b9c019580d861e1012c05c04d0151602615c87270685601e15c87270d55601607c8276b00718b423e859aaf8b5f1401953858a7e4e12bcdc22b2f3556ee37b95bab003016c02e80611b8936ee109820b1b755ffe3e18202a36346c48d757fd8ae61eac0bc85d6aff718e49ca50a18f2e42843e757f98ace1e5c8c1863d214103c62f585a2808b011407857f7809e4cd2977c57325dd5fd69ec86270bba01542cd50d5a16a159c86a57f38ade4f4abf8c17903715fbe397870eafd71e1c3c48afaafc31c9435841178226045c30b57958c5e1682bc4c3bd22dd5b6e04183672fb545be1aa82ce97471c64b6d88e10e1a2e8c3b2916eadb724cc48287630f995a6e297849cacef0b7417c56658c5a168a080c67f02021a02b31c78711ad596e2f487b89e9b08bc3304e719e9a077c0ec8e709e9b39940f08f4c9d53392475981db1d5157ae1b68746ab7f064c0ce8dca89130184244887cab6b00b40a95179a2f2094aab6ceef09523b92a27c537289d554e2558ef4a98f13c4a6355458bfa07528d8d1b106f145e68bc806caa5b1f1427f81030ab9547606180d70ab9538e2f581bca9af04740c354c78a5a293aa58c08d15e552a61178184a913066411a8e972911529e1e58448907f0a1418b883ea933390c71e83091c81467e106919ea92b08340c9919fa33e059a895c07b068e0c5c895547f80820242788c3c11e21501602891bd01494fc639386a8a473046491c53ed875606640f08acaa757011c0ac539b830a060c0619244a66714d4230849ea64f00340098928a45348a4122824115a948a658f823f1729484e234861b0c2e1ab48aec45b28d544de37a86c69bef1a446fb511b907a0bda84ac1110305416e1168184a0af1934b3286149ff7185c30d853708b64954b664fc59f8a32541f68c3c9f8b0f9c1f18c4c9f770dbc3b04fa982f206ea7bec149076d2f0e5d8975522192f0615d969b07612ec634b84930dd92e662b38b8bab6a1622234c77d0c2e186c234946a93374eac3e748478f021dec2ea4377882a23cca0243199732211c1bb899b06322f145e08b8b07022d9c39987170e0651dc3da87bb0ef61ddc88d86ad16f61e24207916f27121054226920d07fe40f417e4b8b88a21c0c3da87bb06021ddc90686ac8633266c5e088470e2e2e643c287330e4e2d9c5e1868b17160dbc22584152b3a24bc472870f06324e7a5c5c6f526e9266e5cc9549178a211c1bb86910dfe266c5c583e3212e2dea4cdc2dd0f52266a1bbcb9905762dec1bb9549178a0f8c5c582dd0f521bfc34f899baf721ba429e874706c21094225437797820aec5bd878906ee10543938b672eb22f0a1bbcb9905762dec4cd83771789266e225837f05e20e043da877b256e0ffa423c99b108e0aec5bd4847908e266a47fc8ff0d812ea62b39056908f0ddc5e287c5108e2ec44cac7a32245211e3c4870305721ed43dd8b670eee1c8420786a9124611b42c988ab216a2ea21bbcb9907c62e2c20f934706065a345e087330dea0ae45b38721108e1bd43998999132a0ae45b3837106ee416ca069611208a087428e9290908f0a843ad88f3108e0ae45b3840f0645266e4cd8b989e4b147410e93ec9e33109c2244e93858e0f524cdcf19178a1e344cd829b1d263c947be96fd0d561ac4344877f0d221a4c88d8bc10e822dec37a8fa907c60eac5c58ef900aa00cc08883d907ae0b1c20a86c327123e2e46d89329efb3c645e286f30dfe2f045e187192c224dd47afc4152f0d3cd6a5487b09e4b3a4c78c8bc50f1a1dec3bb911b0d561abc5bd86f30dfe11b41f183ef17822e2c3d58bb1091658443d890451226242c10e889111b622cc25a84b929621b242a986ef0ede16ba78cc70326661ed2749c72f178537de37f86aa980b55243819477207a0be2558c26308912ab6397878d089a105446c89330fc2554a54ed5eb0e192a5602b978c94ff0194b668119006529ee66a8d0b07be3242537c21f010204048ae4a2f8dae196a50ec11929d9282e10d9228933b1884a8e495391522232400c80107c20fac5054801929a0f7c4a94135900204d414d898f8f2218f485e4801900204d609a8a8b021e448a496c3e1142504d614d863d02690a262a8946e826b04d414481890cda17e235ec3e114490a2609a80d3019e197c087829b00ce019414494990cda1af44c78a248d7b1e5c092806328fe1af453a8597143a51ec25484a11c1d1af650e8a3c85130a2406980cf0cbe0a6c033806500c606cc11a86bd125a19a446690432306105450e9544931f0e5c1ec46bd9e4a0a6a144c6bd053504d606980cf0cbe0a6c0328063026a06e414495070d7b25c42d3ca7f0cd90a260328063037201a4033950714fe29bc8058fc51e863bcc84a921284ff1c7ca07427d839e59da09ac0d3019e197c14d8021002e09f40ad8159026a18f453780651e86019c7e2818900c606ec1e081ef03f63d7c74980df006e470209ac021002e09f40ac815b0536043c4f58289026a0194031827e85130194031866d151609fe1f686bd145d09f6087827d14f619b413f89eb1516019c1f683e3145e0ca4509427f84fa29ec33680d3019e197c08780c100ce01940318a6f04fe0a244b88145037609ec2d38fc507820ca451245a780ca) (ReplayFast.packedGroup 6 0x4d5c2db95490bf16286030851900fa03b4c4e8e4f1ca20bd472198a331561fe48bd98a0b15b1a9471e58ab841208341058e371c7206a42dd8119030162a672781a92351629e1e58e3eb14b54d41798e3cb1430bcc71e851900fa0bb43a98e3f1caa5f9ca7c8e450d66490ac4ec07d094e394c2508e4705ea390cc51988f1c7603b428d8061042219943fe887d226a209cc50989d018e5412c51c34931296286c478e3b042201f42538e5305ea390c076851b05e60bb43a98e3d1c7e395414197e728c239143599226b13f0d2428d806101de031c29f85391ca2392c03e988f1c760844332887d104e12847239505313b0624c4dc44304a1624ec368e36ad8b623c9b654b5830e38da8b2d08b2d893b16c478e4c82d71cacc498ec51c6e0bd47219165031262541a685290d7e0f0416788371076426444494b502d545968b290633139459607c95051c8e624c0248e3d312a221e22a86bf110e44d4a2d4ec59caa624c07c81a52a0a391cc478e4d05e6418c71e801b05ea0bb48d28e431c7e3b141dc845522ca54d2c49c5a53126626c71b58938b52624c72882f50a62390cc4ec7531c99626e11081a50302006c83198999c9a1d4cc4bc2f51c8562561768e3eb127169407c85a91c9e39440d8920d0cea481484385f30c5e4c52c48c0f900c647cc06d8e37044a5b12c47c4a90942363c727920d1c8d622e2518e46b10f621c6c784431c86622c71c807912520a0cc46c2ef1c79622ea5d988987fa3902a5dc07b2975621e02f9884b0d30824108820d1ca261a471b5885833a62041de8e4530f221f449487e5000a543ac41c07b00fa3904725852d26c96206167892722960004c10587f86ae1afc294872b058e121c02482f301fa394c37583250946453c7238e4f241a06a471d8e3701d608341e08926b0fb129c72984a905e6363ac3dc4f11c8d61e603d807930ef3904c3ac3fd1c7161ce8c38e36a0f31b4472990792a031d5c7264a1d846a08341058e371c72540450e58718952363ac35c22d30d60614c37c5bb1c9d61aec358d8f30db06a4727586b845a12a47278e4d30d316ecc33c53130cb19cc32f58638f923912c30d05f30bf16fc72744558d7e1154294848eb0bb172cb90c7c91ca147668ec85da9e0b3c1470684a91fed3c1625084a51c492c6e58d8f0507de0fac6714f05989a0fc46344ecf925e3b1e3e6878d2e413aee75d8ec7062e3b3a2e4c5bd0b661e0a2e1c5c30b92444a6efcddf032a3c12c2dc743060161666778b9f025e316abe7d75526115e5e0be87ab0ba92d66bcb97cf16c204b45ac57cf825204ac5e9579795ce2b240978adeaeeb1894bba572b8dc64e02b74c6310a153bfe0ce81951dfd2c6e59b8af907da2c6a9bbd3771db55b96b728ee709c63932b72c4e509be392ab23c19102d9586e0848856a91301540ad4f21881a56324cbc9971e415216202822907fd097612e8684a89f2b6c5d5812d16f948ce3c4941c9d2f3a5ca4494849c2312a42508e108c1b12b480144f389e61834a2750f79c4e12ac80249cb8e36272a7edc5732df13aa613884489b5b11b4b8947078df61c1a688c1432c8d25e6688841112f134464bf8413135929e63928a78956b15a4095858892f3103c4bc4a798c5a11f4be749bb81de20fa383c9bb0e0e25d49908a093096266e1f08a288e0f26ec4cd8a670e0e4f245508fdb156a3aa40668085005629e424b854b0bc25ba45634a79817e48ca4cdc70713363f6c06680bf0ac1266e04290c28c07130c38d8d110c051c1e4dd86f31d523f6c3838a790c46266a53cc0cd01920214040979693370334064899b0cbe16dc5338a79156a02fc0158019090a48ccb45499b810a020430e87812f391c1e5638a79156a2a842b486390f0e032c06480830102612c201840514521054216838b0efe1e6487b899b125e22f4bac8603300e269c383983713a926ee754802b004e006401489bb28a9250603f808103fe020c4a08dac9fb73aa4066802b0de63f6cb1384969fb7612c7ed557181025b927edcac71d52032c05f802b004e0064379961b300e2754ab88a4707120dd45238ac71452033406580c90e8e10b439784171fb555c651498532d964c849eb841514125cac3c487992ae1615e3bd877f0dcd60261c09808b0ab0b7417f58538e322b1ac28c08d09dd5d669eb82631fe71144756c38100293a6606580c901060204c25842d080539be37984ab1fe525060418e6f1d5a3a640c88940a28b14848a254c58d72387a754c6f31d521a44066808301025312754c07f01063aa439382b906813aa699086f301060204b658415080a1dec3da8ac71412275455f87892eb139ce7398ea8a98b10143bd94c4b09f197cc26c61f0c35612e1cb979cb09315cc2ee85d6a643020c04093209103242444093ceb08f15ec30e58458326376a974c72525d15c4e39286a8856b0ad4b8954dd8c5a11f4a6e92beb0871c6c46b58418e524172c1fd83f061e55e2c1fc03303a65b32266c4cd0c9a1852ad1c7270906568ac1ec341307703d405158398d2a0ac495f58378826235ac1ac3c1233d60ce332821104a160c65a9854f166d60be29e91f2b05b184c843582b85060b32c14c1cf2d1d609e04f8b36b04b09ac340582385ea1142c10c7e500d9607e3f88090b03b31e41f68cf2b0372f140978d46b0332ebc0968b80b02f))) (q (ReplayFast.packedGroup 6 0xd463a88e42804700a401183510dc6634c8b28e4886a30a54720828f1c7a169401880290046627c72485a91ca2393c29f908b04620d4495798b10209627e29e849eb1330d4c72a83471c86634c1a85887845a061ac33c707068a241c72482e9306712ac6c7553781fe47caa24c0e9033a60ca90cc4a91c9147c672991eb85d6390a27fc2ed23d50fce0b58e3b0326018c1f986b30d7e1ae472a8e533142392c27f80fb1c860d242219535289220da27fc539010a0db406d82291c724864a9b8e4087e70a0c0b58e3b01da064c1068063059a20dc84c944902da059cc4384430b524d8c1ab8e431ca2020472a80fb21150c1e14194592a6a0b3472a83450a66631a124c4ff1c9a01840b58e3b041a064c28d80ed218a38fc1df8439289247c4406915910ea21b441583f707e6094412483a70cca619c03c87fb06960c1ac33c1eb1036410c20e8359272947c60b58e3b041a01840b681670b5200249b18e510ff60204115834b06b2390c72a80fb23e151260b58e3b01da064c1069099105a05b40b382490b52041c9b181d71ca253b472598a123d7129c72950c5877e0a0c1aa82c9106e45ec84c87f9109f00240b344ff877e05ac71d8193041a13fc71f828306aa0b2493a88371c7242640b685a50b523944115986689ff03f41df816b1c7610e420a815f23d6391c17482ed1c86112442784ff05325f045f08317218a3902427c34b077e10e4106831510a2213c437841c89ff03ac21c820d00c20a84355951309fe39042ae8517225549161748448a3d70bb48f551a5877e38da0b5d1a51c8e05ac9228e4882d70aa40b5830785d2390a0b5c0f902d6394c38382a9060e5124c48c7511ca960be2568e4ca8930dacc17528f8cee197a183c3071c6d41fe3e48e54860f0aa483f8e4505d2390c1df928e855303e471f83071c9e06c4c4c8e49289242048978e41003e00d471e828724ce1acc8b18833105e0aa418b98911c856266727920d1c8e49160b591eb8946394a183c307234b4834727474f809647aa183ce551c8e05ac729874f1c9a393c33e9069094639220b5d1a51c9205ac1838e44a34b62548d28e552a2a007c8408e4ea34b491472282f51c860ef48d28e37251f4a3c72751a5a48a391417a8e430ea639342978221034a6174924430785da469471f416b82d6395483f8e3f05ea390c1838533313e393283fd8af05da394cc4c8e49311e393483f8e4eb15f012c1768e533132622c724589980c603e4111870706d2036c2978e4d1c9e48342568e46a47b48f40b65245a48a0c1ac48d20d05de0bd444956db8962126422c8e46a51f08641a584372db6363c0738195251e1fb2b6dc36f01f206c4c57912f229e394400c801f2db6035c3e484991caa1b4437182f8adb701a41b787c91caa14f4933951501b60b6c17c54498a7a03e40318083284a0d9c72280db23e60d54104821f1c6e38e41e19449101a21d489a95351c7a0bbc721843708395126a2485a51c9e420400f90daa34b0bcc71e97e7106e4264419916d05ea390c1de8355050605ac72a91a51c82020c1b396db01ae087c1109891319e38e2b6dc367010603e403196db1c9a627c06d51a585e6636471e430781f20bcc71e8283058e018ca128e41069e0bd472191a5062e0b24419916d060d4916297806301f2088c92298991ca949161b695150a7a00ac06d51a5877203e471f83c11c6e46940d29244a90739543e498f085a3086402e83c300161fe48bb917b001e0b42005c0090016520ac7cc07b050e5182c7bc34506ba0d7c71f8e45050e0f0cc7ac2d110165122c79ce550a5214ac72498f19ca263be2db8e4eb1db158472658eb841a083cc72ce3707963912c69c6d31ca6031c06180c5017e634c6c780fd318a39343ab8e42b1c7084472898e1b156393ac69c6e331a55dae1e5818702365daa28cc285069e0b2a1a8c0fb1b1e00ec07f8e3b0206393406e80c5041a0644c708e3f06a2146428d98e31c963924170933307721694036913b2c8d0d4606e80fb1b1e03fc71d98e11c7e0644106803b00f6031c06298e91c92639417083b900da24843f28351100a39140b683c5079a169455458e981f6363c08198e789523932c72c031018e1262c71c5190a3614747258e491ca2170c99958e1841a0d3c8fc58df83120644c6ec17f1c6d636e1a398d9862e0c1aa5ac5a50b5252d2c6bc80531aa0ee41e58e37032a05b2c6ad047207a634e72486d331a312ac72958cfa89238dac66c51f1c99613ec278660b19747e471f58c9801e0b2ac63c6b30e91631603180fb01b5630e2548e4d317f19cc72758a79ca2619402d80dd095239349b681031c76630c72182111c9601f49c798bf0692629c72258c3818e12942548e471c9a116c27884d4b15b62b472958c1820662d472658bf841e0d2c43e58bd831203748d798acb17701ec1a887f8b1731b4c3a25865b0ca393a9c2c51b0a32147428f8e491c96394472a808526664e1483c8e42b0cb61b46c7851702f26194726851b1c9262de92098b5895e391ac32d86d1b1e02c405d851702f205d40c495411c92149cc328e50aa830ee4920969b092e391c35987a908ca00f41e495411c7d62ce1a4834f1c86473c72058b18a66619222fc067235e01b471e8035051e00f4019845f1c8d62be9068e47036219d4c578e4901f241dc2508e4cb15f) (q (ReplayFast.packedGroup 6 0x8bc1108e391ca238ec03c80e510aa10e48f88827206d47c60118e3f00be08249c7887d1c9614ac2938e551c9246de2309514a06f0944331856090ab47c4377d8b1004638fc1e1835504121bbcc818e3b01ca47e2377c80d226a008c71f83c3021a394c10486ef2a3e039c71e885185e2390a086c0231c7e04340728e3b0442087c1118e371c7239141e198b1320649d44069099000a44d43f599050d6645ba086d8c73162043236cc223045a38ec0c88e36821b2154725807d004638fc0868e5110a2082406b80cf0192608472a8e4f206e12c40368e47006a490422c906b0f4e16cc36c96550f0540de03e80231c7e1f943f48805271a391411682291c6e48ec71c485588c2043406b908f215207449c9485181ae030c058810d1ca2148c72584b11c8e1d0e278855c821b008c71f8209045e08c41128e37021a39121bcd25d09b50436aa18e3a8047008c0868e3b02d60884c578d8e821b04346c782ed05d2394c7219501004604346c781931c6e0bb47298189018647b48a7801f31166184724410d833a008e1048743100a0de472182eb05d2394c6c7802331b204347228e510fd620b44288e3b01ca10e412894490cc63934429c0d701861582428c221234a640a1bcc379015703ac07380579c7605ac6c740238e86201402b8209045a08a481b8e3726c6392405581691caa008c9b4437986f2110c21b8e3b044639121bcc743100a08241bc885310aa1fa4416810d1b1e05ac71d8251236e214472451b78cc605ac71d80d7018640dc72291b71ca21994c7651b7845e08ac71b93632505214602b88510dc639540558e37045a08bc9ee485181ae0354170803109310de61b7805710a20de472494e91c7a0c0436b903d1c820d1c8db54e9851e0b9c9b4914db122394a1bcc8511b1e1d0c40290371c8a0d2c1bc914d28830b9cc68514d862a0354a208e3c90a31d0c402805701aa05ac17682e51c76394c71e87511caa25447208295208e392481b8e4510a20c541895037841208b411482311c6e4d8ca748e508e8708243f28827021a363c0b582e91c76390c22180eb04a2198c3a14951868e0c5c8a6474385da394c1748e4301ae030c3ab98ec821b043472982eb05ce390c71e848d81ce46ba086c10d1c860b8c71e803b320a543c71d84ab0442392471b86e301563952086c05701ae035407384b1235e391c2558e3d1c9e39243a186e3248239542df80ab1c6d015e16e810d1b1e015c1738e530962391c25984ab12a2393202bc10d1b1e0b741dc8e3d007640dc72182eb1ca664143f28805091a015ac82c06d01d212c42558e4d1c8e25468358e4880af39140868e3d206e390c1758e531b1e00ec1dc8209100a640c71d80e50872015ca878e370fd605f40ba882d10d609441fb866312a1640e110821f1c6e454471c5037821a363c01d83b90412039c03687e510de201424684671c891236111822d045238ec81b8e3688cf10dc1a5841c821b0b741dc820902d60bb417482e5091a38ec71e8e370156395478c810d036e119c406915102da38e42d28229270239141248e4888cf02ac72a8e4305ba0ee443a8467252a3912233c0d7244d04360b58e3b1c86110c7298209021a16940b68467101904360b58e3b1c86110c06b810d1c7208a411584491ca22c7c2d49901893a3922086c16b1c76110c075810d22a2467c406866310da0fdc4a8c7af0bf2393a246c2dd077205ac71d82e91c86110c07580d7045a529c1e483d102fa05d47228951163e2aa44aa8b251c92123428758ff832a363ac7ec1931c7563eec4b8e52b1b308bc11882251c6e015c71d58d38c4e1682c58c19d1c760884c57c1951c6d47c671b82211243067471d45c38a5214ac2928e491ca2604472540ab8156088c71d91f1032262bc6c740abb15e39146c785c300f2000400480ab1c72087c71d819100da1f9440292828b87363c0ca8e450b8638ec11297208b87363c722835902be08d402b8e5305d60b9c72181b3089238f421d89210b861cf459251f1a3e262be17682e92ef70d4472951f18462394429582291c7201e410480d71b1e03948f8977b315e39228f8c34d316247c2c67c3bf1c89170e6c780571242394c29486d71c91015e72283bf00ae39546c780e50412170c71e803b238201b471c87e50456201472896470b4a16a4b958e488b87015c72a8d8f0b86631e2558e48a06f40dc71c4b099b1e391421d834b01ca2c2471e91b1062a510618b94411c81015e6c780e500ae38e411593ddae4239122e1cb090772363c072823502be391410486e305c6390c22481b30fda10ec233cb2510da08ce37a83f680af3914c5880571c9214a4c634057846a057c0df823300f262c406b8d8f00ae00c414785c31c7a127c3728921222614942338e4a80af3914c588d8f318e147c2928e4d1c96015c71e803b077e470202bc46101ae033c3838d8f161212c4723805720d65e34baa86dd27ba125a584c23502be39141718e43089206cc21d83bf1611631e086807904120efc42b58b181ae030c06a80cf0de6363c057835306b20d347208e451c860a54a12822d045208c471d8e371c724d8c728819105c638f401d806d23821f941dc880505c2240ca7585a51c921b7492086acb15f01e41c291db0b4a00f49208e46b043016c1ab86b7125221f40029820a2cb01a438380db06be) (ReplayFast.packedGroup 6 0x4f3c72540b5816a14cc29e853f0a7239347248e511c961b862549174816b009c1a28021016600bc00d9655016a1d2c36dc6db0dc102d601780b3068a041c011811d0b0604842bf8e3709b638e4725874b0d661b8c72488810cc23942059c3451c7e0d5c72a87471c7e0d5c72a85391c9614f472484570a7e3944010916f1c9a0d3c72083491c860d5472280b50166041c017801b004e59541fe8e39279e204ca928e3d05061f6401d9175b13a363a8b7c3571caa008c29998b2a2b714e49c951438312060214cd143052e0a642e48e4ea28700c424d506987325c1cb8f491986ae16a435f98f490ef38ec106928302ce39141dc95fa90ab086402e80570fca002443e8355069638fc72182e91b1e213e17582a8901f00ec3fac2e31c791bbe29e802306c2631438386ee802338fc1418e4928b220dc41d91352132222400887f51ca216a4c4947f59c7e39241419459106e42648bd852906ae062402f816b1c76087c72680571c9e06a4c558e370ff20f0442746ef85ea394a008c52906ae1afc02f816b1c76123c00680110dde394410f8e4d00ae63843fe46ef831253acc4946d986c24602324c1a722e90fce17a82e90dd50aa62598e52849310bc02b84471c7608448a1944884670bac71f421f8a6203f472786730ac108261048e53043e0bd47218e4d1c9e4d5c368822b8ea63952104c20908b2391cc17821f9c9e19cc83442098a7663bc24b410d878654848b74073a26a510a011c209004638fc0398e4d00ae0aa46c7816b1c76087c728822f046208ac71b8e451c724d8c1aa83c300f2043442b85450491043610f8e510552363c0868e4901ae030c0c4914f1c9e007c916421f8552363c0398e4d00ae043472480231c7e082406b80c30a3a08cc0c4912f229e38f400f804b0932391c35984ad043e53e4c7d423380e639341548d8f02d638ec332851d00ae008c71f805f041208cc71b822d044e391471c835500f21fec416843904a108ce0398e4d0a3a0aa46c7816b1c76015c0868e49004638fc06b83f3045239141aa83c304661acc24e893b0b4a392c03e915a87e7008c71f82a91b1e0fcc1a48e4305de38f41418e3900e639340b58e3b0cca14740868e490412035c1e0923b101a203c89a8877059a1acc24e893b0b4a392c2ff864887e738e403c936300e6393428e8057004638fc10483c110ad0aa60398e4d00ae043472480231c7e035c25784b31c9e391c729865b2482229435986d10b4a16fc7288e551c6e40dcc58835705a20e1472282291c71092621c919e8467008c71f80731c9a015c10f820906aa479a10fc0731c9a015c0868e49004638fc06b807d00f202cc7258e3908c2089c1148e371c8a0b442d2849680af03a40768056821b01cc726987100e639340868e370186393c0d4914f00961284723410d80e6393428d80231c7e017c104810d1c7603b410f85a91ca208c41158e451c724d8c1aa83c300f21fe442b917b031206446c780231c7e030c897951f1c79087e0398e4d021a38ec076851b043e39141148e390466064c1c24233804638fc1a48e43043e39140398e4d0a3612a46c780231c7e0bbc71e83c107e5087e0398e4d021a38ec28d80ed0952363c72780231c7e0d5416886b91ca60bcc1248e3c821b01cc726851b004638fc154821f044a088c6c78e391ca2391407485a9123101ce3fa82331c8604346c780231c7e01cc71b822d1c8a5f9cc46407380e604346c7816b0fea08cc72186d91ca6008c71f80c302be0f040db82ef1c7a0a0c16686ef060f007c8a740738fea08cc72186d91ca604346c780231c7e035c06182ef1c7a5f9c1418e45045a38dc1e082cd060e1acc3778e49003e127403985608feb04346c7816b1c76008c71f8209106e426443988551c6e064c91d83c11c7208a472283550fe921560118e3f045a39141aa810d1b1e20dc439816b1c760824428c3bd0feb10e420e4233821a363c0b58e3b01d61b6472980231c7e082406b80c30ac2198c3fa818910a22154722843b04a220ac43483bd04665e2242ac1890cc605ac71d80eb004638fc11682291c6e4d8c221983490a306240b58e3b01d6082441b882d31351fd6061951d0db204346c791ed225e5f82377c6b30d72419472446d9821a363c0b58e3b004638fc17a8e43069203ac0868d8f05e638f40b58e3b004638fc36c81931c6e08b4113822f10a2391471c8e5122f601e481b938c8db3008c71f87f51ca240dc3778079001238e411382291c6e391436c83c310a91fd63fa822f1c6d1fd61158e39046239140118e3f07861fd442ac80b10a940de29390371c9121560118e3f021a62946c746ef821a363c1798e3d004638fc02f82090ff61ff484c913510a21bbc71b4851804638fc1168e45077a54d2377c10d1b1e0bcc71e80231c7e017c10486d926c608a48628e448db3008c71f820924c504360118e3f0dde391411682290db238dc71c810d213248ea086c10d1ca61bbc72282311ca21b6411482231c76039442a8e49206e38e403c80231c7e017c10487eb235e38f442887faa06f14ac2918e55236e392a428c0231c7e0d2442848558dde39141148e3900f2088c71d80e5046239441168e3726c61b640868e53004638fc10485270b5253aca5f90991c861fac8d782f11c791bbe0868e53004638fc10480d701860d543778e37044e)))) (q (q (ReplayFast.packedGroup 6 0x1acc3678e4d070a363c0b580b501fa38ec8a7820d05b6062491e8e3e870b13c4721802f092e15fc2d28499002638dc0838e4f0b6e394410d816f2132065405586b3002638dc0598da71c7e1b6c371811f1caa38e4295838489e31b3c726802f092e0084013802309e2040c36c98f28d9f00bc24b98f100ae00bc24c86b3092e15fc2d280131c6e02cc083821b0a3a45dc03c800b1c7238fc08f86da8d9b28bc72944f1802638dc083802f09e20d741af835b1c7e3914720849709321694359943f0c93202ca2144f1802638dc0598107005e0084013802301b6241cc6280dd01fe39346c78e3b0322083442b80791c72047c09084b30daa394a24fc01323490de636d8498847714ec29a8e510bfe392a10ac3c30591004e0598107005e046471c8079047608540098e5506c20dac7218e3f0156017c1bc849f1c924e4c728915b1c964f3c2919148893f08ec0098e5506d638fc1b68e4506ce390492f823b002639541b58e3f00be046471c83611c8602ac10a80d900f202cc083802f106645ec40894410ff10de611d80131caa0dac71f83671c820a1c1b08e4301560db472280d9023238e408e811b01661acc36f8e492892205c16540138476004c721835f06b60d747228e411c7e0de4419849f0d660ef4a21449f86f220cc11d80131c860d7471f835f1c8a0d6c720849f1c920ef4488449f847603649044379823238e411d80131c860d6c720835d1c7e0a1c10a80d90166041c017916d10220c2c0e2870b27b9004e0098e3f04760da472283631c8210dc055883f0ea247c2009c0ab042a08ec06c81191c7201e4059802f06f2394429580131b1e127c724924b015652ec72083652a22391224fc0ab0d7e53e471e987d30fe3932009c21500be046471c807901661fe444187fd226a008c24f8e490d7e51644938013000a0ee424791290b4a06240c2449f84760364011849f30be492224fc02f02e6125a1bcc02f06f2147c2948e4d0c9239221bcc05f0156085411d81191c7201e408e811b016600bc3fe913506f2391410a81191c7201e411d80d9005e48d493a437981b203141b28e41050e51641bc8e48842b08ec06c80c5023238e408e811b005e00840138217041608547288e3b1c8a422c0b58e551b1e0de472484a9094a630c7268e4f1c8e5d4c2dd84f125363d321bcc02322ca172c72986cd093d08ee0138021004608ec06d83791c764db4a538e552a6e1d4c7214379a94e39548f383788c93172c82f4379823238e410586cf1c7e017c08c8e3900f202cc0138021004608ec06d80dd0ff620543248e4b020e00bc1bc4649a94e395429280270042008c11d80db01ba1b3c71f805f023238e403c811b0166041c9318e49177642b43248e509777529c72a8525097e009c01080230476036c06e86cf1c7e046471c811d0166041c5dd984f1ca1498ea538e550d9e38fc35f9262a94f08ec3a35263804e0084011823b01b603749318e450d9e38fc08c8e390166041c2908bbb1ca2529c10594e9ad8a38eaa53c079124e0ee4c354bbb80be01e4324c2170ff620549e7423ba94e498c72286cf023204740118057271e3934298852d0c3a08ec6c780e701ca390c71d84470c92393a11dce3900ae39342968e4b0a6239442ff852f1caa05ac71d81ff01d6390c11d82f50dd508ee0b58e3b01d6390c71f80571c9a14bc72486bf177608ec1778b49002238f2a53c1191c72529c10b820b1ca238ec29d85311d8a3922a53c01b294e14d42968e4929d23932a75c7292c3153a606384a91b1e61b48a754a7823238e403c80b30a2e1b3c71f805f0ff6205406392631c8a041c00d8e4b279e394429d85311c9239342548d8f30d605c48a75449842a02cc083802f297651060e2852127bb17f426d8e4aa2b7456cc4f53938b96627a9c7c021004e008c06e805701b614cc72652759c921afca8852638232105408d8400a3cf046c08c802f0a56147c2948e511c9a3924856905e8d9f1b3c16e86cf0796391401080270046479c06e805701b6393429985312e4239528f3d1e71c92018408c8e390d9e0f2c7228215077201e405992631c9a146c3fe887524ea10e4c478e3aa4eb0854059841ca4c7046471c86cf07720f2c72291e71c92498c72a817102f6008401380232fb614cc71d80db0872040c07e94a71b1e0674ac7526380c2085403c80b30042009c01185290ffa21d49168e4d24c6036c9b681031c764a5472152639c9a14c4b90522d89fe61c28f3c6cf0796391408d811d07a21e0c0bd802f0dba627c24f8e550a765c82367c11d023600b417086cf1c921b6e36e86e50f051b3e08e811b005a0b8436d81191c7202cc8f383f31b1e48b436782171ca214c4c73522d81ce390c17598d08d9f1b6c1f98d8f1caa14a403080790d9e48b21f9ce55090e0fcc176977aa4bb1d4472951e78042009c01180db23ce363c27f80fd1c99479e01380210046036c06e811d023600b417086db1caa14a403081191c7201e405986cf23ce48b689484ab007647c672982e71c79479e01380210046036c1058e3b09524db2367c023031206143d387830d9e63428f1c0231416059c0b78e510b4a197c727867531f946de72680fd306545d6a208e3c910363446c740b58042009c07e91e2816702cc01180b51caa0d3472182eb05d2394c6c79867102712cc726474b9ca2) (q (ReplayFast.packedGroup 6 0x44b4720449f816a392405986bf059d08ee0058e5104760d8c720836b1caa01ec059835d1c8602ac0098e3700ba0da472282190ffe226427f80d9020e008c24f8e3b23a61d2a27fc11f1c7202d472485fd0c26246c725449f84760d8c720807b01660d7472180ab002638dc02e83691c8a08643ff889906d6395406c800b1ca2047c71c80b51c9213fc2d28e4f0cea127c8438e4b0bfa246a27fc16b1b1e08ec1ae8e430156004c71b83691c8a08641b18e4100f603140058e51023e38e405a8e490166041c8ab81891c9e481425481cd20ce393211dc23b0b52363c05a84ff1c9116a605a8e49095208ea278c53f255d127e29b982c8477002c7288169023e38e405a8e49002638dc0598021004e008c72691dd0a6238ec06d820d01fa363c0c8823b0b4a393c33986590c26392c03e91db007a00ec8db98ad1c8d08ee0058e51023e38e405a8e49002638dc059810722ae01f42528e4b1c8e184c83041698042009c01180dd00ae036c2988e4c801702d4724800b1c7e05a40558e4305d60ba44404169823e38e411d8169077200b40058e3f06d20b841fe8e4100f61acc0098e37043602d472485a900ba02cc083802122ae1ffc91688891c9a2424725819314de38ea0b4c00b1c7e08ec1b480131c6e086c05a8e490b52047c71c80b3020e05a48bb807b311105a605a8e4901564e3c0b48e4309e2395211dc00b1c7e02d47248021004e008c722849f0476037402b80ab1c9a390c36c835d1caa05a4278c6b504eb0bac729423b9c8a02d47248107002638dc24f821b0b5202cc8bb82db20fd002e5dd823b1c8602d472482751caa1afc27880131c6e086c2d480b3020e05a4005917689e302d472480131c6e041c1ad835f1c8239141e18649141509d611d8e43002638dc10d80b51c9216a408f8e390166041c0118361271e0b6c8ab917709e206241e18e3b1c8a111c07f81cb04e90b6e08f8e39005e01f416d8e4a89e308ec7218361271e004c71b821b016a39242d480b3020e1d2a11dc0131c6e086c05a8e490b5202cc08380ab0476363c0b58e3b09e21d2e0c9915689e301ec2788e408dc31afc0e044f1823e38e405a8e49002638dc08383fd1c8a0f0c50583f3a3fe4a5211dc0ab04750b6e29c81d309b508ee0098e370166071610d91f883834a84993848e823f009c01081c5023e39540df802f0036559c0e041c5823e395405a8e490a7214fc2998e4b1ca21b8472641c1acaa101208fc11f1c7e004c71b8213016a392405986bf0a5208ec0e28e43015607041e1883f1c89071611d80d9016a392408f8e3f0d7e004c71b8213020e008c1ad835f1c82391414398f7078624642d2891103823944727883300ae204472694f5038908ee05a8e49023e38fc35f80131c6e08ec1e081688477004c71b811f1c7e0f040e0c0b51c9214a40098e37042602cc03c811f1c7e1afc4934169816a39240098e37020e0084013802301ba015c06d8e4d0a6214b472888851c95047e05a8e49002638dc0838021004e00b4011811f02d2037402b80ab1c9a390c1ae91c70db2477c170852d1caa39441dc82eb1c96394c35a888482d306fc08f8169002638dc0e0836306d20d747208e451c860efc16d41c180f2004c71b8213016601740df811f02d21fec84c80b51c92041c016802305c20ee41cd922d22ee282c0918e4d0b4a39442c18e4f0a6219cc32c4169816a39240098021004e00b401185170a52149c72a8e5106d60b8406d839b0246160c2bf9598823f06fc0b483690382004c71b821300f202d4724805d016608ec72a811f07e614a41738d8f10fa38f43f28195235d08ee2788e4d02d20da405a8e490042009c01186d30a6608ec72944f1816a48b472441c1816a004c055938f1c860bac08f416982d2394c0e080ab23d507060b48e5323d639140b48e530da6395424f80b51c9214a405a8e49002638dc03c8213020e02cc8bb8e4f0b52394442b818900ba1ff443a87f71022143c20e81c11c7610bc0eb920285b702d472480131c6e01e41098107016645dc72785a91ca2215c0c4805d0ffa21d43fb881124b2483c0eb850f085e480c71d41699c8a06fc05a8e490026008401380230de6047c1b581690a2e146c11dd1b701b505a600980b5037e1bcc08f836b271e38dc10980791c92017405981070ff6426424f8a0b1ca214fc8f1411faf5a615c373877d024502d60098e3700ba05a427880b51c7e047c71c8213016601e416d87f710221b9436e8107005e006c0108027005a008cb2a95d50db6160c0e2823b215219843a542db89e202d471f82db0042009c01180dd00ae036c090c52f1c99047e08f81210db52eee00983c11c6d20fe1af83651c86390405594ba816b004c71b83c1016905a605a80131c6e633c0b48d8f0a2e00bc0108027004620fc06d836d31e6395482f98cc907f03f41048e4d0a3a39420b4c0131c6e065405880b90a2e13c435980131c6e02cc083802f092e16940b490991b4e38fc37188179caa202e2e18e4e8dbf39149b28e408d9f004c71b8021004e008c36744f1805e13c424c46cfa4a6040c72291c7078638fa278c0b50772004c71b802d01b20b841c2c3c11c7d02d605a853b1ca2004c71b8517043614bc7268057020e02cc29a8e4b00fa215c0c480c70036453cc7f40b5802638dc059802f0036008c24b84990b4a) (ReplayFast.packedGroup 6 0x174729816b1c760d141b0835f06b639547228e410d6e083c40594ba84130174729989102d638ec02e8e530e0e018c1048e4d01fa008c127852f01b60db4722836b1c7e0d9c7208287068a0ef4164883710e64a52127c2091c9a03f4055805d1ca61c1c0b58e3b00c6002c0118e490a56134c3098e550a66036c1b5836706da38fc7208e4500f60a1c8b1843b041e518441b85210a4e20b47258e51049e075ca7688391c71184e02e925c89a7198c269452b81fa0174729870700c6008c35c86b51c7e39541b5918089a7082472680fd00ba394c3a893871ca909462df8180843f129c724420980ba1d5c729405d82d638ec1048e3700ba083410f8e4d00ae0bd417682f31c8638fc71e819331460f04a9a8837226a4264416816709a600242a487fc843f625c379810d1caa082471b816b1c7603f40c9821f1ca214ac1798e3d041a017403180230156628c1768e3f078254d4862917b1c8a620c3fc42098de609442d282091c9a0bcc0868e3d1caa393c0d485bf23da39241768e47110e38fa269c0ab31350826128816b1c760824108820f041639447228e390b96173472498a11c9614dc50e861309a60feca2342518016008cc3681808413625c324816b00ae150c32c8e490da206a41048e510d0a14740b58e3b08860624128882731460dbc36c887d00be625236cc07b00f228e47208e390da70ff422446d18016008c367d85f030119660b58e3b3142392c00584a11c8e018c025978d0a36018402b80230886393c0d482f3030238f42e085b522564e74720464982d638ec00586653152394231dc2111c7516a610d821d31c913fe9ab8e4e893f008c16d91c688ab390472184551c8a55c424f4455868e01ec0ce98eb046a0ee4055806b00160f2c1e683c508aa38dc0d987d5088613fc22f82dd12d913fe28b83b900461f943f58805105a05b412885a50cc618ec32f8e5089e30b747218443033a08d403584f109fe39141e581b3083e2c9227fce430106127a278c08308aa391424fc19d31d60ee4055800b072e4a5443888750fd21fb422f83d11c6d1156221819d31d608d41dc80ab00d6002c1e583cd078a38dc0d987ed0fbe21b41fb84551c82250422f87e5100a4544c3a445592a21bd48f842db84ea040c40942818502636c7204169a0d6391a086c10d02d2394a0b7c6a505ed05a69428e4f0a66158472180ab0ce619f47288e3b206e08440b78e3f00be05a4359874506da0d9c7228e41077a426cc5d423bb0e6363a0b7c36b317105a6055802300be0d24c7c98851c82363c041836700c6036a086ce530a66040c08682f50da2363c724811f094a54b4723411f8aba18a42b0410d8a6641ca05ac00b00461694059c0b5030102c66c798c71b1e02ac72183611caa0d7c72280e51c7602c405980b5834e393a059c00b004661740c040b19c6e02ac721835d1c7e0d8472a86b706be391402b8e4d015a065408685a50962545c723407382061b6200ccd8f016202e405d80b30032008c039836123bd00660058029003200ac04287071c96394c2908e490da25152059c067319501ce71d8d8f1c86004c28b80b31c7e01cc0b4811f0ce602d43a4411f877238ec6c780b90a2e008c32f865d023e16942fe93631c7246b4b2341699b1e004c0c88b08823f145c01181690cbd01ce71d8d8f016638fc28b8023023e197c0398169a9e6392c29098ef1c9101ce011936300e638e208fcd8f0ce6490c05ac6e30da6554c72440b3816202e405d91f880e702e428b865f2a6616942fe91ad1205004e1b5836d1c7e5334722400b816a392408f8e390016149c290851b1ca2392c72698bf29e5002e08f8e39002638dc05981070042009c011800b1ca2127c039816f1caa0b6c29f80db02d239349b691f701fa38ec7218d8f032253c20b4c073001639440b78e5505b605a424f80131c6e02cc083823b1c7608343a5423b816a623c724416f816a392411d8e3f0d7e002c728807302d2127c0098e370166008401381c1041a16a471d4073893e08ec71f80b51c92004c71b80b309e201cc27f8e550d7e0b44722835f06ca390c720875322c6393441d8889272e115472590611c8d01ce06c849f047638fc0058e51016a39240098e37020e02b402b80ab1c9a390c367836106b605bc72a8e41101a1afc03944ff893e08ec71f80131c6e02cc083836d06ce391472082190786475a278c49f047638fc0058e51023e38e40098e370166041c3098e4b00fa13c427f8e5506da391410c91be89ff13c408f8e39001639443098e4b0bfa127c11d8e3f016a39240098e3701661afc16884cb1c8a1c2c1b28e4089e3036424f800b1ca2004c71b8107015a015c0558e4d1c861b3c1b0835b02de39547208807112a13fa24fc23b1c7e002c72880b51c92008c2d28e4f093e015c05581691c9a390c06c86730d9e0d841ad86591caa390435f9443238613fa24fc0b51c92004c71b8e4f0b4a002c7288021004e127c1068e3b09e216a68ee8ec489e30364957449f802638dc11d8e3f0782004c71b8e4f0b4a002c72880b3020e127c72a82db09e263f442b449f893e08ec71f80b51c9202cc35f89270016394408f8e390042009c011807d1c9614dc309959901b5127e0058e51023e38e401180d9093e01f472586130cc1127e11d8e3f002638dc02e80b30ff245ec24f8e5506ce))) (q (q (ReplayFast.packedGroup 6 0x38ea0e2c5c31caa058c71b80b51c92015c00888a50b6e391c0b58e4d003241e49c0416b802212bc6c74163816a392400580230d9e02d4724800b00466194c2f8186816b002c01180b50172071410485a5030261940c340b58016008c727823b016a0ee40b18e37030e05fc2dd81a70c7639420b1c0b500e60e120b0c3b90016008c0c4816131b902d611d82751c9a00446c7805700e638fc1a484ab021a39542528e4704a202d4bf2816a816b062400580230b4a058c05a425180e638fc13a8e4d046600446c7805706920b3c8a587e51076222411d80ab1c9e002c011806d000e61a42478e3b0b4a092471b821b1ca214c49574249834e060211dc0731c7e09d4726823300ae0d240088d8f0156002c01181c5041216940c3818107720624c4042338d7e08ca104c23b0a42149c72582091ca108ee13a8e4d00ae01cc71f83490156070437082338d72043472a420984ea393429880111b1e1294c61987b0ab5071602b80731c7e004411d40b5830238da039c0111b1e02d47269219016a393403980d90022363c0e28a2f3169071605a8e4d00220aa46c7412189fe394205ac07306d6395402b925d00e60d8c72083691c8a0dac72a8057016a392436b893b1c961c2c1738e41015638f421b8308816b02d4090816ba98e392a090c07306c639041b58e550e1602d41b48e4501b2015c055836f0d4a526421d8208816b00441248d8e80e7019c01180731c9a457c7258121016a3922090c0731c9a019c011852f01b600ac3838e530dae49c205ac0731c9a02d472885310022363cc618560816b01cc72680570022363c00580230956394c0868e4f1caa02d42d48211043638ec71b81a702fd02d61a684570a4201f405580111b1e016c00580230ff2220c05a8909091e38dca5a83cb30c502d61a680ab00fa00446c7805b0ffe226494f87e505ce38f48d78921015f19f4396855909ba1322039c0111b1e0aa403982751c9101ce02b80ab0022363c02d800b00461b5c17384ff1c7a394401d851d00e6395414c834d05c20ee42d48e4f1276392c03e87d50a5644a2039c6d7004614f405840578242393472180b500d202bc0398e5300460bc41758e3d1c7e015c3f2914b0a32516c7208e550a7a472a02bc0111b1e015c0058023235e06240ca82511c9d048672180b500d202bc0398e530022363c011810d0a5e39548e585611c820d4c1758e3f050e0bc41658e3d229600ec3f2950f038a38ea05ac0731ca608cc09080b51c9200446c7816b1c961d0c124c4a51c8d05ae09080b50022363c0b580e5041338ec2b081c58cfa393a0b5c07d00e604840868e5506ae392429480b5015e00446c7800b0046158472798c30cfa394471d8211124e07041dc94b482430b2472440b59c9202bc03980d901a6033472980111b1e008c17882eb1c7a38fc01d81211caa516c41d914b11121f94a878e3b095239348ef852d1ca2392c4849397016a38da090c01102d6363a057c0730022363c0578e3f0242392435f8e5502d70434c73412182421acc0e28e4d26fe41ac49d816a838b00446c780af1c7e1acc02b82090a7614f47288e5506ae12bc72384590936393c2df81c51c6d08260088d8f0d66134a090c0731ca60bc471e80af1c7e1acc011820906fe0484726849f1c9202c402b80111b1e016c28b853b0a6a14f47288e4b1caa01f41ab82491c8a4e348bd97e6893f01cc0578e3f06fe048416442098022363c0398e5305e238f40578e3f093e03640908e4d2432393402b80111b1e00ec29d853d1ca239541ab8e4f0412184c8fc8e368c2714d4725807d0a76394428b80111b1e016c0058023041216fc8a191288a570624128c2511c6d127e08f8e4d0022363c359849f1c92134e32d98b4893f047c164ce4d04eb0044c38421fb1be38ea104c211043638ec71b867b28a505ae3928512816301a405880da82431acc011810d1caa1afc724852f120e02c60158498815f09d4039c0111b1e008c38380af016238fc033849f0242392435a80731ca904860088d8f109e0482058c0af0e0e008c35b86b91caa39241b08cc6815f02bc0088d8f00d2631a057c0af1caa1c1c37980110046087c0b58e3f0dd608248e580db1c8202c41af807b22c639148bd80111b1e12c47238e4f114a170c9c68e5082d700446c7816b318d093e0c4817e82d700446c7835d0e0e008c0b5421f8022363c10498c700225b6c6c742098e0e00446c7802301b212ac724816b920e204a057c7070022363c011807380e6204a02fd76b1c8901761a687f880230174729870700c6008c1048e4301f6017c02b8e4d00e63954008852f120e0d7c2b08e450f9262fc72840118412390c1778e3d05d238fc011805d1ca61c1c031805f00ae39340398e550d6e516c41b8873015a02bc0b58e3b002263141af88511c89004672482091c860bbc71e82e91c7e008c02e8e530e0e018c02f80571c9a01cc72a86b728b620ec444800b0a5a14c47258e51272e24242d28e370022060202fc2091c860ba471f805d1ca6018c02f916f06ae393472a86ef043d017e02e8e530e0e008c1048e4300c6017c72a80730dde087c726405f80ba394c38380230412390c12798c50a2e0ba471f805f05de38f40b58e3b0d6e516c8bd82c931c61fe2164ce531c7e1adc395807d064a392c29a86ea849f082472182e91c7e) (ReplayFast.packedGroup 6 0x4c06e80111b1e015c71e805b1c9a4db471d8191235e1f94402816d0b4a466c729805f2e56395202fc01300b63934081835080b700d4724851d0a3e394472a86e309fd015e01a8e4900260b8c16e80571c764db428e812080af00446c784f108a900d60068e370026004428d85290a4e39349b680199caa00647284001801a38dc0088d8f032a017c0004009850a636a000c009000238fcc3c801301ba00446c7805b225200d401e803b00e6391a000c0111b1e003471b81950012000405587e48003004c06e80111b1e01b402f800100ad02ae8a58805001a38dc930923b30ed017e009800d1c6e083471d936d043639440088d8f095e391cc478e49114a393a02bc0571c86003471b801301ba031c0088d8f00b61fe489494bf22f600142d282cb09161accc804057801a38dc00980dd0022363c07f8e3b041a47e2004c01301ba00446c7805b001a38dc722821900121fe48bd915910fa1f9402b80c70046391c02f8e3f0786249c10a80af0d66003c254943f1c921694912405f80ae003471b8e45043200446c7805b00260374004887d0fca008c723805f006a00ec039ce3d051e004c06080bf0022363c005803308b20b9cc688e4880bf003471b8e45043200446c7805b002603740048808804700446c7803d0045002602b8e45001a38dc00980c10022363c005807b00fa00040048e411c96017c71e8291152a391c01187e5100a06549414023802603740088d8f0016008c257806d26da087a02fce450022363c0068e37032a00446c78009001a38dc10c801301ba0efc05a4057801a38dc72282190026037406080111b1e002c1dc805f1c7e02ac03d807d0012390472582950166391c54a8e3d00ae4db471d81910169015e00980110a86015c08280111b1e004c06396c500e502d60b3913b235d02ce00980111b1e02cc7218103095e3932059c0ab00120ee40068e370432004c0088d8f02d64db471d819107e6059a057c01301ba00446c7805b1c9a4db40818e3b0a1e390a055c00d1c6e08640088d8f0772015c3ea8e4280e7392425986cc80af015c009405f801a0b1c1e9405780220b6c6c7400d802600340818e4d00be00446c78e4f0b7e4862006c05f00ae390c0068e3f00be1694039986f1ca101ce1a480130a4e01cc10894e880e7004c06e80111b1e02bc0e0400d80be004c06e80bf0022363c0058023001a05fc3d583c900e6392405587e508be0674a7440ab80e63924721800d10de008c005817f079639141dc801308ce63aca7440738046002c006817f0792017c3d58013018e171c2328378801b017c02b8189002603740088d8f001a1f948d79174801b017c0bc8e430b4a00446c780731ca200341a683471caa6354720400d8022390c8bf8013018a0034359985b05ce40f417082811c790036293887f002603740088d8f00b6123c254800d26da18ec43e40738026004400596c524f9017e00980dd017e00446c7800b0046061c0c0818900be39240398e43015638fc1e583d10792391422f87e510de629c1dc8013018e008c23398eb1c7609bc32f40ab80be39240088d8f015602be11998e6815701cc72183490022363c02f8e490016008c0c381810772004c25282cf0956391c8a58e530fca62f2039c05f1c9263a4009405f8016008c00980c70022363c72782492482017cc60810480bf002c01181810312061c00980dd018e03040088d8f02065504721905f2d3662cc1a586970f52017c71f40138016008c05a8e49002602ac29d8e510422086c71d8e3700e602ca055c073015e393405a8e49002262dc6c74073802602d472480731c6e086cc784073816a015ec2f8e48802702bc72680111b1e62d405a8e4908b2004c7208083016a3924034802300ae4d9406d84971c8a0d9ca41405780ae02d472480af1c9a14f41154013815e393400980b51c92015c0398e3f069200446c780ab00b60a1ca5d91cd0d66210c2578e4708b224ec9338e4b1caa1c2c18540af802602d4724806900ae01cc71f83490022363c05580230a5e02bc086870701b60d9c720816129761acc258816882c302bc05a8e4900d214bc011810d0e0e036c1b681c4815f02d4724852f00d200446c7805700e638fc0558023015e07149b28e4104121acc8358e47007a058c44b87e922f601b40b0912c82c702d4724852f04121acc24c845302c6392c72a802300d202bc0e293651c821c2c00984c909ba1572104c1631c96395405a8e490a5e008c03480af038a4d94720870b00e638fc14380570692458c419916d061502be0b18e4b00fa02d4724852f002601a402b80731c7e0d240558023015e52ec10486de815f015c0398e3f069202ac0b18e4b00fa00446c7805b00261ffc44c8e55016a392429786b320d61264b4d8e4708a6393c01e85bf225238dc0c880af1c750826009805700e638fc1a480111b1e02ac02d800b004624a4493800507720f0c894824f1c6d0716722852f0046086410e820f1c6e394471d85cb251d058e05a8e4912761acc72a81631c8a02d4724908f0026015c05580731c7e0d242d282d130ba38da0b1c0b51c921184297801300d2015c0398e3f0156008c9b28e4120be24ec35998f91c9e16fcc088e3704363942009ce4f02c638dc28b80b51c9201a402b80111b1e008c2e18e55038a394428e85231c9a392c8af8013240e)) (q (ReplayFast.packedGroup 6 0x5964ace8c7d191e0b2c62483e70b511bbe20a960b2526324ca06864883cb1bbc2a181e50dc61d2c13895870cfe17bc2f58c932b3e1bec883958a8e97150c37786828dc70994a1441e58a862c140f28c730c4e19fc34185e919261b8c0f28c730c4e150c33f854d18ce1d142f48c930df6177463e87972fbd1d165bf84130e8507962a181e50cfe1bbe314854d18cd145664787410e663bda0f2cb050a86153463386290d0608d43a28c7d0bc6324c3c692f3121a243c40e88a90dde1e1c09586f50b124f442c68bdd0aca321423687290c2e14540df808703c91d1631487870ace49945bf812b0b1222ac37a8743a0f62f7237ac4130e42248a377cb7f0dc709acb2646e18bde17946498c7d0df61b7ead993528db300645ee46d7a5de4f642b986d189ce13a2367c56718f91b3686985ae8d2f09acadb46598bce4d9c1228b048cab1c0c3dd4649ad1a323a31dc2af051d184e2ad89228ba7189cbea45cb8032323a2e1c7970ace16ac45c961e8b534fac649415182a2400a2adcbdd082600545bf452b8e4e0e048b445298dfa51da080c1010aba19fa292c71926e9148e1ba86f50e6657a439091208a4304bc0f3451b8e5e1ccc6ba45198f4e175a288c68b0e761b0a287c6552ee91436209808d20a20caa27fc723306d13c6976875888b715d49e493d90bba192cbd3927f2fea044c9b7845b298e174c342913f2a9a0e5cb77893a89cf19fc836868089a71a44b7c44c980aa165c859815882430e5c20f8120898f073cb86449f85ee123e1b482e088cf18d44ce44658bd21eea22fc41f0799115e5ab8d610bc2353222ac0230dd1114e3178206887716ec91c43f3a2421f421b6c36d07af14fc3a34191832208348d343d58b7652a21b1c4810e4a0b0c04e836303a20d048e7834287a31e6c45988c91ee90f361cb92dc879701a4bb743c59c16138470443c39cae3ca21dac465092d0e16016803125d21c121bcd44f06f204ac0978b0286f32cec0948c7086cf03cc05343638a2a188c26d850c86ab06941e9435184060134100434f80fa45121a6d24507a50d1e1369110865f193c342852f0bb10c2e24596b722150c2694082c1015d0b6e08981d4814703cc02680a285a3119424d40b985821f0c05c933107690b2e16e97aa85930b743d486ff057a2f0a15fd2cd27150aa631c8a848533349c3918c2c852b152c273973e851f4a043564119883e5a3c08c83d6850f15cc2bb960082eb05d41cb95e2850311fca7f42758ed64b7a128c69709261b9a024c053009206e2127c729068508ee313868684671c7c687422b8a9a4f1a10fc12b25bd0866017801f02a508561048ba7025231b2104c12b025a2de20e2c0850a6e4e0a005c00b1cfe39e418b8e7c8387070c74f819b1b91070e0c781951b6507066a8863d1ac505ae0b58f07032a37820b5c19d032637320b4d09f0cbd058e24586c882c338b471887c91c09054678284af1c310486a3b96bd05d6112a086c7290ab90416261934f0c0d03fe37a8c8e81c756fc6ef40dd8ae6600a05dc5e125e102e623d84830b325cea05bc4130e4658f205ac7192e5902ce39686f70eb102be39386ae815718bc4954073ac9e06ca036d2ab20b25e6cba7405f857e05441da405d81ee028202dc78714a5015e3948510806b5cf43e540238efe1ddc1ea40198e4e0ae46fb4013826a043ca3340118a3a087443e400d81d60172003c51d01c613842ff81c31032205444c87f3098e001c048400b80163f3418e8f9680170c7c18d8f9480130cbc000c00d1c6e008cc6780191c7e003471b80111b1e002c71d81910002004c06e800905c638f401d989900da39043f2880507fa0e1c9b18876801300446c7800b0002002400940238022363c00580010026008c004ce43020a0d340048e551c9212ac0864023803238fc000800d1c6e004c0118e4131321fd2011c0231c8a006471f800d1c6e00446c7800b1c76064400980dd07fa38e440791c08047004c0818e4d003238fc0068e370022363c0058e3b0322000405d80b701ba203c03687e510aa528200cc00106aa0d3c7228e4130ea003471b83c10002004c060916f1c9a00446c7800b1c76064406e91c1007a00ec7238e3d0d4a0aa2005c01326da00446c780ff1c864864004c001069639141a38e41069a39541a48e3f016e003471b801301ba031c05f80111b1e002c3719047078a0f3455481950b4a117cc6b87e48003003471b801301ba00446c780010172002402d936c80130004008805f0026041400c8e4b1c7600d4724800d1c6e363c0048e3f00461f94402914b211e24ec2d286b33192240a00cc00d1c6e004429285230031008e71d80091c7e003471b80111b1e064402f8013020a015c00080351c92037403680230006391c83595170d6616946d390991205002602b8001006a39240048e3d051e4da440b4009801a38dc0088d8f0322017c721801301ba46bc3f2917f00e60024720407380be390c02b8001006a392481e90470dae453202fc0010172003471b801301ba00446c781031c9a016e02d98ca80af000405c800d1c6e004c06e80111b1e0ee402b8e3f00be03fc71d81912279017e00083b900ae38fc02f851d1ca2150c01a8e4900260304008810531de4e1202fc00d1c6e004c0088d8f1c9a4db40818e3b11f2390a02bc3b9006a392405c800d1c6e) (ReplayFast.packedGroup 6 0x7942ac855b1fda0df463985df19261e342d48f3486fb075c2c290b329123b7c09581e3160a069c7bc433f89ba202c62c81e50ab615ec4ff8a03092a59e4c23861503a21f0c1be8451089610841fe929d067d202e21793032b0d20260f2907b0ab51f7e31a878d0ce319243388c930b4a079464585512a92323c3a0935521c641dc29880c30cbd1bbe3c281e519161c7c2a786672176233c2d4855b11ad05a611281688daf079464585510dde24d460586d68ddf07948be8c8a8dc310541e646498c9231f234bc71f2b51192632486711925180634894690c021b9a338c1e5217a322a324c1e519161924647865ba0de57a2324c7a30dfa19242db90848c931a4437e94692bc218061b583d68a530b7c14f4523a8ee312221dc5291891079607f8c9303ca4fac63e41e581fe324caa485a501fe324c0f28741191e4d5439986f709161c0c80a434d8f0e4b7a0cfc5e90b390476b05917281ff03fc58283f107d23164624819f023a48e4b47411d833e03fc58283f118b2047434b83e918920794325834c823b067c07f8b0507e2316450189ff03ca04742e583e91892057c117834d0c9631f40c0865b02224c8c639434dac1a5a3a08ec0ff160a0fc462c81e50ce2067c0af85bb087646a463e865b022204741a68c730b4215bc642864d2da10d360cf815f0f1a079431a85ad059722e4300419f81fe2c141f487de81ff1e340f28635033e31cc07f867525e617944858c7d0df61924821856726fa31641a695e9082a582c0af86e081ff079431a852318fa1bbc62c83e718920b2c07f46ef83ca148c63e86510c9e1e343c2863513fe280c13885cb16fe1bbc4ff8a03089a114420a837d22e6104c5ee45cb8c564b0c96c45238a4619242e5465b8ace079431a918f214119260f286350df6463c9be45cb8a46067c639856703ca18d462c834d07ce057c62486fb1019148e13282712b0e1bec3c281e50c6a4114ac587330e42172a1a6cc5907ce31240f286352b5e42843998648833f189c2f5819f028e120c2d1419f8cb60d3413882650bd6202462c83e718920794112863513fe280c0cf93232a524804b0687812082446429f9069191e148cc068bdc8cb70d341388c5907ce31242f5862703ca193c2b982cb0cb65ff2404c34d04e231641f387df9892079431a86fb26fa411420a87330dc30f4c16e8c8e869b17ac0f288090272051c1a681bb045e1f7c62c83e718923ea41f38c490c4e079431a89ff14061a1c2a185310cc215d452e83972dde1b823efc5eb13fe280c97d434d8bd627fc501834d18920f9c97d8c58869b202c40481a10bd6189c0f2863513fe280c03886fb101e0d3434387df0ab9203e4068c588cb7196c2cd480da6fa105421c8f6b07a60bac7c6480b8bd6189c8c481e4901317ac31381e50c6a27fc501932327b2168ca9481bd036e11742bc804b045e535c0198661223214fcb8380ff991e03fc39990448fff05140de47fd8bd642423fdc62b21b11fce092921a8e8b1a4495f45a9803203fa28ac43711ed07963778515192616a458281e52272323c3a2941f12261f843f987588e8b1fb428ac5150bd2178c6398c7d0ace1d1437787e518ce11c49d39587254e49ba3f2c72520991d463e690bf0eb9087e3c3821e8e8b14542f18c7d0bd231cc3a286ef0ea11d163cb88f311e222a482193530db2319c3e68629082a4b643a287e48ea31fd40f287508feb1bdc36b47518db21d62377c71f220e18a463346d98e661b5eaa48c8e8a2b16a458286d718b21d0c5bf87510db2324c377862718e6055c09585150dfa3bd2377c6d718b21b6464990ff0e862dfc2d48b050d02097c3778c7302ae04ac9f58c49160a31f40c281651d411bbe36b8c590d02097c33f86d9192643fc62485a9160a1bbc64287f518fa06140b286431e851fd6ac984e723391b660f286d718b21d0c5bf87510b522c143c687f50db2441c89c8c8e8db316a458286d718b21d0c5bf81e50ea21b623fac6270c3e31cc642856902564eba36cc7f508261b623fac6d90e421e149e387f387d21cacae08c488ea3595c3f647438c56609236bc5a9160a0fc464983e50f6e1e9462445a98b521b5c633874318fa179433f86810aaa09c462c87f32e4631241f387508fe7316435d8c9307ce3124b54817920951fb637d8c928e871d0c649874b8bde19523a1c7432af61e5c2d481e504e2174c3408c730bde324c37d92f3121a244c3f087ec8e8716a40f2929319261d2c48689130fc21d0c62c82710ba631cc37d87ed8fa21f9688396628fbf109c21285568fa31efc7dd84508e8707942d4929319261d2c48987e10dae319c37d903f0e851d5e39595c08e971e5c97946e1991e441cb2f46d78b521b8463986d70e9631f236bc5eb0dad1d2e2d486e118e617ac33f86ef190a1d2c34082652b0e316438f81e50c861d5c9498c9322e2597c324c4150c911d5e321960b22e21d4632a8c9289cf15cc27346ef94ba531c96246e18e96316438f85a903ca1e1c3708681046a0994ac387c1123a241443d90430fc21bbcbeb959d0b97172c5ee474b8b5209c42e986810dc231ca2d4c1e50f86189c315862918e62dfc63385a918b209c438f878708a20dbc1c08bdd08261434a0b9337054211b437986b08b5318a4633871f0c4e31cc3c3861f190a18ac5bf840d123a241482187e10dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9423e8c1af124909261108248899b187c26647c78bc25ff239cc7a717611cde29c95668e6b18a4a1c41fb8c424b12051c1fb01451bbe2b997f48dc31c0c5e046d9a1665bea36bc57b2add1b3e1cd976c8ab71c84652454988c25762293c7852b15148e00d977689971e24471437388224aea1b1c3992e3d0b4622c84630b4103ce079929885931e143c48c86848f4ce498842398ae643a4a7b81d483cb054c0ab805514b905463bc953e82673c140a88fee823b1ddc3bf82d0811f339c8c84039811e316401c8c8f03ca322c08e813304822dfc00c84ca823b00e46478523023a324c1b18c73011e31644ff8a03119e2344454890f07ce1ec4624876b0f220fc42c38c7d160a1bfc23682c9112504ce0f292b5191500e60478c5903ca322c2ad813304720dcc123803886e70794645808f18b2047464985232862244c3f083730e6e15443af413383ca322c0478c59023a324c1b18c730a46156c0998c6704822dfca18891511aa244c3f088db0f1e152439a8725207e199c5ee8527013e1b043b792c88ab70474649852303ca322ca188441922a235495a403993fa28043fc8803023a324c29181e51916023c62c836318e650c448a88d512261f8401c855108e240fc3378c6717ba09141208725160a2dfc2ad809f18fa159c9644133a862244c3f0878f0e3e153cb4a84410ec100e608e8c930a460794645808f18b20d8c6399431121a22a42c685870ada245446a89131122154425e866f0072091412081328ab7148c08e8c9303ca322c0478c5906c631cca1889130fc2154481f8bdd122a2354337824116fe1c9c3c790bd0c6a242c82186b308da11c4633809f250e4b2449d8565261a530c6244523823a1fb21b1c11d1926148c37d83628a470474649878503ca322c0478c590c5e18b43108b7f2b0e319c64282410e3e153c31c90ec86c70474649941f121a1e140f28363023a324c3c687c520f61c5c63386ef0d9e464208ec55b191e1bdc0f28c8b0aa204743df87950e6643043ac85230c7a31f2367c08f2b0e079464586350c725434642455b83ca047400c855a8a470794645808f18b223c447d904311aa4e24337960b048a1b84582411d83ca322c2918c670a96047232cc63d28f5047632c811d18e60794645852318ce11c438187b90f4615c463e4659823a31cc0f28c8b0a46319c36b8b7f0cb21b646018c848cb3148c633811d18e611c43c381e51916023c62c86590d9e4e9a36cc625220d1b5e23881e51916023c62c82410cde233c45493530b1a31f409585e7160919c600a86498e4e49da08ec70303ca148c2ac8c8b18ce153c38f808f18b204742f68b051a56362437b95e4823b079429185590c9231f46458c670a9e1c7c6c287b90f160472324c5230bbe07946458c670a9e1c7c0478c590ab23614ac68d2b28ca2dfa31fc7a325cd16a6c208014823b0794645808f18b21e9431e811c8a4749940f28c8b011e31645bf82410b522c142a8866f11a61f8431f8bdd207e0f9437985228c7f1c945bf89ff140618fc324847d300660e4b32877d28764102324c1e5011e09e45828c5919162dfc1208c7302ae04ac75b463f83ca322c0478c590482154433788cf11522c1431f8c7d0bbe31cc0958ab50b125604642876b037e188c0ae86350c9118fe0f285a50be6184e23e95f28b5316a487d8c7c8b53023c62c81e519162dfc12085a90dfa323c2a8866f228e23322d4c08f18b20794645824128ee582c553447394e25b3a047c47319260794645808f131e31f2239c08f18fa0794645863d0dad10ee236941c86c72f742ad872111ad0cfe1c397b6811f0cfc5bf9265011d0a5638b933c811f319c0478c93052a18d44088670852b319c0478c9303ca322c2a78295190a18e42ac868f203e177c639429598ce023c64987f503ca322c2a7871f067e2dfcbab84bf2cf25904639878708e223bca078295114608d447d87d0811f0794645854f0e3e0cfc5bf89fd14021e1497a890d12262454487889d0fc22354333866f0c6a084430986390c7e0c542d48c850d2e1d84bab873901d612fc3fb88ef25a21fc4239808e867f0d8c3998c8f0f4e0cfc63387df190a15ec311843b0db2203430a8c930f8e133c3c286fb0f62243c37a8bdd13fe280c34887832b4a595221dc3630e66323c31a843a8fbf07946458639101910ee3ef867119261e6421d480d83ca322c80c86d98db20d8a19fc3630e66323c0f28c8b101a203c19f8c850c721bbcaa48c92901f18d433887992daa3122406c1e51916153c38f84dd06c61ccc6478809192643ec3fa8b050ab208fc9b386fd1b1120263c2946286c70794645880921f6324c3c287df06c6319c38f854f0dde44e431c8c8f190a0cfca3143638f1a1f7c3c281e5191627fc50192f31216243c82186f52ff61f345ee8c85082a15ec311943d02ba18542678363307d20260f28c8b160a203446788d3119a1f84821880f19261fd434b8c67101220463ca87990876323a404c81d03ca322c11f82a90f96321431a862302ba20240df81e7024a04aca4f8c72901f234448792f4901b07946458b05101708fc95a44cb83ca00521bec73309e10cfe3d3857b067e176c2e886b30bfa0df42388c730d2217844ce97092f210df60f28c8b0a9e13743df85a506fa132c4778295113e078c11f88ab160a16342f08c7286fb) (q (ReplayFast.packedGroup 6 0x27e437c911d0e7603fa521c06500c6049409781b304ca268a400c06700ca20040a88a372dd528ee034806700ca28ea3eec0670e664ff43ee48018e0620024a8c5e9255204d2400c0d1019e10b4034806700ca20044d98951142612ac51dcf111e39284e033806500c637bc1e08dc0936701a4033806500c626cc1df83bd1b7e12ac78948018dc2275c40087bb2d5617bc09a49dd81a20304033806313ba284c17f82b9071127763818a4318ba2774b25806500ce0f4c20a96112d5a28ea5bfc0672f552cee03280631dfe370c0c98dd8961357c414d4b0580ce019476183c11d3d2bc606980c1240d284e033806305f926ce0338065135b0efc1de8f1a92a3019c032892192423eba48dc5f901c5232638c872d0eb1229613396b2840b0154102488d8bc204d2445c7910f26284a398c3870e6122263728e291d3a401a3fcc14926351cc613684508dcb428c3fc8e1c8dbb1c9423e862d29bd1b6e8149381200d14d620885348d8f1cc42a387588d8b1ddc35645c78c5e168a2c3c71f27e912de52a95d484bb179412e41d983b2077c0ed8eb483b300040ec8e74892f0204acd42dfac66254464042cb811a0002005c2cb05be0b7422c82cb05be002c24b80d7030e046ca6b86da80170ba416582df08b2012c17682e500c612542df800b0d8a453c1e5c0c3243d0b7e02584592bea12642e785c701b2031c8a7817922260b82165c45905da0b9403182df07960b2c81e95f52efa126449d80cd01b2035c170802d052e0e1411c840485970f2c16f82e90096116417682e500c6161c00580cd092a0b5c82082cb0db5002e22c85870dca125c2b985e1210a1b140a48139222600cc041807f0e0e0cec00589ad13aa0f8c4d943cb85be0ba4025845905da0b94031914f017e031c07c909d0932125c36e82d7006615fc36d891b0d8a0f2c45284b68d8b161c97887c3295d12de22c84990b0e125c019857f213a17542ef84b68b0f121439294ae896f116424b80330afe42742ea85850b2e164c22c849708a2222216fc04b05be453c031804b05aa116416e94550736009cafa8a530d1215fc176906509325df4a93846d090e0b94163806b2d524bbc0d785e70bca49cc96b959f287a1b1425b888d112222a448986c70aa2161c6a58c711a921bec38c8905074e3e8a2c3d4fd1ad6161c3b592f28d8f358ca7e8d42896f12e425b86fb0aa235c2362caf10dee12e4446888b1152232436286c70e5a1dac2c38d4c95e31e3c88596b9226d0b7e22c804b00c602fc06397550932125c16f86dd14a51836251860c959f3ff480684a1204114d64b2812f0a692a5eacc868481df03bc54b4ab580ee01f473446118c2214dcbc24a9781da3da2075c0eb152d2aa63978ba2952f110ca4a4a858f56175ca56878114a529be82085a094a730acbe24a2f9026167a50ec7831417160c2c080328787395c1e18e5b09ca3ce2501d52f29121aba500ca01081210445c94a01989a10345b949ffa07a0bda4fed6e119112796ba68e32931f36ec6e9820d1b71084e1098f0b04163bf2109c213041a3d4a19cc339040d25b6666848b197925463218c789283442c95980b492573ffc7e7870b1fe921fe43f9088924f084410d8f0892430f04791491b80c6011cc07491997e22f7c1f08af29223040c2b049098f8657da374c77b0efe1ba2483d0b512a612d2481c3d111f3233433348f78e3e24721dac3b50de123bec01877d257d238e38c8bca91a712642ed489f8a9e1d8244cc573017617843e3881308b2166a44bc6f3300d22562a88f20911343ac05d9628910f1944bcb48858e3200e2441c72f0e324f1a440c02f003e056a0bdc17b024521febbe94ac856f5aec5b742ad855a0adc0194877a166522210ac215167204bc57f48758ae613a2439c873303204ac0948c7490e72cf456e812f160d21c6a8d8c8c90df598c467878708e2152c99e866f03c25052436c7870f12313a42acacf10aa2e041f88b7090ab2b3c1f783eb173d11ce239936090a31c0cc03484f9f8a4c62421c10f265d20fe3bd85d68a6b4f2c1d644618bb217542308535213920ee1f180389073046cc4342cb873a0b2c3c08069102659542cf839f072e0b2c02a804b092e035c7ec47098ade190c2d54457a60200e2165c8390bd617842f6818908ae20ec165838b090e15bc3c887850c8616ac45a88b9117a240449a93950e1240e241dc2cb20be423c8cc878d2186346440cc6fb0a9a2062165c2cb23323562165c4870f2215bc32182cb0b55115e2c284871076115c6b9856f108520ee84784970a7607ec82f8487107e213cb9e87971076430c696484fa11e417c24b853b107e15bc24388438c6e1e5c2d588b711a24ca241fc1fb1ab6430c41f4435886a158a41fd5e71a3e5cf4b57483b8ade5d24bf948399072178424b908f0a7607ec2f685eb1076359c0fd8af11ac920ee2f085ed1072423c24b853b03f6436c82f8a971ada154439790269073178424b908f0a7607ec82f85ed0bd6430cb9e86fb2e7a1e348e8881710331c6497989130fc2437240bc5510a9a348240ac0cd2ca9204e09c814700652046b6590d0901f1c844f2452188221482288c7950a2104661cd8118901b0d249af48038f2e5afa3fcc4a71c211fde38c97ee8feb09c4a7147ed8c3e415a291c02d0a45067e313819e8fbf1ca487242518f4e) (ReplayFast.packedGroup 6 0x158e1db81348647034408f82f1212e034437983230882216ca0f89130fc2047c00983811856049448b836f299e18ac2b189bd0e421d842a687c50e4a29222b1c9130fc2243445480130702449c2c689bf08e21c8431586f306de1f1437f872514b61d6c3968a5e88832ec433b832301a21bcc08f80130ac60e044de87210ed6279c22095748ed719dc0a194711316284420986798f2646422b1c0d10ac619e408f45638cee0c8c06886f3023e004c033806500c6008400b87f502b606cc11a844707a6158c3b587930fba31244eb456380ca019c1e9810f053601a42b186350bb615ec31c89ee8feb043c14d8323002601940318263036604943ee876b17811f7606886f317160c8e06886f3023e0dbc009838113a21c8419187dd2c92281420787f50bca0a6c2a893368feb018c032811f002622343fa82630366049453a838113a21f74502840f2c921c849f78a8a911b1f7419185eb11191fd64d187dd140a0c8c08f801300ce01940318021002e29d40ad812f036630ac223829b07a62894578855116091f7608f80d10cf30bc484b4323823e004c1c089d10e420344178806900ca018c0dd89f304c604944d184130fea0ec47be87810ef629d42eb8a8b02df159c1a640d181a2047c009838113a2019c03182fd0576281420796490e420a841b789230f82433c4268323060605bc09283ad071a4d1c512416f81a2004c033806305fa0aecb2480650366098c08f8013070227444d184130e4208d41388b0881a303440b787f4872b0b04393839481a303440b7c06700c64eda068c0130cf2034461582710bca533ca1492d90c6a107c20a91091262243c37d8b9281a305bc03385f12f56043c14d89f501a21e345e040d1823e004c06980d100d2019c0328063024a06cc22382630e8e1bac4bd957713ae27e44d987dc93eb55d44f349ef942a27ba33cc0d3018227d42ae87250cf127d608f80d312211fd642d801300ca018c4fa816f8cee04d208fc16f01a603042ae811f241505be033806302de28646338c7d05fe0bdc878806300261fd4313806700ca24e435281510b4131f603180130fea189c033806521e2316417f82f70d4a16840a894d113ad319e0b78a190026019c0318021002e45ac48b82f70576054a4eec06900ca018ca6a8f2713ba3cc250cc16f00d2019c0328063143231f464086770ae643c408785db0c6a0bfc17b8c85290e31646334c85819e030413b86a52f29320650c90f1026931f650c816f00ce018c17b8c730cee0aec09a4c738536019403189710aa2070a50cc29b02de033c0608a1914da246c33b89711272053c13b82889237033c060806500c604d40a7814904ee246c4b84a6daf6a004a50cc16f00d2019c032806314da19dc2b98a19021e176c31a8c5918ce0fbcac889d698cf019c03280632b22253262cc3e907c6251a50cc6770026033c060814f14312f764a6949b28dd29b60b78013019e030409a814f0292286613b845082df05bc0338063143229b241fc781107d2f0603480650df642f49d7863529f529b60098021002e056c60181588883019c03283d309ea1054536416f82de004c03180650366098c11a8bdd037217c403382ff05ee1a945dd82bb00ce018c17f86f305362f0403284410c6a31641e9841526f931664bd95772676158a4bdc98107c625ea220c06700c60bfc3798bc109ea11041f18c49aaee2602220c9d70f2611043d8416f97ba01a403380630bf605ba5eec06900ce018c5ee816f826605bc1454bdd9856004c8b58bdd28662eec7b994b70f8930ae009806500c609c40d94bdd802601a403283b308a21e043bd827123b217da5e0c01300ce018c53a82ff05ee1a945ee916b13462f040098021002e4f9c0aa4bdd80d2018c03382f705fe1a9409980130bf62f744d18c0384c611425eeca7500d2018c03382f705fe1a940998013178241f42284bc1977604bc15d8a04977701a40318ed71dbe3b6c2528db294270ef45094bb18bca216a33bc5e10cee53825d3c71b27a92e8e4b8961112d12e4e44587b096ff425c09a425380d20194a60424d84a602b41264abb80d2019c39587332cce2aea521c4a51ef1050e009806500c6098c0a1498580ca1294254819b130a165ca5c8e9e93bb12bc6e2498580d201940318b3b0cfa3c9a49ccd2f140924de2f7885a922f17ac42dc01300ca018c13881ba9087188498a48018e5a203a3eac64b284d1f3e7f58fb10d723fa239fc72d0071093e04f824e8e7b1c749fb46778292210a0a1c143036513d6034806700ca054498540ff829e5e0cbca401398ba2004034806700ca55840a880ff002613d409a810f0bad13d603180651002281427a8947037608d44ee893900ce0f4c20a83b900d22dfc13289eb130a5ab44fc94ef0df2442c70c8f33223a4df448b873f0e7a191c43d87d50889004e03180ff00ca20044ee83ed07d625c40dd81b9024a019cab083d30772008400b80132d5a5eac132961515762a2c0ad848b13ba08d41f58409082a01a403380631c323ee452187cf201624bc49889370cee216c45b887b2006528c22280e92e160eb2521c06500d23ccc0338fb900c6386432391871fba539c4b540ff80ca019c400956107a610544ee96ad072e0f643d5810f01fe0fac1f6897115762a2c2f58a751486449c453904327121cec56140ff940a))) (q (ReplayFast.packedGroup 6 0x2262156c0130559204e0098812902b004c40a45cb8026172a05cc01301710a3e009828e8613004c18441c5802607121c2c0130709222e00992c090b7004ca8c484180262f0a406c01322bd1fd60098a948fbb004cbe747b7802660fa3d9c0132ee51dae00992808de3004caea46e1802655e236bc0131ff51af600991fa8cf7004cb63425580260952235c01308d519de00986d68cdb004cbc6413b802604ea31dc01324a90e4e00983928aaf004c2ab461d80265d522ebc0132ca9169e00996cc89eb004c5da447780264ba2220c01328490fce0099364878b004c9bc43b380265bfa191c01321950aee009908a8567004c929429b80260aca06dc01301b500ce00980328513004c820427d8b025a02129d6790c39067e00980d72a3a4b020aac5ef2bed050e394809f068104d620a971c821f02a4a03804d0b41034e13e9058819f0fb401c40c1af22509a034cd3b0d2d019e009863a80cb004c4dc92ab061e282a031c477222d0096420880c80434bcc37d93730b0d005e1e28d988027033c84b80d3004a4fac0698013004a03040108017126e018c03285e900ce19cc0ac87b5021e2eeca1992eb22d65ef419b87250149019632a802480c7034c01282bb0ef2005c01089370026019c3a18153033e0194031950728661e84034844080cf0094067806700c61ecc17e410f81a652dc35087c481a700943368635019e034c1d8825316fd034e08782ba819f050c14480cf14da034c01293eb2552047e38184c081a7257449689ea819f034c012832301820a240678065026a018c0aa80e32a0e053c13b87bb0f6e1de408f4155826a034c1918289004a033c06085e928fa43c40a7827702a904d619185a50512009409a85e9053504d62d28289004a04d414dc5a7053504d601287bb0f6e1de408f832281a70c8c2d28289002600940108017026a25443db80d30ef209ac0a995288647050c2d28289004a01a403280630042005c09a8159064650cc15d87a107660fcca838441a8e63b821f9c67b0cfa2eec7b987c4876700943d0828900d2034ca4387b312d251cc19cc6f71dc90c8e1448013002e4bac315826b22d65ecc392934a8577448c0124289804a24dc87d8143026905462528fb482871b84012411f8d4a13a207fc68b2b75034e0098abd004903466e7819d1e110096009814301820094317811f04d61f14068814f01fe0ce41db40d181a6004c0a1811f04d600940a880d102aa1bc2069c143004a18bc3e280d30182532a08fc151023e004c1c080d106de0a244a1948d0e421bec52c87608513047c0698013122200940a8814300ce019403183ef07d2055422383d313ae526c0a781c282ab019403180e3290e165c0aa402581a20a242fd811f01a624440a1806900c604cc7b9905d00490a260a880d10512256419186f105760e3e09290f0864705440688289023e004c37d838112861c840a1826b0c560dbc2fb895d0d0e1e442a18cff25e50aee068811f00261bec1c089430e42050c1b79471129a1e4c979890d122622a43f093d10ec225842a1864b2ac50a260a1801304d618ac3e28f7301a60304191815482a3050c068801300ca018c4b8815105760e3c0a782890bee09ac071438f82a203444b88143002601940319507290e09ac2fc42bb82a22a2c08f80130702274439080d112e2050c1b7806500c6008400b8135140a09ac96c844101c610540ac85970f2e05542a187510e5e2b0a0aacb3b00d2018ca3789dd094212bcc224151823e004c1c089d10e4203444b8836f01a601a403380650042005c0aa8939140a0f4c0a88a370f5613d42208415088e175c31a81591576165c2ee83f316762444256946e82ab03444b881430026055453a82890c5609ac3e28f73167611c43f28a62851303444b8811f01a601a40328063122217ec09995071ee652ac01241558286047c06880d321e6053c4888c728287047c06880d300ca018c0108017071e050c15d8971076619dc0aa80e30bba0a6c48882888577050c15d80d102860e3ca3886bd129a1e4c03480650042005c1db83b102aa1dec12998490c6a42f414d46bd82860e3ca38811f01a2034c03280630042005c1d981550cee038c2ee891107d22f7233bc38f01a2008400b8143076605542b980cf018201a40328277293a47621d9c0c100ca018c1d99507290e48141294143802e008406881530cee03443788017004203440a983ef01a2047c009806700ca3164a43814313ad0e3e35e838f0ed6047c1b787dd0df614923eec3ef00711dae35e80d1071e1bc63b58a3700ce01941e9841501a201a45d187a90de25ee439586f32a451daea6889468d7b005c01080d1071e054c33bca05088303444b8811f0026019c0329487088e0f4c35e438fa1e20e3c2204563832a064c6f1444181a211042b1893d0cee2e4c48780d1023e004c1c089430f0a1bd233bc06700c64ee22b1c4411116004c08f838107d226044d7872108265d92220c0d10042005c0aa8013023e01a4033806512e22a2c51281651236189c3e28441088e158c33b83bd1e2e261478946778ac6019451d89851e3d158e033806500c6284c6df444181a225c40b280d30182019403180e30b2e2774191c7e50ab9050e22383d281a30c8c22080d1023e0bc40a185630cee052409a46778042005c84b815a82870c8c22081430269) (q (ReplayFast.packedGroup 6 0x26ee09f8de10df639542f2801905721c643978ca50e823e9c2928941137644e272ac7930f5e0afc00c87b1194a39362a889130fc223225dac71917692e5e6298411172d337615c80ae976b242c82189130fc21cbc5118bb50eb12f3e393896a8cf31e4c37d8bdd232111fe66c94fd19b90e4e3939474827f0f9c62e813e85831cbc2c3413f8df604fc160871916ba19e2185c72514f211f4c01975f08fd0b0600c879307c63294628872d0d160c2a05cc47d1085017e05c93bd0582017c96397a109060e4a3f1c405290a0b6a09fcde121ea0f8c6f08bcf04ca1e4c37d87af13c21f8c4fb8e550e4a4bcc48689131152236c09f86910dfe37dcb8988412dfa0af4536846d026e53f499c81cd12365ac4a52984c8fc70f8c62887930f5e3f144fb8e550fc64d4a4fbc62b04ca05142f589f6979f1e4c6f086fb07c61ec448988db1cae464438e90f51c9a2f3a72bc7930df61ec448988db07c6378472b82b51c99395e87a8bdc9cab43d4b144e538f6224343c28e518e32235a727c5752ef22672726c019027d392e0a6813d0ed5392600c82b90e4e0c22723cc9f22161c64396894112260c0c3f08e45a8060cf2721c40d08122dba720c40908162f3271fc7190e5e1494ad896f51e4a1d625f9c71b17e538f62a888c89c772b8c1f78bce9c731cb434b4e378e3a1c6c5f14e3386ba0b82716c40d08162d6a6efd6a11bbd3846144830f28bd067e06a819e9c171cb42c34309867a0d0c81e911a827f314407f8c5680bf04fc18480af0efe017a5eec01516b92c262f585ca90ff1a4443f4af18f122bc222ac35d08a91ffe2f587fe80cb3eb403247098f2e1c221c2c029070911de4208476910f221c5ee41558c560552328c625262d0976328825c956b00eca874523805e148a420c693161120e603c8ab4878f0f1c41c46d78f5621021a7d7cd0dad0186030834e86171be418542758ec609d254ec0e522f1085e38c8a9c81671c640594007842e001a073c0e7236129ee6528a7a94ff5b2c53f45498f46152205cd3bd01710c269de83088f6f5b2c3db46e1ad961b8207fc79b01fd381637f8c2a9bdf103c5f04de198ba58ea6efd58316f537663488fda91271bfc4494b9d9706104c5f0442b915210aa5b5cb6b17fe104c5ce4b6b881610345b543b58ef20ed26e9c729012e604a6e6c5330ab9180630085da9b87155c3414dc182925e0cbec4dbb85720e041804a1d943a5cdcb8a4d8fad262f4c2058c4e80e701cc3188d8e9b73051431782009b4f1cbc401407384c601ca6ccd5db0eb927d606189f49b1f098cba587310149359653686ac82b3044c0ac4335866a4d226acc18520b608842264d5196fa104c5ed4d49825e449a697c23f0cdd2e6eb09841108122e6a695c1bd022206ea68cc5330e8d33fe0e5803299cf616c17f4c738f1e31ca0e0c1c10c72573a663c56927a5329665283e32c5d329664f83ed188d324e0e99196991f08c4226414ba74a081a09dc13b07620edc0a58392991708c411685d8990b0b8c3754c8187da326263ed6a5179931ce3c88793197d319e0b9887e98b306fc0f54c498e52496a615c69115852f7632886d0978739bca258e07095a385a5e0c81301752eee3c687cc976b18d42a196f69763055c0004ba38bca172a5c9c3ed245d2e2e64c83ed18812dfe02282069677031c1c44b0988f25c4a582c57f14a51ece23d87b2958711f4b894a5f8e0e1bcc52f8ac30b352bc62089842958715dc55ec57914d92aee3fe80aa954f107c1c08ab0898f0e5c2634a95870245aa545c3972d212a1638c8721186929d61cb891694df11644984a6d857a0abc0194a5b8512296a531c6352d61297e35686b10efa42da3d9c69109061eca1f8d63f07e1296e40997d8910f15cc2ee888694b312ac2538db287e32bec1f88c4e94a71eacbe54a4984825cfa51ec6f31fae1c1c354877d0d2a226251dc7070de61ac435584830ed528de2f080dc90ff1a4c43f4a2f964a0fbc62b4a258e36130cb4b4a1d88125c521a6c411025e0d3250cc41303cd285651e97f9154e04940af8fbe94270fb4b8c4a1187da31ea505d23907a528163c693c093f3006c05249f584ae18940e494188a1f15ec287423b8bd609c411d49f39ee20fbc16f4095818602524f7c051040d27ae13382008f670a243d945a3a63a24ba215c46d216910a6214842b01b511fe31685770512204c23f85a28fff09943ff49e7872e107cb07968e8a1b1c8c286421f8ace087a4eec387089111563d4835f06c211524ebc39b2f85274620a93a2937f1c7c87c4427884e036a4dec40d2cc526e60df92e090b715f442d49b384e626be1c3845093471cbc34b498b88da26162a7941c930318ec37046d18ae6189c36848758bba21d2368d3d90bba1b424bdc381223658da2e5c26b27ae172c3a14971870e0dfc06d41e58f860d0a08bc11703c925a6062927a92c30dec1c180da92bb031483a4959832a063c6db495184420612272c0512695005e1e18195002e52cc26f84e51b35251e2d089470b8d25360a2862f04ca17ac10386870a02171a4a3c5730bf1250e1b7824e927b0bf417c804b249d0a1e3be8286876b1df43c083b49273483441e928c926f03d40534013802629ba24bc013092d24c60098a84925b004c50e491b8026282a48bc01314a522660098a2e896f004c25b488d8026) (ReplayFast.packedGroup 6 0x1b4e29583811c92098c3698db89e4b3c9400a88189e4b1bec62e881901663cbc13580b3136e3cb47928f35881e149a797c3e3016609ac4db8f249e5b2ab45f74f298a9a13ba793c46d11253c965568038869f246c1a747f3a3ea1fcc9e84bd397ae104c5bc4b5b8822103c5ad4b758822235a40cc43f10321c9cb1b852b00322d861c089fe96bf2d7c208840f16c12d7e5e9841316e9022e0459184903310fc4db842f18ba1bec4048f211e4a10442078b5f0f1a2062792c78d0f623c944d48b729e4b20647904ac99e4a10442078ac89e4b2b7c2098aca96cf2d9c2078b7a9e47104c7914f2180721044b9c80389353242c82189130fc2104c20889ab13523c82791c41117b13c8671f80388de31e9c3784981837a06e4110818686230c444c04f1f8c3e185a78ec3672a721a1a78dcb4d09862cda78bc5e126090cd66718d0d09863402027c04f06693c4e39684c3042d02e6396823f00d1028605c80a09e23189cbd04f0b85125f62034c0692e7d3c262f490fe980f1c846034f07a1c24fea782c7190e5a4f0a77fc64323752e862a8854d1741282ea1a94808a17282c200405d80ba142a72ac54f1e412b3e11e81e68fc755b46db42db9caa2b3c600429d8fc60a74b868eff05b52b3e72a8ace9ca72ca47298b9e9487536479e84af14853bfe06a83132909301e2058c069dfb4adc76dc3ff290a10b276cc0d905c13b5e3978b569d8b5bf47194ec3aece54ea759d79107aa2672289d6690a253a9e06c96529d3b01147b74e7f8e5e577a155cf8b2b390a9e35b86b51f55001615380050555344668896209cfb01140d8820686c30d841c44e7982660bcc306426f80e209bc0dd4e71a1ee12cca498e1a959f10345b6460d959e18347fb84a71fdd2e765ce81509cdf040c1c44e69b07a0cf24ffd28b13fd38ce1808e3305f9094e2db82529cb7187cb424e578c3e56aa72ac41308162e7a729c23f047a341a59dcd710c7a357a4e6c0d91675234e4e680d72f36234a723c0d501860e22720d7912442100271ccc3908262f2a12fc44b089a0dfc12f80da9c6f112c17183d286fb1e541be4ca58a3640aa33bd77f0c2d143e2878ca50ced26be2a79336808f1f6c02389ae9c5f50f431d4e2d8d0e1a04711c1030a6215726ebd55f005e1362085c5972fc5001e6db8e291b42375c6ca8e230216001a706c08d2ee1380e22c909c9be33e1c2548f7e85170a2c9158bc29bc337846e741db9ce636542528e71000237c40ed8ea690b752f442d80329bf75b949bb8ed89be33ac42528eb2935f26bc8a74dcb9e763cb46e54defa4ca15625e1cbc31bde12b42578e2e9bdf389425890209bc33cfc2578f2e966315442a68b30994b134406d4b9d87823c9c5ce8ca49b832d143218b4c9a27166c3e186ae994b534c6e24c7d8c5a144a5c5cb8b1be61ad46fd4bc39ffa3fdc2598e0c97171adca62456386a603848a040d18ac603420a8c151178524ae06280d504ed1c2e385892b094a2e2a5f2d21127750cb61968be4978737d46f884a11be505460a884af09523eca0a8c1511f6d123e17f848f089522265e18888973b12bc2528f30893f127c225470b9c46380c3858e3497174054800870b1fa12dae39784f095e311f42ac4a979a261d82500c54d08e2614213ac71904e9243e3b5861d28591fe6241814d1085028605094dc89b74e9499a8a96814329e423e862d0e4a5e84a26804f002660e405080c701ee136c861445b88b621d236fc78f0f2233d213ac275232110fe62e843e816702cc6f090f52ad510fe059956a827f10dc3ad40b398ba04fc37d80b3086a0c2e38c8526816704fc37d80b316d6243a059c30b0e4e02cc6f085e5027e1bec132801905721cbc48787411c8e10fc7c740b788da02da185cc5d027e1bec5c5879106162dac729430b86161ebcb14813f1716159c3c880b31bc21b7c37d82650ff210d472947f9a68a04949d746df861604fc37d87af171658a436f884e886b39046f78c3a861702cc6f08dc11bc204fc05989f70df61ebc3c2830b146e1fe421a88f30582213a3fcc71712d50c2e09f8de1016617ac1858a011c6e27dc3fc86fb17161e448c84a019bc202cc09f89f70ff21bec48749f7a1d227da21aca0111ad0ad653c94dd257e04e40a3876a8167317415a813f0df61ebc21a96290166243c578871d18f92bc68c8808f0f1e11b465286910dfe5c4a487c019194a1c64b6040b38f5e0afc5ee8019194a442c2a89373016510d615a813f1bc21bec51b843517161e44729443588fa18b43fc8bdd028a4a1c6d497a1108650ba15ac6fb086a0ad462e87af1f8a58a438d8471011d0ad609f8de1121e0ad496a89ba856b0ad400a490f827e1bec5ee8af11f8a00645ce8ca511ea243ca184af1993a10246224a019c86280461d8af1170510d66f086fb086a439c7e2871b0a4d2e7600c8e39194910d609f8de10df61fe48748145002a017c393843500320ae472347f993761fe45b5ce43187610445c149bb9c5a2e7221ac78d08123104622863d086a4df209fc3e71caa04fc4dd8b6b0f261becbb08bfe9377378487a89ba9cab4b544dd4bb58c4a073c23449bb827e55aa161d4dd08fa60e41618012827f0f9c09f4679810601fc1a0413f98ba1e4c37d89bb0e3204fc5ae9190827f04fc3c98de10df619e42f28bb50f6119e64dd87190cf1)))) (q (q (ReplayFast.packedGroup 6 0x5e523eec6572e7a156481985f9203d05f60be87dc994b1d046524f4391e624bc09f4443888657c277fc7971dfd3cf663f8b4507d633e2796cb551a160fac648487190e2341a794d63500713c665798bdf07d63002785cb3d2b9233ba761c4431ca5281662e85e50b96281273fd2ed101d393e2b3834c9c97154432c45a38b46200a708c2dd2d59319e6338e3c9c17159cb69816e8a2b1e5439989050a2a4f026a2c733278d3476679840918f104fe399813e981b1e5c31e8c0d2cf533ae64684091a0d227e204843d191a227c6344ce19a1610246484cdb99de102463a4c7d9192319e6a280fe8ae3152c2b8413f827e56721b0d45106c12f6e41b886b07ed06ae0d58aad0d0d19de310867680bb18b402e8c7c9493323462d8c6914922e0233bc5750ced2dfe61a8c311816308a1ccc39918cd2a4e1f68c892b2a2f6a3ffc72f00711f1e3138265028a2dfc3ff417b8afe05ea35ec2c7282115f63d587fd152615f4019450f8a1e1af21f3d2ef0f8e14ec2f08f2d2a620894b8e82e51f51023e04783e6885b3a9c216979b1115320604f8631268a32041014cd98c621424b874c8182265ec2266d1e52f65097e4d984cd0c76097a5c7c411171d2f4e7f386bf1f5d2d965e9841117a6103c5b241d5805e0752633c2d5221919c632186709733336c5cc8cd887cf598462a413585b204d219dc33b07c6320219dcc5107ce310217cc38106020be4225928b0676107c81e4b9b9102126a502c2710bca28147d487fd00de056a582caad1d852aee5ea841316ed2ab607e855c8a1f00ac2874a6f8c42393a3fec02f16091a6687487fc80cf007403345298d3214a2031c57700c528be38f93f293eb1c6455649ef8d22319a3fecf571575019e01480668d8f1c6436346598f2e196208bc621022e4c8a3d9cf23063119c62b7860289b7021c9684485a80e54e41b3980b014e210c7a1447f8e66161a22ec62f0aea27d40e7867688a7464c99243638bca5a72010c021003207c210ad3c90aea29741b187b283e302cc113802100471bfc79e82dd2b820bf407d83608043089c62e87af00462c6c509878f004205c601c83ed02e1008e67080230166114c3384171ae8a00e2047c3ed2921016607f80388047089c62e86fb0f5e1e1401183f11636284c3c782150f622434454847111ae16341d4803900431cb40104023811e338405987af03e2008c2ac87270e820e4cbc580af0d261a543bb877f0efa1c9c358984b02ea01642f88657023a15044b08343013205c43b54059b09601648864023a76209943158023015d07c61138c5d0df62e4c0f88bdd0a4d07c60478ce1016607c462e82270dbe02cc1cb86fb044e1ec462e8b9319d646420f8c26502f23c942f2826f065e1abc2ae8908811f11b41138c5d0df61ebc0f883f11636284c3c787b1121a244c45487e10b1a085404783a91c1600e20f8c22708ba33840f88c5d042a1c9c23686fb0726149ca0f890d090a2274454836f087a0d0c23f80871e511216486891311521f843ad87611cfe53f440b445d8e0a42cc670846d044e02cc62e86fb0c56099426d89ef090a19b422e86df0f62244c3f08891121a22a410a9059232219ec73f875b087a28bc23f467ba16a1634a7e83a918ed07c662e8227172611b467080b30df607c45ee91910f1e023c2e3d60918e1136e13287050bca05e47d481b700965f740158a6e83e30e5c5c9846d09b60154028928d04ca507c67581f089b70e5c3c292730f161ec44868ceb11ad07c61f88b9b011d05c609b817123de07c40db40598cf60bb404c805888a7099487497a5028a1ff42f585c70906114c03f84db1e160b5470840238d2a1a4c68e8023026e00ca4f7c14113dd008e393809906a20d041a183fd004534761008207039602643b54ceb9216410c48688e524de5a4450e4a2f99ca40c46754a13942628ba670c22718ba02cc37d878d042a1efa5cdc7af0e3e2c6a5c9cb9317352fcebc084e897375e7c5f98bfe95af178468e48998ae6178444c4a8b8c4e4e8473e4a11ab5a00e23dfc7b1121a242c47290430f7e464210ac88507da1c7c38c8ce084131634a7e8209042a2b5a3dfc7bf2b0e2a2c5cd46df8f221e3c50886de96bb2d7429341b982f217940dc4e238efa392cbca41bd82b606f2529c57308f6294c487c48308f6243a68ec57325de1f1c0bc977d10fe11ec68949a9883e4ac23fcc7f92792143c48742279e320e0411392310165142e13596f2849309ac3159418844f3c641c08249044e02cc1cb841f1a3a0a3c3bb942c851f0e5c20f93472a26142a124cc5d01663c6411382490df60dbc4db842f083e34743c587b10a4e244c3f089b713522e843b042498ba6388c11d42279e320e0411340238d5e1ac41758022844f3c640598397083e612c9a3968f211a544c01680310e0a0a3c17a83d31a3a5bcc11387ab2a4e40d412482710ab204ca7a1c6270d061a1c2ee95989e7b1bfcb3b4529873214a279cc85b00661e0424985da9e5f457452e4f2d8ae617843d58179152539f69ec86ef0ae6177410c8a5302a50d560d78e7c851f00740168705051d0bde1aa82f69e4b05e42f2887e8fab187c3ea4f19ad0602ca502c2710bca05e40db48198f0a28121aac3550891095e12b8f188b8b1eac2e29308861303cc22840b3903202cc7928727103200641c08c030611) (q (ReplayFast.packedGroup 6 0x744bf4828f18b63cf4796879b1e321c8402c8f0b2b3e5d8c399821f1dfe4f844e897171cfd074614797e900b25d8c79e8f190e423c2c79687330ace17dc245834d10aa07446878b1a83a31c940e88287a6665a6cafa96e883a31d048074059850e0044784881317be0a3c62d8c7f19225c5c0e885eb08ea31a42a6903f11ea237c02c41d180223c244098c7f19225c5c5ef828f18b61e6c2458f090e6639fc407841511ea23c445b88df07a20e5c38481630c6a4f84163899d03a2396c81a481390260a1e3d482dd0dfe1a44143935d23a9204e14780111e125d8c313887b0bd611d43e390c90f12223486487891026124c8648905114230dc69883750a9a337cc28846d14bd231e8648492911b342c1158ce290f70044784828f2ec60ee479e8f191e5a1e5c37b87210e661e247c793c12376241410e88db11c20c1468648358c4e2232147c011051e142cb6a8a8b140a3dc2409cbc9174a08ae37b87330455201e9e888c68ff3023400087efa2ce24dcb4f830085970b2c57947d7ad1e107c91c8e36851f004414782712de51f266af8d4b26a634c23b1c271120a46ec9e087e10c6a10543418ea90a864ea23afc1570e7321cc376c51b0e823bda36ecc0f186e144637b847e85972cdc0ab8873014e0b2c56e441d8e422f7a182c511016a0c1441a912c860b02d4182841c8daf0af436b445d88ba1a5456146d785ba1ce430e97c714d91b0e34593c28c831e5cb6f8f8b2d6916c6391886e897717ec785827910aa21cc0ab957f1ca63ada244ce712ed1117642088130db90f9e15a802084871c844044035aa5611747ba40118486004401a8fd30df60f9c1f6821517b10f9e37d8bfb042b1c8429340358df600d43d596d5042a32245ec878f0e420f9c8858809121a244c7918b671152236c3f0982906525ea4163940d0e66128436443e787ce3dc210ac03507de0854a6d845f15d90f9e9d08ad70c420f9a01ad6d5006a31e464482d1a216244c46d8058806b00d410ac7190e4230c201ac6fb1e6a1bec60f87910f62244c48588db20865b5461780ff16fd004612197e9191a30cc3c4840f0e421224683887106ea00d41cc821505a200446b842d18dfe008c16e82bd0dad00466198c8d081e1c8468383eb0772004210ac179146e1784446903310fe1f0cb98890f147a4cda01acc331ab6341c1f58721081e1e245598aaf0772010c46b8d47125e00d431084931ae21ea437f869105ba085470894692c02068c16844938f121bdc7c740359ab61e5cb9e80352bd21cacae08d70891330cc2078789085e30cc3908ab3155e0ee4b6a88d71ae223cc49786f71a8a1ccc3ad95e92b3a154c2a38371043a4a42243c6ff0d222104b0044439a7235346a583cd8dee319a121c24308860f32067c0cf17fd110e37d855108861c8438c90bb090e18f437f869100460b74bdc8c232e62124c53644878aa21c84a0f891511aa19bc485904312261f84243959d08722ffa243ca9317f9110e37d855108865704395962288871bec2a88527227228721fac55108864cda1e6c243079a1ea437f869100460b7437686cf14da118c9ae43cdafd25d8c2a891b3079a1d8c3b2878918b65c5c6488bdf207e0df43998fb911ea105431e88df18fe1b0c1cb87ab1d250f362a887d31a1630dc28d855a84875b542a897e90b625c5c12187210ebe2f7a121d717048615444049139217618e464198291aa1090eb8b842f0aa20ee46488a0707ea1ccc1be879510ca1d6420a90c111ea23ec31a86390c8218f444788d5190e31fc2bd83cd160e502c33784bb046a08fc1218487091227745c095cd28260d143fc45b18aa216c437d87c90ebf507c48a88d50cde08d4542941f12261f843af96108f931bec2a88809227242ec208840f0c722da4c148c288b635fa48d985b10aa25fa43e4845f0c721f5c7a5840f305230b23ebc7890aa24d9c3e98b551ad608fcc148bc88fa715447da47c98f1202b48da840f186d16c62a885b10df61e343d88913121624543f0904311aa19bc11a87c90e421c645bf475f8e661054ab9875e8f931bec3b0836f0f9116c62a897e90b621c843e945b18f1215443e9840f0b611f4e61b828d18491f2620f84488b6346d47da8b3a88eb018c4778abd3005111631c80ac851b18f405640118e661e5437b828d0f0e35148dd93c1120a235c2a987e11e861d6c51a8a3907ee0d2c0088864851b31bc67487891f1d049e08e95f50d5102b63338a712bd1010e2b3834d0f2e0dd468793a7123e24143e08e0b02de11d423788b9109221ec09383ab11d20cac14687d70fa6201c3f780912916010c05684450ab64cdc0b387c9094616c27dcc73323d12ffe38c872117fd3ed637b8d4496b31c845ac4eb98e823ae27d9c6f706f93ec639296e7140536ce0ce8db29f5f1e245124fad88f2120430e4fab979604bc6a64f979a9604bc5e44f4baa565ca254bcc1b025e2db202bc639152e150c2a7805718d12b062b387970c7a3d2a02bcda900ae11b425f8ac09e973d2c0cc819327993d2e2b3866921fa23440c78f4a9f2b303421893429f1f102428a4f878c7a1e5cb3d919322e51af620a86bc8a27144c2ac4f7d84320b427bad72917013dce5b6812915e53dc6b1287ab051d087e5838b81043e31fa7b7d0331ed715647754f538be643fa7a6d44509b10536317814d040a) (ReplayFast.packedGroup 6 0xbdeacf8cef19b6353438c8514850f004415c8727000a008c2f58bf30022120c23d82ab0c3a039e18797be800b0bdc37d80052fd20a1c2f8801100320ae401183150e82039ca0f890b2086244c3f08d5d064a2a0c63d83ed1c7d039e37d941f1216410c48987e12c221cccaf4902d0c6a039c5088e3d30390bde00297e9050e17c4acf801118fe356c00c8d5f05721ccc6b087410e323e9c1d387d2800b5fa41438011000a17c415c80212066156400c82dd8a361d04811421381fe57120d0c5f12b3e1e6c0d086af0d1204741098d47191a35cc675828f8e32382a109c79b2b3e122c22183cd1f32159c01c83ab07464f7a0d0c46d0dee06846a38d7319d606e62b382dc8343122c2218551120d0016bf480110032585414385f10572008c00286fb0f6224344858915103a410c46a828f082a06840dc85c7156e27f20dcc019085e0e045538449046a51740df95b91a863224290831883431bec3d8890b20860a3c3a08733181657a4816863501ce4bf40b0c5670371039e7d3841503120c54217838105ee3f94176834b01ce0582002c01100321d04bf482872b3e1c9c15c851b000a06846858d751ae21c647ca41a18be2084c357811d0341084e2f895f50343122c8074005afd20a1c2f8801105723e9c0118189062a0ee4217838130122a9c1fb8fe5013a219c432886b105e20143f58005091a0eac7188ef703421f6c0ad957d1e8e084c083816685f31cb49e34287afd20a1c00880192c2a008c15c82b5004240cc2ac97d30e82146c6c586492bfa235c9e0888d11e610dc3ae428780460044bf482b9056a0c141c0801905720a1c17c4305803258541c082b9056a008481986f32fa6146cb3f84f085bb1c649d3428f8f2e460cace88d91add0a1e20f8ab083571c64249402380220ae401180212fd200644d481171e7a2c6c37b854d18fa3ca2011c023209e004208bca131e59010e31b86028047004415c804300425fa400c8023022e3cf44388f2d079a3ca208bc2b9004260a43ee404380226104011c04300220ae40108019004609e42ac97e90bf22c6cafe8f2d20661c7c37b8d851f063b0c66f40438046004400c80430bf2215423a80cf011e1b7c97983f10aa2243448a88a911aa19bc9148241047e352457b40cf82ae09e4438887309763adc6ef8c5a809318f432d40438f4a1c0caf987b908fa17ca011c0110046010c7a985f502ae0ae411388731edd010e011801107020ae42959809044e30142fc87dd022e297404a92988047008c7a980110bea1ca400c9809107a36ec3798043283e242c82190e502ae27cc32b8ef32bd20de2021c1570bea1ce2011c01107020ae42958475180a17e2008c1ab0022008c06781790bca010c010804907323c9453a41d18bca1ff479281d083e3122c74240cf851e010c0678b930086033c0f882af051e00440118287129a1bec263941f121a22a43c288d71b1e19ec238974107da0ea45cc40cf851e010c067828f0086121c37d941f1216410c48688e50dbe464450e83972d2249ba155c6270bd6296c144847b0b350a1e14780430df62d74067c719019d09762f5847483731e44979890b1166244c46d86fb0916584439985af0d7a1b22011c1b900860aac0118a13008606e437d941f1216410c48987e111b62434472825d0e420ee414342ab808606e43d782ab16361beca0f89130fc21bec23f85870eae284a155c487008606e412e87210df6507c485904312261f8446d890d11ca0ee45098287827e5844af4821d060a05c212ece3b07da50da0dcc0110a1606ac02180110042097415e82af123606e43d5927f2daa1f5419481192a1509760dc87ab13cd06e602181ab0fae00820d5c7e50021022e391935308e2022a0bdc61d0b8904d61cd817a80870a3c021813500471bfc36b802283033c943fe81b8826b0044bf4828f00865d8c0c083990bca05e479288350ffa567c0e890c9111a241446b87e110f21b7409a81b90c5609947d481b7065e06aa09ad7e90bca05e413787c30a36156c2a1825d0cfe1a1c327823501b604d4beb41b9906a05e42f28a03037201bc019893108b21abc17986a883a30e6441a85e50e4a0744bf88fa904ca280a0e8c72500de00cc420847905e61aba0c0c0112fd20a3c02197631e323cb439086f703022c6c2a681a52b3e35120d2c5dd14a621d20c0cf2d1e321694bb1866300b2567c78587330f2a1bdc3908905123e35148dd8c0727821f8445785530a8e316c5208a45165208743ad812d06e2201a02cc5dd01b9010e008828f00861ea416e86ff2b82008c3489469057a0abc29e86cf0066210422c86a90f860b74be895eb0e8e4a141e984550aba0604c2a81a9034a1a1a021c0432fd20a3c02c8c7518b6324420e97632e2e598c7a1404383a20164008828f2fd20624acf976307720a1c61b8d5f1a16352c1928ab90e42010a143d7e9050e30941e88cf8850f5fa4acf976305561c84143888d07a31c8424942c7a6aa4ccc24d84630c290a1e15586632fd2567c16382650e4a0a1c1e8879709161bdc1ba87331cfe10e47c083611ed10f460eb818907720fdc24588690e6620ac12687411f010b1e39082c70dee146c60342c799de393c5cf42abafd2300446397e918021c941638265050e1ccc245874118723e0407f843905550b1e60d856716da087e8d9834c83a3))) (q (q (ReplayFast.packedGroup 6 0x93689888290fe203b4048924709c20c741fe8dfe8417075c1058dd11b8e37246e2807d01da129c6e782f105d636f46df828306ae516435f8929106620dc4c787f1105a07d41268d910a9651fa105c1d701ca0fd425483f100762ad48d38a9d0fce082c2a587f11df602440fa8e5887eb3d0479884ab1e7e0bc41758f0f1e2a2ad4141883128b10fc625484b31e1a0bc479b43eda34e12ac01d8fa2864744c441587e909662ad47cd42b38a620acc96c8910856708c415993d706450f4e0fa8d9c8787098c29d83c287a316ec1e6c187249a006c03943c984c6021429b83c3991e25c21d4c5fd0cad0c8e04080cd0646157a1d2d5e91a610e8e54b8bde87373d2ca958b8087330064295980907020ae436989fe86f716b41df9182869718acbd943358e3e4cfa011c3810572008a194c7792dd90c1e5658adf0a1a2be2182cdf11bc50bde2eb8406851306ec14442d9840e080c08993aa85ab37ec0c783c2829f053c0a28288851f3174144c00521d50a1e002843e84af0e04724424f8ace08ca109c789082224120ecd7870eb907462b9847b090612da078c14501e106e629d977d213a2f1a0c6ceb51bba063478141ab9b2a045c2548e72834b127424d80c7060d06067be849a81bf60ac06f981f106505e6299874882eb11f4bf041718e660de20b0c7212be10016c258c5d0009050e1878528826b1ccc2b3848b0f3642d486a8907115a229c32385531122236c82188b30972058cace95dd0b5d045e0ec8f5103b24eb475540a3833236ca047c2ef0365015e3be95a30511004631c90ef27a10016002801100ae023c54a80a30572006408b80211426050c0b8811d86062502051c01100ae023c00280a3022f1c9c2f2817904ca21fc0b098068147004402b808f152a00149f580a316361c7c00c81170e661e5437b847f0a9a23cc3f084f1113a0694acf8f0b08e224141ee84312ba60cd2051c00500ae4fac0088019011e2a5408b87330572093c0a18f2906de0c0c37b87190eb658b405a408f80ae0044002808f01461bec00c8727023a284c0b8878f0e321efa051c00500ae004400c8727014604762f283990301028e05180110032023c002805727d62c6c9f5871f022e57f473e959f0455028e00880190572023c002805727d6016428d874103a2567cafe811702ae21cc79486f71d821e5438c868b120a235c9e08d451e8646ec9e187e1043a151c2a98a4122561d6a047c9a90021015e008805705720084c2080570022001415c80210146006437d808f0f5e0474b44839725ba1cbc88f411d80ae004400282b90042028c00c86fb011e0e5c83d92dd0c461054ad8961126fa18e46b4408f811e284c0b88e4d2215028ec04809d0f5604643b583972856279a049c235133d015e00880050572006404980a321f62b5c056811d20661564be9959f0e4e1d0428d94751f4a5b0c09a8cdb19d633841d3843d0dee015c64341358a365f4c46b88f3125e1d7421b8ec6823b006415c90fb20661564afe97d315ae567c39387410a36235c7d288cf023a1ac437993c6823b21dc77883ab149102b6c2090fb00320ae456b959f01261c9cafe80ad1ae235cc39686f70e321a2c46b93c311e60c0c72240ada1f61eac00c82b915ae024cafe83991ba6567c0bc8727015a1abc358869313925f04175841506860cf404e83fd006605d421481350e82146c13d943d263e140c08e87190aa2238c68682411f11047628d88d71d9d02b687d80932bfa0e6400c82b915ae567c7d6847909024b7401997310d1211b4393851b0f8a188c283834106060ff409a8125019e1c642a88d752b9602b2067d33d27863532051c011000a024c051872700320ae43d585592fd221c408b8b1b20661bdc38f80cf2b3e3c2c2fd968b1f3e1b6477583ab18b62c1c1fa97431a76227a067cf290d161cb410b84c31b564f82051c011000a024c00c82b91ba65fa49fc85fb019e1ff41278143023a11dc1bd82eb2dba11048f983d28127117c0d58381057214ac60298090e4e00642ac903312f60b5416c80a304ae024c04c850f0c9217ec3fe857d0ed60f2448b40a385720e042958c05014621cc2fd81571dd5028ec0483810f56046420f890f13ce112405188428357117cc04809d05720e04127852b180a00640d5887324a217ec37641abb012027415c8381049e1eaca4f811902a505867d482f505e60bb419e910d07f25c7208ec631013e1ca464097b31b52374c2894023849e0082002c0110572006401180052572047401082b50dbe008437d872702c2284438c852512861efa0b0c6fb283e242c821890d11521e140b085c7216a449c2b3846d0d5e1a2448083a50ffe315c01c8bbb086e14920b0c6fb283e244c46d8161042504fe18180b4823b008c0029293050e004495c872700320ae40c483b9027e5f4c08e8c7f1abe124c67c411d8e82146cb0a81b90d5e0474358413f80460014949828700224ae43938019057206241dc813f1ac231fc6af81ab19f104fe3a0851b2c2a06e435797e1023b1a2408e86f32b3e04fc6ba8d4b19223384147413fab3e0bdc24585671f3a1b0447f88db11be0e8c49988f518b600e438c813e8373146cb0a846d060a35d46a58ce103710c1637b848b05ee159c85a85c3120e22b445386470aa6224446d9043116612e407f81632b3a16bc89e84191a19) (ReplayFast.packedGroup 6 0x1c0c00c8c5d0a8206840bd828882fb0ae4393833b00320ae4057847901ce0e0495f95a50e06317439387e503421f14311817d087e0034169c2bf048e1544222417d819205f2144cc5d045b10fc15f855105b90686393800514f6064421f81a081cf0ae417a8381257e1c0c0738229045a088c11880050fca317414485f10bf64e4416981b28513317414440e781ce0ae4393833b8cf22582073c323054a0bac15c80af08f25694393881501ce0cec1ec87ab2a4e1f143f2862309fa5eba19dc3811d4d039e17583811d4e569415c80af08f220541e786cf01ce424a191c0190e810b4e0929629057e091c159c55100210a9615c94eb015d0a8e38f8e548117130c554400d801a001462e8a7a801b003404592b0852f1c643cc86392cf9022e006800519aa10543cc87271aea146c38c88d9125e24cc47287e101162f249758d71052e0c0c3fb86890aa2225c3ac42978a560032045c00519aa1e6462e8c910f1210449e0400d800a3354169808b1ae2003461b8721052e34c42a78c5d19220e343c48c37179234c40468413157e5054491846d219e0f845aa82c51abe15cc2f08f170b3604940a381390f860eb43b59606852f001466a8799186e1c84045800d05a62f242098abf0a36317423a8c910f1246ec1f08b3b0bc22d52006c00d056508de3919672801b0b4c7cb800519aa0e346a587871792022c6b88c3708262ae41928d750e3a0a5c3929837124623cc86783ad05420a8c152933d069a11b4237856d0d621f6437985512be21b1c3b093c7046e003214bcc371aea1c74169808b1ae230dc5e48d311a96104c437408b9aea30dc19d82971abe0b4c5e483231ad61f143f286271a62352c261808a86770c8c6b582971abe31746488789186e0b4c5e484130e4a35d48f08d30852f0c8c6b582d3179230dc14b85e50fca34c4046833b0f860d8c78e8d750e82146c09884c31d150cee1918d6b0fca34c461b82d317921c8c62e8c910f12104c0028cd50f8a189c6a58f97124615a41c690cf1156132c1d684ed2f750a5e62e8c91000a0a5c66a4323986e35d438e861f18ba32443c482d31792104c0028cd50a361e641f0876316a90b4e61b82d3081e0aca169c2b324ca001466a801505a6352c584829685a734c400a800519aa161419182d3052d0c8e61b8723060b1e2449142d39156172c2f287c8859f023439187c10a1a2094166c36f220a07b2159cc5d19210a5e1f08b5485071e5c39795648497154434b806911ea067444784bc81cb03941254251800a0f8465c424d800a58a2113cb91025e32e2105c63d265507f6299922702f20dac0484191800a0cec63f8cab198505b62cb97b082cf37840b38dbf0d6e37420b3c4b309623caa0acc1a52bea126cb4d802f0306372a060c62301824e420a8c4c31b0504de16982971db5037e99a8159040d010e37b8c70807b15bc021403b803a56d201bc1670609003e1c08137070e098c226836d04620dfc15980052eb20f0c01e82f505d60bc4007818907020f4401b8f791f02376c7b28f611e0203a41ab83c124d500de01e82f504c60e042268231000a0f441bf838705665d641e1836d001e290c17582f103ae05442548f031f123d8c7b383c1006e00ec35f84dd0c62037ca028e7482a300f417a8263089a5d641bf838705660f0c1b6800f14860bc46f29265006d00f60a8837f070e098c159800f2eb20f0c852803d02cf059c25584a71bb9059e7bc84b31bb505461bf838704c60acc0079759078637c46f1803d1f19003e1c0800f026f172c00a400f801e00f61c0806f05ea0bbc01e8725070201bc17a82ef20ba00f2048c9ad124100f61aa87c30c5e51e2007c00f2eb20f0a01bc7030d4237dc113851a801f4ecc1188381000a5d644b8800f079a193c00a400fa76608c4bac89710a2e0e1c15d837f04c60acc1e4818903ae0e0421781b3041608340078191000600ec01b803d23420f0404881370966054419182e31f79054617882eb1f2104de7418fed03fa5012048c4a90956024417182f11f81024625483ed05d63e4a007c42f0312098c1e4837f070e0acc9d980052eb20aec11889710a2e06cc105820d028a050409b980103760e040078e2b1c2e388403e80911bd605446fa82eb11120e1471990932a9209442f886630c564baca0297ff07fa36742b18e0082a3083414183570d7e24a491f80e107a63752048ce171c560b8c1788df51c521ae41e08357059e1bec5ed400f885e062413183c906fe0e1c15993b32eb20aec11889710a2e06cc105820d3002075c07691311056209c8ac917b01220544253800f049a0b8c1758dec801f0f040b681670916003c166424d9bce0bc46fc41519c3e38546f4929f06ae0b8c6f94091885e075c0c4826307920dfc1c382b327665d6415d823112e2145c0d9820b041a44c441380ed30020e040488e1f1c2a4a7c1ab83531be6544c6fe4091885e075c0c4826307920dfc1c382b327665d6415d823112e2145c0d9820b041a44c441487f11056456441380ed02826004253815107e2093404843f1800601040b38da107820fc20a8c4a709420e041c380a503fa0fd403e887d0f8a14243728e1305d60d5c0a843f5a37a3822048c18903ae0fd42a6809087eb364c6d0923b07e30bac6cb424d83ae44c441380ed03ea09346cd8da11b460bac94f83571b2d)) (q (ReplayFast.packedGroup 6 0x33c2328157008604dc24581758672059e00295f5034a5a6c24e849b2702036406b8031030a0b840e18167032a25642568dae82d7311c620848b0dee1ccc77293811df104de0958129187d010e1f080cf08ca31740ab90df008631ec5bb8c6b0256043637b87330e823be2072c8a7208622b446d86f70e661f341de86c88087119486f8c5d07c205940728c710916010c63686432e5e22e449a95e88087317486f8465000a187c16382d300863cda072c16507c2033c2328c5d02ae437c00280e509160de45be93990c86320c30f82d31d46129c25184ab1d3e3a6c8f68da481cb159c0b280cf08ca037c62e87b50f160f843bb87790b5e22d445493fb26a62dcc072935316e636b410440e592fe097a06fc0cf051e11943da87a10ef21e2c62e80df000a03941f58e4316de311c61f8c41091604ac9fd88a7116222cc412918d159e18d472b819e81cb001461d8c99192e2e0c64f95570ace122c45388b1116620948c687090b5e18d464d81930c3e185c0df852081bf0f841f28b71189e314462b856727f6059424586cc819f037c147810d018a04dc8979627000a03540c280cf0f7609a4339867d08ca039474b816b18ba05d4002936b2d62067c1f29698833f31043218c4282eb00141d083e107d64dac64c96b10c86326a072c66303ae037c14796270f6a1e8406782690f7619f4339849d021a0d1400280d5030a031409b912f01ca05d437b800506ad05d637b8c5d1605039600280d1033e03941ef8c5d02e90396c00894f161e039458a419fb0022c7c4aa80e5164905d6c008afd16062524072c48b13ca40447bf89270c8a039209bc0df051e1ed43bd83b1019e1eec134867d08ca18ac09b835f060104de06f828f0f6a04343bb835d127a1ab2086c005019e037c14782690f6a1e84086810301fa339a086c62b019e037c14782690f7619f43e2810d010219cc06d8725033d0436101835101ee043206fd2d922d64f5c13580cf0c560cfc54a8971046208a4ab182030492141482e40cf8c56001406680d9018e035c06785330a62155c2978175026e4b642e5826b18ba2a54124979103960fec16c87b506621df43e286e701be1df41ad85771ac90cc62ed85f724ee0d6c711878285b304dc06380d9019a035c0678557152a0924002853318ba09ac2e5916b02ea14bc315833105b2119486f80de866318ac09b8a95019e036406680d70aae031c12480050a62317413581750f4e1b4406fc0df003a0af471942d98c561f142fb87ad06b632144494137819e18ac14787b50f4200143dd867d08ca05d406380d918ba339c1c484cd0f8a38cc17e8331026d05d606780c70c5620f44928c5d2f7a0a3c3dd846502ea0b62067c36b0f6a1e8400280c701b2033c67387b50f421ddc3dd9627034a1f4449c8382819f0dac06792d906d90e0e444912f0d590db606380d9254e0e221b5c28f018e1fecab1853b0c9e17dc93b8a9506b6222441e87d12f790d6e135862b0b2e163cbde820119b24e92067c62b000a589c3dd84651d4e1ed406787c52ac609ac62e935506b60d7e41e82d886b7001444492650d4e1c14719426984d218ac3da877b2c4e1f14bce835b084645acab1826b0c76198407a81cf2ffd0d6ebce80052bf610b41af83692bdd09a631587b50ef61eec23280cf2c4e001496c8e992a0610041ff81c7207a1984341888b04d20d6caf74357962a0f7c5924353954a5cca1a1d2f3000a1e4c57a43418e321cbcb1143238f6a1eec3bb87a3158617ca175c019160500961e0802482470d0c38183430246305416ec7b50eee2142091c0050246103c16e412399660bac09183411a8d048e37b812285d732cc62e8c6f06460bac67487890e42241446b87e1125e048c399959d1ebe1d6a1a1cd47000a32cc1a0c3e305b90cee111980486470f8c6a342eb800a32cc1ef82dd98ba31ba169d7912952349430b42a59f8240a435f900685373f0c35c9008821b1414086933485130a6c0ad4287aa9a1a1213dc3af2a5d05f602a8081022613d20bdc5fb0c5e251a0bac67d1bdd048eaa48d428233001462e962881cf21045368476819f1e843d385f6815b0ae407397e10902565c00c8dd3015a453c0028e32815b1c9c15c80e72fc21f142838341060613f431186790fca0464c038777050e1ed462e82b902ea567c00c874108ee5f8423698070eee1dfc344877d1082610400695fd0a360a24056817311a6044c0be8ef91de21d540674119870205ea073c2b93082006462e87270e06039c3bb8695024609ecc0483810f8a1f949fc8679013a188c3b5811905120a944cf89ef0362127a152c5fb0ebd09ee39390e504f50a26b9e85f10cae3292056cc5d015909ee3f280190e06048c0068c5d000a0b4a0bec1a102f908b6381828e82471c9c15c867901ce1a543bb877f0efa610400c828730120e0404e876b0246046424f4123907a0bb44eb843f2562267c9f3852b07fa1f6c841812281cf0ae439380af01ce05ea0d0c68b1e0905f67d5803882f71f14283834281cf0ae40578479257e56943818c5d30821c9c1c082f507060a94191817d019a035c3f2827b01ce17c42fd87c509fa175cbae85c9036615042dc8fb081cf1c9c15c80af07021c0c152817d019a1f94073832305d611e495f95a5003231743e284fd02f657d4116861d07b505ee06682b90702) (ReplayFast.packedGroup 6 0x2ce1478023000200141078245016608ac002854b0452082a059c135064202ca107c135051e008c107823307d608dc059424998ba310211bc0050c7e0c8462040b381660a3a119c28f00020014115cc990c7e1302107c135004618f433488cd2086200c46788a9000a4d4c1078c97064208a61148435058a2f82114c0191941083e31e8797150e0fac218967b0e36067e62e8038826b0a3c0118001000a09e409a819f0c7e083c12283eb18ba390c61e8c410c7a152c4df82159af635f469f9798841f0a3c0cf863f026a000413c8023000a32545c18c99047e443c31e87970a96233c468889d116e083c61d839517c21c8c27f98510ece4f8c6bf420f800a2e0c11f8789082226fa0cfc135000209e40118005041e325464b8b830f0e04ac11f8215072a055c0cf9806842b2e0c4dd823717c1083e09a8c5d00460fac0028c3f16de30f43c382a2826b0a3c09a80b2833f00143488ca11d7104d6107828e819f2b0c23e8a791c45008e067828f000a2c6401181351011033e00280cf033e2c2c107d2691585067e00280cf00022c4c31f8b0f0a96082c3978b16826b001438c8b1681cb1e5c31e85670f0e59ec0b796d7123e46ec8b9820f01da22e428f83592c3616b2011c00518ba008c57a40cf80020014059828f1632317457a80cf004710442078acd00462b82067c5fb16322c4c2a886fb20421564056821515c102ce2608001800a010c05980011632589c23287b50f422c3c5868777162a04d423684712e262c2a000c043019e02cc0008add0f6a1ddc072971308da1e8456d962715aa119409a8ad281cb010c067800101662b743da87a115b6589c56a848b0f1611945698ad101ca4d4a000c0430002067cb1384650f6a1e843f28b33165a2cac3c3856704522b942098b35273e0eec39e422985ba067e02180b300021f9459b40018002067c0f8c28f0397001412b419f85ba000209ac6f702690006059804300022bccb1384650f6a1e845748ae70f162bbc9a9815989160392000c0cf18ba023405984dd0fde000406f86270086067c150854d039611b443a889302b200320e5d233160d067e0218c5d01662c1c1c680cf011a037c0cf804301660a3c62e8b070a9a072c09289750e4602342098f1103e20dbc706884b114613bc23698d304132af444941f1808602cc2a6862718ba2c1c3c48975051e1c8c0f882732bde0b5ca0a846d00260af444941f188a20a3a0e5c08d08260eb442f88611092208c1668e0c833f033c62e808d0166010c583838d051e104c006819f024a0eb442f885910c2212482188231c1a07b41b7823522a611220cfcc5d01be189c9ec8159968a037c0c086f703e1000606784dd0fde3174391808d0826010c23287b50f425fac0ab800104560de2059cc5d0086001406780b307c62b343f28b0b00420ae4570872308222022059c7e50086033c002802115f21ebc15c8ac915be1c8c1508af50f260a3c3c2830706de112c20a88190ea61bec5b58038808731740219627000a02cc0ac899b141105660219627051e26cc0ac914f0036039c021962718ba02cc14789b3124a4f64067883d01be04340028167011a602448c416b84a231d20acc0b30086589c1478c5d1366033c6dd87e5014f001448c810d014e059c046815882cf0014b818c6882b3001406f93d90bba221c90f8d9f032a397a06fc873176102ce0219627051e31744d980cf021a00141f783e913b602cc6dd8bcd0fca029c61e808d0df6317402180cf1b423a540cd85dd176102ce8a7912f0036039c059404398ba059c0ac804302d60f8406f801917bd037e0b5816700860f8463f8165019e0434002831501be31d443981572732067c3fc8c68833f31fc3148643190e0b4c2fb8ea081bf0564615804302ce05ac1f08005019e0434634808d01be26cc18a848518d2189c63f81650072153439790c7190e0b4c72e8dcd1cc105ae0b38159019e010c08680df000a312c3c48129082205ac00c8c2b123232b42a682cf283a05d61508f2682d700140b38043189600140b38043019e04346618cb90ace104400287e5046632b20b3c0cf0086043400283ef07d2059c62e9727188230fc34693fa82cf31741f483ef019e00140ac8043021a00646158bcd187a104c391880882b3033c021810d000a056462e816718e60fbc623816b187e189c98f8bcd0df25fb20b5cc5d02b200140b383ef1882311c0678043021a4fec45789152215059e62e8159019e010c0868005189604a40b58157000a330c00685f70916059c770416b819e010c0868c5d000a0564625812919860034313818109160ce4021800d02b20014661848b019e189c62e8181212a05ac2cb8175111219f437b80d082eb037c4d9892482d73ccc0ca81931c321f6c7bd415987c20fa40218c5d18fe059400680cf000a122c0ac8627030205d40b5819b2e2e3cdc9cd8e1c82eb033c0028c5d001a31fc24581590c4e060484a97171e6d05ae0068c5d18fe122cb8b8ee482b317dc439815702b23b82086c10d07c20fa462e8b80821b00145c883ef18ba2dba021c0cf000a119486f8c5d02ae010c0868b8d170e2e145b7848b025a05d2086c043019e119462e815721be001409b816b021a32fa0b5c00521be3174067846502ae010c09b87b502d61ddc0cf8cb50ace0d34390980717d9067e00290df18ba))))) (q (q (q (ReplayFast.packedGroup 6 0x31e4644872d01fe1bdc245864111ba405431a82df2cc624ec0fd8122831f2f6401c86fb0e3a149c0c0cf23002a2dea0bdc789081e1c8448f416b815a00820b3c62d05850596397875a82c31cbc1054137800a246208bd639190d04060948bc480c70eb4002838d1631004608b8101022e004488a8063160215441468afc826b1e84380965a80c7004408b85e91296018c23a854d15f1045e0088b07026a045c702805916060b4457e4135826e2c1a008c16102ca1c0c08097eb00222be42a68afb08e204d456f941d15961c7c399837d180e105457b92d9098105960b086f70201058e38f8a0082c32c1c08b80118e4a417401c872f0e321c940b08afb2fd62b2c3f28b010aa2225457b81210f8a2bd4311879915fe18e400882a903c646d20b0cb070e4a413409bc6fb160215441a080388203552458140638bd204dc03186bb1605018e57e879712960404031980311de15e42ba82ad20aa2b7c3908fb882032bf43cb862715f21c7c7dc863520aa04042ba87ec826f252c3d1857310ea589c377847b0d3612da09ac1610a9a1c7c09a8af7026e105420b803915ea0b04b46839711e623c46048b0282c31bdc17541378e3e15341be82ea826b55249588b03082a3eca08bc34312261f8457c86fb058200e2086c1d314dd042e31d8429087d03e6238948e81a3189c2ee868081673c6c5ab40a7805a4232051c2271895024634986ae80ff001466b4055800a213a021cb3729622b7201ac02d1925004e00987e518ba01fc01a86ff001a1ccc379841d191a15443ac88fb11aa0054697810c806b31740c48a0900261c94025805501ce5bf4006801b073e1a44702885b02d62b0463f401398ba059c0c48043191a152c01a807f14121564048801302d617ecb4590b301a25ec477540138f4e1a4437f8dd903a20e7444986a9002a0af485587c3002502462a580050312317403f89190e46312c3cc800d2e2e1ccc7dc8069049618d431c823f08e2321c086950d02d5010e01a8189051e001462e807f1232059c391804313661bcc37f800d0a9a0df420a92d908960bd40534035800a062462e807f1232059c3918c4b0f3231fc01a80430de61bfc006854d0e6611fc1be88f5077a237c0b1403598ba31fc0b38005031201fc48c8c4b051e32342a5863d1a121d9c2b78567058a321c01a816a80ff06240f840558d66012c00b83e118ba1ccc02a959d12661f8437b8e3d0071015662e801707c20fa41de83bf082a012c00080052e2e154402a9791080640f47e385fb07aa3acc64386391f9101567a481fd1e7d012e00b8001009601541f083e918ba323202ac00516a6164462e8b008097005c000800500960f8486f87b5169e1dec02a841507fe100481e97910dee024202ac0010096005c1f090df169e1ed43d18b4116a256747c580fe8097000462e801716020f9462a90df19121ccc3da87a318f20594002848b0dee356479b93811e91008e111892b300a339a00bc001000a008c00b80550096334202ac00507de0152025c001000a005c02582dd17d6103c02acc5d1889012e3da877710a20004002801717d6005c00280010046317462287890f6a1e8c65e877721be333439088d72d4e23cc0918ac30a2232a200bcc5d002d011e3c38789187d005e09a80b30046000400280170f6a130431f8777008e154402a939b00962f943564055800a04d4059801700461eec00084c10c7e1ed43bb80470aa2437c02a8951038613242ca86a911121c9c03f40558f760004260863f0f6a1ddc02390df000a01543e18727089a416c0e184c9111201fe00a818080ab49dc09386a90216028c01b40478002156200bc023026a05840598001000a15642a88017008e01fc0688eeb026e015490f819d0186453c71240d183360664712874f1f0501fe0029791000217e42fd84c90b260e64241807f01a24d6c0029791021a045c110827681a30014bc88001018a030c1c389eb02fe043408d8117300a3764673407fa80e27ac9d2404780020014023807f107a2f0c44485bf0bf101fe03f8ff71d1a138c80b407f800200142fc85bf111201fc1e5892480ff0014bc8817b021a420c08b4047acf218342fc85fb0b6a17047598dd6802f00042ac802302c2005c41e804b008e0b54b3c860d0bf217ec2b988430b420b543e191b909b1012e025914f01f201fc26480d11e06063c75a40d18326066474f407f9e76064c7c140178002156401181611b76070c0928017099256fc09b4017800215640118bc3111217e42fd85b70b7a59e400b807f30160134892813d1c4603440338f39027505860028c3d07de32b209bc0051f063bac89f87db1e760654712413580460004002884124ca482c3168157064617ec086823f026e04d477a8eb7213e580c24c8eeb094e3b8209dc6fb0dee003209ac725185652bc0ab81370bf63bd475b909f2422580c6da84b31dd502ce0118001000a04d405988413082033c318813b086a05845068c9718762f8409680e7000a325c2a8872100225b245318c9a82c3001409a80230166610400088410c6204ec21a80cf048a0fac61f8bcd0f0e058209dcd11027502ce011820f026a001405987870f12085464b832118750856011820f01661e243c38135051e0004002824518ba30fc31f82370c7a152c10a96dd22c25b646c3420f800a32541f58c5d1879) (q (ReplayFast.packedGroup 6 0x4b44161889b117627120fac07d00f628e455592f911c224cc6138a1b039e1e941cb8f4c839701f45309421039e2942095c1f503f21f148f283b7066503e662e824a81a7004c008400980123174125800901a6195462e85ef056e03e4aa8801112fa1f14095861f25c627c207cc1cb0caa31742f185ef06b6413c07c835c86b701e403b8977128a0d6c4e040f986664b6c07c893f2cda258a07cc07900ee04b497180f9132622c4412837286bb01e403b898912ae29341adcf0706e50ade00480d30caa17bc2f48c5d056d072e32a8c5d0bd217bc0e582b78026256a0e5c6550bde178c62e81cb064624fc125c33325d5072e20981cb103e22ac125812f0b12159c009895e849700449fd89ec839701e403b837303d604ac00840d38396002412580d312d629da125cac500fa01ec47592f881a7002403c807d11864a9496d8a9e8013034c15b8009153e01e403e92e51182238403d92f91589002662e865500f20024125835b0026256c2ef895f0ade18dc8d188bf116e440c1b5435b866601e403e807b254a5744460846d11c20d6c01c871529920c921adc07d00f24a9445f88ab2ba24b8c691812f127e16a41af424b8012004c4b1400986660d6c4f886550bda29ac87d8a7d00ee01ec32b824b0c7a2adc528893523061054090905d08961134ade8a171326069c4cb812f00123b321adc6550bda0ccc87d818900f201f403b835b118a20941b6837714d257441b9835d20ba26421bbd0fb0caa17b41ad88bd119e01e422992e086db0d6c45f88b713da27a431b949706d75524192435b80f201f4952903b14d10ade0698ab315220adc62e83330f890ade32a812118ba286c0ce82b71502177c87d812312ce04b497142b78f321f0c32a807900fa15bc321860b0c0a22fc4b388ab116e17b42d58123091642d415b832481a701e403b80d30caa3174191835b033a259c87d85ed1502048c19987c528ea188c4cc8a5706e643849a9435b864631741ad81cb0f8a51d4311836b127e262487d824b13210dae312862113190d6e19987c51b56188c1ad878908220dac4ad8a4b21f629a47c3871b14e50dae03c8077025e0dcc40f88ab0b1a449c1aec35d21f60d7e238895686bb11c4526435b93d2278c00890fb049627b2191cc5d0025072e62e833281a72b140e589a515660054c148a270f32073c03c807d00ee01ec39782c32b4e299420a809f01a6100c39b8e6c858f001451342c380fa01dc03d92d125ee4be20e5c1cb045b317450341cb88221e2403e807b25962b1209bc0051305030662e8c7080d310942134013839608b409b83e107ca01a41f48013000a062433182c318ae012432d8c510c6a18e43d180c118a50b0e38187252dfa2784073801b10821aec3488c2b0de217ca0e5c13707c20f9403483e90026072c4ca8c50839708b409b83e107ca01a41618c4c80d308b4331813707c20fa400981892a921c0c0e591230f460c8c917855100d20124632822d0cc604dc1f082c680d331ec62f87330dee0df48c98068845b0624025813707c20fa43818012826f08b409b418f8e0232d209bc137031e0fbc0c480170dfe003209bc22d026d0b66aaa89ae826f063c1f78189002e1e5414781cb026e1c8420787890de61ccc16c418f8312005c00286ff188e062400b870306b60474002818f16de062400b801305462f34209872122162434b318c3f0c4e482c01086a30f890d6e002818f16de062400b86f3045a004c3c787b1122a2354405422d83121c0c00b418f8312005c1168189002e1c0c0028189002e004c0d086ff179a311c3909611227210542a892d9031d0d6631393d910ea177400284e686af176470185d486a343a488a828f000a1b4a1a1d67d0e5e1da410b433ba22a0a3a0c6ca0b0319075637081d508050ce601985d730190cc6be9984123650c86225833b08a10c467b98bde860f15d48e242eb818a46aa08dc57f0baa046c93c42df893657d4a2b42ddaf22487c0bf89f903fd0b669e088d706ed0b5e39087d285ab126c24e80311db10b4e62e8c7a85a3001465742cf9576103c2088b62859b1544b6b42c7823a0b0e2a782c18ffe082a15fc3df002d0ade23694c885471ebc0f8429d87c6097a13dd0432b8509de31c955884e71fec1358501040509a6245900284bf3174008425d8c921c9c9b597b10d5d095e00282b684a7001422b425194f20972125c4710ae107f620581fc848f1c8c8c242458dee38f211bc0051645045608a827a81e318bc078416794f2059a119ca7908b9019e016806684570014afc4229800a091a065c0cb0621089e3bf829c84431c7c1ee42158e466142107c71b175907f639092bc83c716cc12941d38bde172a0e8c36f0e3e26ba0e1d79d19fe5c320d0c2b9308200820b5c2b902d506062b993d90bba03443778743214e17520b2c68b174d047601c81650302067464680190a560474644419d830205940cdc3810a560ae46024199a69e5fca0b2c165191200640c041658dee065462a819902461e1c0cd94c32b3a311420a839700720ffc38c9691060623940d088f3086605920cdc9330fc224bc0cc812318aa060423f8c6330822dec44289bc833331540028c45298624cc3f0818108fe184c6314195800a0afa0c9c79d0e66105c73f4181831e3234aa48039031e32343818bd90e3a060402590fb0e82) (ReplayFast.packedGroup 6 0x443c4841116ae1c6c3e088250426228475281eb167a04942ba98d308da153410a406596ae1cbc30f87e5166e012c56e8c5d0022104438d87892f4e2d143cb91bb0c6a3c7c30c827d0d05012e5ab87e5166e1c6c0258079165218ac13580650a46027c2ba81cf309a3c7c90984bf0c6a1bcc2a68342813f31740e781b480cb1f9459b804b16ae01e45948b4d0166019459e809f01a2224c00640d184d618ac9bd88e711d622ac46187f2813f2d340328b3d0fca02cc03c8b2904d618ac59b8b5718ba11b48598221036a304c44d40658fca02cc03c8b2904d618ac59b8b5718ba01942368221113622ec465809f26f606fc00682010d2204f40b6825d04e501963f2887500c9027e3f280b3169a2cdc5ab90490c0e15bc31a80d1168901ee42e8062809701ec331809f0d46012a04fcc5d0f8a4bac313887280f70a8462e801100f6433c031840f08222bcc9538adc80f70ae462e801115e6103c5ab8719060901de3cc807680f33174115801080ef001458c4075aab64d0498787e10ee901965a28b57166e2d340598dc10331017e6348b81011a2f7a028c5092ffe081c089816c8013014402f92f30011017e3c6800880a30014486805111ca551a028c0091442317441d4009801201ec028832312a9014662e807b013e01d4004805f00f25bc4192873300a228cc9b8815c80a3002403d8c5d013e01d402f85ed00ca01444da841300f201dcb809322813f002403d806500a226d42098821104a23840828a3e80f701ec028809f18ba26aa04fc05100f6001404f40f98742004a04fc3df136101ee032805f00f201dc03d8c5d013e03e40fe884510962134821882311fa4ab408e837302465bc419287332986203c50d86f327b503e604f8c5d00ca002403b807b03fa212c41192ad046e047204fc06500be01e403b807b013e0c8c0fe884b10460dcc07c895b02363c244a7411b80be01dc03c809f00ca01ec19181fd1096208c1b980f912b604d419288452086530a07cc07700f607f442688fd0bde4c1c35d86f3064a1ccc407409f800a317402f89d901a617bc35d87bb064a1bcc0c9407d8d124bfa032c06501f201940048131130d01d6032800900f201dc4c389df06e628b2028c12b013e017c004807900fa04dc0a08a391522072c0918051103622ec3058a810f46001450d83e52802259a028c12b0282027c09b81cb0246017c0048a3900f201dc2068a9103d208f44b385ed03d60494032807500fa07d430586072ad22a0431a92370b3e1e8c31f85d10236175483884592c1a014441c41f580be04ac0a08137001228e403c8077081a027c0f5812521e206743c481cb0246230c48f816714ae1c6c55541cb9522002451c840d00f201f403b92a5118a20941b981eb071e04720aed1151461050604f8137028223ac451815d03961f94528415d8e4e027c09b814111d6230c0ae88cb001201e403e92a50c121d9c4b58a2d081a1c6448e4141813e01f403d814125f2057603c807d15324a94305860714e62a2431a8358828322ec0048727028228fc20687c50fca189c5308a730f0e23da0a0c05f00fa01ec0a0413780ca01f403d81371182238497c89a0826f017c04f8065132601e403e92a50c16263488a89908257027c032800902ba261c4c9812b026d0146028833882bb027c62e807900fa0574956881b11764b944f883df000a285a0aec09f001228cc51f807d284104c61ef813681f331744be409f80ca1f7c098809f02ba03e4555415d80fa01ec97c88eb114605740e5c07d00ee1534967415d81f2295a04fc15d0e320b0c04f898882bb268453092ad2546485a04fc07d00f610349568821104a238404f41418e2a0daa098c7df001228fc5158009058628e407cc61f263d017e07c8009148a01944d2840d00f201dc03d805f13a61c840fe884b1092208c0f581e9255a049411e8ab312e650249a08a7680bf2b140048a4500ca2694206807d00f61c64aae8009148a01f403d8065134a103438c807900ee1e1c3b2878914ee1c4c50388ed00be2094b8040f98012291403289a5081a01e403e807b153e2b1438c8f5480cb01941638065045a002403283df1489019600480f900c904ae20b807900fa4b948c595c280cb019400a410580fa01ec38e809f8e261d943e040658b520014082807d00ee019403d8e7b10720ff4740809f025628e420b8a1a820b027c032807900ee41c40988c192026136426b80d70a9204147338e65094239aa082c09f03ea07e40e5409f80ca01d403c807700f618940e786511072080c731830f061a16a429181412dba027c03a81cf107201e403d80771cc60c342d489cf0c4a080c32881052db1050612a814109a2424a082c625039e11a43d1815d0af61e0ca35865307220954b21409fa22a1894101899d044a19da032c065013e01e403e807b02562a44555810525f2190c12588ea825701f415b8a5128422982032c12b0666026404f862500ea019429184690c6a0ce42c096eb06b628ac1618a3e86b701f403d835b14c2283c3cc84172b4d0d6e90b82c31136571c51043338c4a04ac04c809f00fa01ec51c833300ca11a455586110e5e4be4b7588e1143624ccb15433380ea186c2c1858106710ade03c807d00ee4b44161889b2f1e2a62082c07914ae2aac0828a908497230c54092a5222a048a0fcc07d00ee))) (q (ReplayFast.packedGroup 6 0x1dc5fa40c781ce027c03b8c5d018e004c08b878907be2c84728892f1b4e43ec678411798ba027c073801300ee031c6298011022e39444978c26822f1e1c63687032de208cc3ff874103f9039e04f8005198a33240638c5d18861e24728892f00262c4487d8da71975027e03b807b98ba08a203bc00500f6027c62e80c700ee027c03d81171a4e046c616872118ba2a8416480c702b2210411980e70036350455085d70fca359c2a896c92e7a1f4c2bf84d30019056603d809f0dfe003408b8d270e4a05648268d6682b301ec04f811b185a1c8462e82c9018e1f4a08bc07b013e046c6168bbf18ba321c16480c7022e359c66583e10086153c3908905283a22843f0846d02c6350416285111aaa00342b985e10d221bfc85c4117813e01ec5df811b185a317464382c902f6228c08b804302b2058c6a0415989ba04d411d88750a8610ea08dc0ad00320ae42958b61301101ee063807b02360f8c5c48cb1025e1bec13a8cc88237317406386fb110a149a03dc11b00f60a8a08dc78d018e1bec08d83e32ec22fa208dcc5d018e090c5eb40b38c4e482a03bc01300ed027e04f8655023617bc2f485e324ae056204fc655023617bc2f485e302b202cc08d80c7049e19542f785e90bc605643f2809e82b331740638c6d18ee093c3f28c60823731740b590fb02b2046c63b95490092320a08dc16b02b2046c3c490fb018e55240cd822100da0b5c60e4221956e01240bd8c28823743ec08d8d352a92012469e415982d6046c87d8c5d033a2ee466281231a9e1e7c09791272a9205646b1416b932a05ac62e925718ed05ae0b5863d0646552432d8b4882d731740098b46818f31740638411081a314c5b2819b02d6321a063cb6516f2031c110819b177d08860028b8907c62de20e1ce230d261a5424181c28317062c94b948a84071cbc6a6409b877e026a0fec5590f12362c0fcc551023904fe00c852b027e00320f5c7e314b207aa0fac0132cdd0406080811c8383070415241bd9a5606f20f8c2f50891003e0078c0280c7004c0314065971601920dac1b50f9d07ae76f8db109663b920e5c2232bad070614d86b70d6a3eda09ec21b02790486a848a7e80db01b467a8c5d03e231ea036c1eb0caa317463d878902421bcc0fa811b0bde1ed469b8d570ef21dec2a8819b1842103c390817b236a22bc0e0806d1766072c4b241f586462d0a090c1fd1766048462e8c7b03d6448c381877703ea346c3928ac32e261aac69b846d054214d20fac1eb2fd232fc38181fd1766317463d81f91842103c0fa8d5707c22d0c4e385b11a6d07f662e8c7b03f2308420781f51aae1e249328d1b0e460b644df41f9833607aa0fac1eb18ba07d432a412198ba31ec0f5838d024232fa0f5c2d303d600320fac5ef00262d0a0f8c00507be32fa0f5c00507c632fa0e5c47125a6346a0dac2a717a5066662e8013163a093438190fb260e3394091855102c233b20cbc47b0121050e0cb8f5880af015c158814283271c94bd140098012586a072c00901c905b60048e3e82bb00248ed41418012215a09ec00922ad02f600480bc826f3a5c0d9804281c709e4071413584e2174c2f5823b0a622c1204cc625039e2294c208bb50e4e14acc0482b9061e02641a786ae8263621c0d9412ba1f6097a08dc5ed0ca904161318db881eb17a432a40d1800a414a063c409172d02ce59c83e11961027e653807d87c22cba03dc2b907cd01e6b3584d480cb37e470e86bf1c69018e00b829d0085012e3978bca8087317400880430096018c032857500ee103c2088af315ba0d44a8690590bf23cba03bc04316a6018cc188b3716ae1c6c62e80110f12235c48288f31142238476b90dd0eba1bcc03b84bf04fe4b4497c870d08da0c6c34493f115e501de5ab8063166e1c6c62e80110f123b5c025806503f618d403b91ba80cb010c5a98063166e2d5cb518b4c80c7010c2d48b570e32010c5a9804b18ba00443c48add014210445ba87c1024a23cc4318063048a0a843a2800c80972d5c0f88af30e3a012c62e801100ca2b74208887300862d4c3c498370f8223cc431806305421c946fb82450019012e02581f115e5012e59b8c5d00ca055c4398add00960c5404682cb01be031407a94072a725a7c054801d06263aec26f8ebf1da60c5c765406580ca010c00a4065967a010c5a98b5707266104bc98b4c80972d5c38c80650606012c03c8b2918ba004403d88eb11c2228c1098add3012010c5a9808725a2609a03dcb57016a0064006406580f22ca4295804b80862d5c62e80110f122bcc207871d009601ec18e806480f72d5c579871d18ba00442078b3d0f1201ec97f876f0d16003419388928097012c03dc2a116ae2bcc38e8c5d0022103c021878900cb0054439807a8097010c00a8af318ba21cc0ab80df0096019416580a9126e031c00f84d51d7a0c5c768406580ca13ec27c404b98ba037c025806509f613dc5ab8af30e3a3174008840f0f1201f4357406598ba055c43980430bf63ba2025cc5d02ae21cc16580a9018a031c00e801f06261354764404380961f940f8804300ca02cc59b8add16ae1c6c62e80110a9a13ac450821280cb187c98f8b570e5e1f9459b804b15ba317400884110e361e24021809f037e5e9c0328b4506ce1e5c06f84672375027e02587e500862bcc59b8add18ba) (q (ReplayFast.packedGroup 6 0x1ca0a5c6ff295e224c3e18725029505563c489231156433c99e81752c09029e9ac83c7310e029c2024145800e107439080a88263001c0ac411b8e4a11e40484117ad6201da08ac57500ed001e00280068217317c4c28bd481a3210c03b40cd8c5a5c42065c61500ed031e4ce8076807f00fc32a40a9800a4f92049c0c50195023e3c484091239018e2f0926c80af612c1cb805703e500fe2f780018e06000201ac03106462c7c3a58031006a1bcc01f90df00d900fe37b803599e600d401f806d00621c0c32b8a8f0e661d04817403faa9200c201accf3006a31746288031081e10445fb8b9510a261045da403598ba31443c48551110633da018cc5d032100ae018802b0555009610c8f108043188c03b40078df631740038021004a0c2c21f80390f1a20241f187b1199e24542a8872111aa19bc0498bee804b1f9400340218fca10fc010831500320684295941f0606244c48587e12086009401c83e3171d009621f842f12820d040b685511545008621f842f002a00fa003c43f085e1bec62e87af00420ae40038025002a00d401fcf210f6615441a0403580420ae44db8808804b189c3e286a70d4621d409a8062800f008421f80252776317401082bd05720abc21f808f002a00d401289b70ab21bec01f80a9085e004c3d781bd0be206ccbad85bf018e113400383fb0d4a076c3c6941f122646445d087e121ba3c82063d79d0ed65d7201ad57d022a5c32003c1730b8216ec2df81a3111200dc0f5848924e61fd410883fb000e06ac90a402580420ae44db808f18ba156437d8015007e031c21f82bd0f5e09b4012837f0f8a0cb422382f105de204424b86330dc20ffc145860f0be2069c24894c0804b10fc62e86fb00420ae40478015007e09b412d89b70ab2031c15e80a9055e1ebc3e2844b0c6642bc21080352a5e009406685f1034e15ec085848f0d221e9c068860082171ebc04785f1082a008415c80150ab231744db86fb0d3a0b9c352878d01a22e748c8911d16b61ffa068c1e307f61722066c2af057a260414586ff0d4a39e4058c0b109225152012c2f30049031e01082bd05720054054843f0df631743d787c30d4e1a7c3518731018e096c066844b215e0344012c2e50362420c74a8fe31f8e3f540128f4481a3008415c8015087e0abc15e86fb18ba1ebc1458889091e17c424a810b12f2149a066c32d088e0bbcb6581d5051622244b885f12cf24a22063c45105de06f444485f10b7e172408a81b2811f008415782b9057a10fc37d8c5d0f5e023c3e186a70d3e1a8c4d9806304e24ffc9f38415215e0dfc71682ef05c6179421180c71a321574406937f0dd60334235870b0f5a24b48588253137201da063c68311120f5c29d93550dd20f12047c021057210fc9758c5d0df600fc063877f04e21f14858861f08a2089cb06808e818f10fc62e86fb00420ae4975803f04e20af406886a9216621dc08b85e5018e06f208bc43f04e20084228844d05de04c2068c43f00420bc49f340c785de4f9a01fc01300222b241f1803f0a4d01f62e9822f0bd64fa203dc2bf002101de03e80c701a201f4063807b000a326c03b811719f617bc50f81550d7618d42a1879919fa4a9c7dc872117f1045e03d90fb00fa031c6788117009233f208bc07d018e33c408b819918ba00646298bf9156e05ea08bc07d018e01ec002807721d217b47ab89c313ee0514678847d06520b7c2ac881704d233f2068c323164101f608d80d1022e01f403d807722461c0c3c584c12766300c20a836f02d61c7c399875082d701dc03d80d1022e1c0c26093b3082a448c3d195490236358c32c806c81a33174009807b0caa01dcba885df01a1046e2a6807c81a301f408b84dd01a1045e62e801300f601dc54a86550bd2074c2f1807d18ba2bac0088b39167e103c127407d80f6317403b811b03a6045c03e411b80ee01ec2d4816b21f6046a0b5c07700f616a4690816b0caa17cc68b93b3082a392a0b5c07b00ee05ac38180ce82d701ec03b97510237317403ec005194e01f463040d1968e2cfc597854f02c22d2a063cc5d018e01ec08d8c7701a205ac6418703260e01240ce416b82d61aec03d416b81a2031c08d8c7700f6001462185ef0bda06741a98c6c823701ec87d80d181a6031e068807b00ee5d441ef8005196203440c4840900f601dc08d8be93082329c38f92a7018d046e03d874b0e4232c40c4807b018f331407280c681a30e8400980d080f7046c03b800500f63174009816b1622098c37d89f5199105ae62e801300ee0f8c008826300721bec4fa411b98ba046c39381171a4e01dc6b6833104524bac6b3854f05720064c04813f001a021c47588e5114623cc27788c908da1bcca36411b800a046c6b6872f185a045c14c8ccb0f3205ac6a087872782103c62e8c8682d701dc00a89f702b30c8c021411b80ee005420a92d9082a35b43978c2d022e0a646938d01277e5c941ba839707fe0c0c08d8d410f0e4c3caad84e10ab5046e03b839707fe544c1818d6d1542070cb848d552c2e003405a88e711be03fa08bc72520ba01da073c7d30019027e1f0804280ef039c04f807718ba1d2c11440e798ba01dc191801101a22c82063d0fb1975027e03b8c5d01ce027c67d83df0239027e073809f00ee31740638c53082e0c8c0088e4b21f631da063c0e7018e) (ReplayFast.packedGroup 6 0x4ffc14c40df85a6076c314836300b60374151888512461f04455882506b2027c0e982990b124f4450c8565037e01da034c2d303b6016c151888504aa0c1406f82470e6a1554186891d20860becace81d5001a01a43d4830b045e060414c81571daa19f4757430b910a0c2a186c629110a0d8c117830b8f2e1ffc9e0424780b60c2a06fc2d303b6016c18280df0c521a0c138813081bf037c0f4c5d30261037e02f822301ba027c0e984710546037c1388683032653f445688b11142209412381e90bfe39dca038f7681bf037c14c8157280e0d9c758430580b60c14185c05f04460374151809f110a2414450854d283a4b3c23684bf0616189c43a822f2cb20454065430b844611c40e9430580b60b4c0ed82350546221412a87350c521a0c2a18555120a24743f0904305f607540349573110a1ffc3ae42fb8f321ffc3e642f58c52370a169c05b0546221448e904305a61ffcb1542e78bfa1972171c5fd09b101de30b807685bf186403b42db8c3601da0e4c1c900ed0b66267807685af193403b42a98ca601da144c64b00ed073e0e7807684ef160403b42178b0601da0fdc62500ed072e31080768327187c03b418f8af601da09fc19b027d024e38c90dc804b063c0d5401f803e009203dc01300f501e6296807880570074049401f803e00aa0b2c447039505463168192821b1e1c5d440ff80a60a22056ca2303a9016e00c80ad0e82003403f868b0e66088c02d822f0ce201dc07f88ad126657a431a810d26a6074a086c2b90e4e04340fd8a3b097e153410b40ff91b603fa02dc2b900fe003439982230e4e221402d815102ca09dc08e927f097e5a5a13bc9050a9e351446b88e10de624bcb48877f300d0596acf845b03f9054603b978b02a2289202dc00d0e66088c39388850f7a09dc03b805b02ca04744b581d284ef0ae400682230af609dc25f927f20b2047412f800507026024295813f207a4a2c47282fb11e61bcc4d142778e4e2214b71937b0c6a23ac95588a304be4b6cc0484db02390596345879502ca130c2b488e71aa657b489941dd8a9e088a02dc07f2d46088cc20809f00fe09dc02d87ff05a609dc0e986390f32288c49788bd276a07741544277ad46088c2a8800503aa0a5c3798c2b2e2d016e0e9959f0c721c64397805b237609dc0df8799082a51740ea42d3800a0752165c7c7051d0b263c4805f1af10b1e3fb935111b10436017810c858b056404f825787be095a161c0a901b90afeb388158839b1a6414741c3839a01da0ded50d00ed01fe002807f0379067e00c800c80ff01fc0e183df033d001e003981a8407001c10140a9800e02a209fc007027d0406003810080bf001c02f42b7800e0c4209bc007026d028e00380a28097001c0254043800e010a159c0070661037e00380de8563001c1d1400d800e0032155c00707490a9e0039852854b001c54b42a3800e0e6a14ec00705b50a6e00390328533001c439428b800e146a13ec00730b109e6003976284eb001c8644273800e5c6a134c0072bfd097e00395fc84bb001c5334255800e2822129c0071451093e00389a68497001c5464245800e2902121c007148d08f60038d388467001c661422f800e31fa116c0071a0d08ae0038d148453001c6564227800e303a111c00718d108860038d1e843f001c6714211800e34b20f9c007174907ae0038bc483c7001c5b641db800e316a0eac0071895074e0038c748387001c68641bd800e335a0d8c007194506ae0038cb88343001c60d419d800e30ca0bac007180105b600389d482cf001c5f84159800e2e7a082c007184903760038bde813f001c5c0409d800e2eda04cc0071721025e0038bae80ff001c04b807701ba01fc54a8d732b960264699854b0d1e35341a885591ac2195c80f96450bf206fc082409981ba610403fc007012e01dc06e809d01ce413c6b9809900fe0acc6a6407f81ba0274073807f0772317404f82b90569026604c809d800e056404e8d7282b3001c62e8039179601fc3c48411012e1e6403b9747082a4ac406e40e7800e5f4a04ec00701ba413cbe98c5d00722f2c208815900fd026600397d318ba00e404e80dc80ff001c03f4097800e025c06e8ac7000a0e0404c9809057214ac00c89fe812f001c06e872725b635cc04b984118ba2f2c01c878908220064073409d800e610409281671f55025e0038ac701ba5f4c38b92db1ae6602415c8019012e027408d800d00921edc7178d60813f001c66b809f0071037662e800701ba35cc0028cd7187200e420791b302b3001c563814b07c2010c1d9807327cd052e00387990f124f0420a814a81bb00140cf80070cc600545e58e3901ba35347d5800719ae0e343c48c392366248c0bd90cf11460eb415081631a661c946fb80e681bb001c66b838d0f12056433180151c722f2c61c8ac70ae60c8c02185e102d61f04431816d024a04e40a383ad054203743b58d331316344a0b6c0070bc23c5c7a7846d130a34ca0b5c007236505660cf80070cc600546b0878902b2353471c8c3923664cfc0068e05058a34ca0acc0071ac2198c00a8bcb0ace317410f803882974ffc04f4073800e080c0398c5d0ffe0e04096840f0a3646cc0aa412d800e1cbc61c4073800e146c39595c10d221bfc62e87ff07020e1c092812f025a012c021826302960af417782e32ca2)))) (q (q (ReplayFast.packedGroup 6 0x4c42b991150122002c02990e9146e04e4031847b055e0ae4536866d21265a7c0b68081017e0974127855d05b601fc046854d09863a1a005c00b056a038a005d115009a00a4048800b00f20a3c2f0814900c6211c41f825f05060154236847b2efa14ec37f80190a9a1fbc03f8a9b010a0a2413784c3041e15746c09154810b01542a6828304be15641648307282a095c04680a880f344540058079010a05242a68054810b002c19d4079801644541479115000a02140058dd9009a2f3c14e814900f1021688a800b000a013414d8dd9212e097c03cc00d00b3039c015c6f71a8a0df43c481c68017024488a83230086018c23d85e1005201640158847107e14ec03c87db001602141a381b90576113203cc029222a0c8c02185e10056211c41f853b0ae60244031847b0ef65f2402c81bb04b605f423d80c88057445404880290646010c2f0805905361564031847b0272051c2b980790376096c13684d3016e033404280db005600ca064d46b0191033629f828b204502de04880630272178488a85732a9a1184911818104720a2c80e8f5d0bfe409a03cd11500520c8c02185e110fe024402c829b0ab2018c23d846d0272051c62e804d000a1f6c945807921260e6415182750592020c2ec981700160a7c18182de810744542b98635055214ec28c891f11ae01fc451892f041e0aaa03cc5e1222a016414d855900c611ec2b98357010a00cc2f0887f068e376488a800d2efa01e43a0845105d2070203cc1f105da322c1f9829e80b309c48ca832f155a06ea026d11521d204c2014d115000a0134014835121d20c1490f80c3002900a60028059028e01340888091222a01fc01486950ed6020404140298122001402c806308f605dc0a385e1009a044488a8573005202042eb84b709a617342e7823909aa01e429c828b050e0a6c8114029a22a01fc048800500b2018c23d81470292178402681110ae6020c014839d14aa0ce426985cd0546501c13a800d018e0b8c05b80dd019a3ebc04f40dd84461e2416e40cd8986023474440b7a22a03747d782268107018c23d91150ae62f04336808304ba093c16d84c3016e05b43938e68816f09543c480b680b30444bc89221243e54f406a8153090610043bf80af10210136088800514f21c9415a8059257e487c3b5804d10a60332071d115026102c607382de812315cc3e185990b2a02c40718d1301221dfc34a80051c825e7444c40e3816204442cc87c300a6038c354877f2f3a1daa071c62f0c5a189c88a86f30572602c62e82a30dfe0a6c2ac8275001a0b2413b872d00fd02c6058859510fe16643e19630816318bc0e587c30b32165443f86af0522189c316855928761aa42b980e318ba1bfc17982f10266112c2288423084202c48558219213e1b52058c1390e6202c2071d115000a165443f862d04ea18bcc0587c30b321abc313855905361aa414e80e302920b240ca82f3123e06ec46a823512ba19ac31a88471df9038e02182f301c50a46016839d05260a44a42954481930b9c0e591fc810b020404280c923f90b7e00682df00fd0c3601e82788617567c47b9043184e01fa183c2d303b5055e0ab821084af095c0ac42838e3e01520eec1dd023906460ca8637032100c61418030860b00f4b0e42df85161b0a12ad32104a9096604282da838f075420b81da8187030c12c81c728350a9e153803d18ba0b0a16ec73b0f2a1b0c9e293c0855b045406382db09d20b5c52742a7853209ac2268299007a4994113800502ce4bac38b8415025a1e648b5836f2b110a6601e8014852f25bc86682d907e6169a13bc29b278d08ee8ae81cc83f71cbc10f962b045100f615992d500fe016c11d81fb254e00f2118c405080608c49a6423b8c9208ea129c4c3011d08ee54a9841033e1acc14587410ab20a6c4fd85fb20450816108822b04421cbc2d1408f84220a5c114403db082065402a8019098600349bd868b0e5a15ac465803d049a023c1a8803483f707ec98f42018dee1d6a0b8c2b30e1e1a2c0068711097e1a240e781fb02e20b6c3c08277042e5e74100872706720ab410286ae8403073c3c0840508020d940c780152a260b5c3a383b482e305c425f82b30e2105c60e781fb05bd04de2b3858a81ef10540f4874b18ba003c1518635000a03dc31d864f026e1c5c8268274826f07a43a595a118ba18d400782a301ee0ecc62e81e90e96567c00782a324390496261807e81ef095412982a70f12435a052c4bf259d01f67718edd09423bb2000c0f718ba01f4052827100020a6207bc0a500fa03dcaa4874b18ba0de43ca899f08a211340b88b5906de10543e686f7224103de62e807d014a0a649f393ff082a4ae400280a305621c84151959f0f3201cc9e04093841e552c04940a5824a5ef454a862b04d608ec34180f70e864bac05285050bc60d8c022951d000a0b7409b40a5800a0494bde862b04d608ec34180f7152a4bac28280a5003a5fdc022820126b204dcaa487031c650bee2a682228477003c0f4c03f026101f607a807d03d104a6094822280fb049407a807d026104a609481f280fb4f6411d97d900fa0c1a123c2470952129c6f142479bb612cc7bf41818396032a0abd41d0339037eafd8ea70ac101a608a81cb0b39017e034841505a6076c02d82a3013e221406f805f0f8220940f6812527b2) (q (ReplayFast.packedGroup 6 0x568403f82a707420c343c4872f01060dd41ef8229046601d4ac293c10606073cb82408380fe1cbc01e800724ca087c01a93412b0a4f0447081cf278a05c203cc72f00fd013602682a70816499462e807903a901360cc81db00620e441d890b1009a073a03cc30b044501de003816f0069018e097813680c3026c8c1405fa16a254c02dc48b0dee12d202bc29b0dee4f1a025d2b903d1010e002803d03d6012c03f80430606015a021c03d01321e64127805b11c224cc3e586390572010a02dc0b5033d015e29580308087010c0c9931e808700c4021877f00ae046cad285d680af1dfc057803d070214acc0483f901e6113a021d09700b6015c021405983d602742a8820a808701fc01e800d0d161e5402186f70e4e003403f87190e5e1e24464875b06de0cf418182df082215440f540578e4e37da021c8f311e2239482182c6806300c4020d2d500b500c601880050742010c0204031807a09a43c483a100fe014c01888d7123a0e5c02b892f11965a440064031808600f412f805b0f12235c497807f0082002c01881cb263d010e01e825f00b6014c15f8043025e1dfc66e846d2679014e38c807e808701fc01e825f00b61e2446b891d125e232cb48819e808359d40cc4007800e010400a8ba3026101060038015060a1f0c0208043009b013462e830c809b0c143c3807f0e4a0acc46b891d125e232c026800503f501362b48787139606fc261808b278a4be2021c043001631740e9404380160e841268007060a0a9c2078789002a1f0c020807f0e4a0acc48f89050646230c3f080430bca099448486810a8618d4663872f177a087a020c18f0512073c03b402980fe247c411800d05be0b7418e8c58800f001401480070152002c01483a1000e0a8c15f817b1146014c0d5804d03560e8405187210f1224143f089231156433c02082a12c0901060d883750e420102029c7210f120e8415189050fc22474821817b1146208c49190cf00160e341ef83e1048a09f40cc83ad0542013439280411bee0dc418f800d03da57a405e802a809b0e840b1805480831c946fb800d0e660802003c041000e01fc397804c808304b4020400780fe00a40058001000e0e8405182a505461cbc3c48e510f3223cc39093c1082a15440ec404d80521e241d082a31ca224bc38c891d11960164029804d001901663b8838b0eda0b1a026c0290f120e841518923219e002c1d68059009a00a202cc2a107420a8c3c48097035637dc449814b0e4a11b409189850455014e38c80290f120e841518923219e24744658e51125e23cc3618053075a0c5c10040538f2a1a2c1c582c6808301fc38c802907420a8c3c4800b03c606841528053001a1a2c0028167071a1e74109891f12461b0c9fb82dd23764f0446d88e11046433c2b681bf043a106c1de937b075a0dcc29086cb050a0384020806080a7002c01482a5034201fc38c804d87420a8c0aa402998ba0134014800b013e0a8c442959f123e2354029811d047e010c22f81d50f3201640fc866680b32214acf89050fc2247482182350cca1ffc4428d990f99014e442800b2b3e0a8c49188ab0052074c00093d103260a241b18130809b00a404f82a3110a002cacf891f123a208c821804d0002017c0f38635037e5a3c056807e809b0a8c08e88850016567caf840298016567c183400ba22a002c9ec949f0ab20a6c01480e30bc202ec78b87c30396120c23d80530d56013403f82e313de406c3b584c304b9014e029800b01c63c5c23d80bb039617848748029222a4f64a4f829b0ab215cc02c82b9280e3a44031807909e6118203cd1150016527c9ec8559053600a40718f170176072c23d805921d2014c15c94071d22018c79f8c5d054636240c485a5203601fc0848275098a130c0f98211044e062c99b8371011204f4876406382ee05ccaa28a6d1eb6077c12740598016038c78b90e9293e0ae4a03911504ea1c1c23d85e127b20a6c2ac8c5d14da0a8c1648173036e016403198170275018e00580e31e2e11b488a85e127b2527c14d808280b3002c07180bb03963c5c2f093d90ae60d5c11282e680a7002c07191150bc24f64a4f829b1ed5013600580e301761f0c2f080290d5627bc51d4029a22a002c01480bb026100a688a800b009a1a94014404d839618bc3e186f3222a002c9ec949f053615640cb8c5d009a0164031807900a63c5cc04807f05c6130c6fd8e87011a0ada03cc00b27b2527c88a81cb05360014047807e80a7018c379804d00b211b488a800b18ba4f64a4f829b0e3e014c08e87890822055c99b836f03c9014e88a800b18ba072c31793d9293e0a6c2ac805300b607943c4841103a1014e15182c900a5018e88a800b039618bc3e186f327b2527c14d81f300c611b4049807e80b3072c31787c3222a002c9ec949f05360014043805903e602640f5871f00c611b424180f309de60ec227889b082a09ea031c6af1bee1a2403f8f1300190166005949f0c5e445462e87c3032e072c9ec80591e2e010c6fb807f05c600340318101017204a2031c00b039644549ec949f0536156400282531dcd016688a800b18ba18bc3e1949f0ae6120ca0380f3307639a402d844f06061e2420883f909a602c2029c12504fd013688a8c5d0f8637dc006800b000a44549ec949f053618bc12f805880533c5c098400ba22a) (ReplayFast.packedGroup 6 0x156459880548047001c1bf87b50ef651dc011979d2a9200cc32a8c5d0bda086401d8e3314da4adc0898404809b113400bc0072a9251dc019865518ba17b407a800b213e25440b4849d00ae4724223981510a6031c026800b02d2605406382e90026005c007899680af001c32a85ed006603d4495954928ee0c846734023800e5524a3b80330caa17b407a8381133e008c9584055831a003c02b40538dca12cc25684a71c0d014680384a51c5100ce00380f50b5200ca026c05100a500ce00380f51fe6001c02a862f009a00343da87790b42195462e85ed01ea002c3ed80330752004c0078b3100af3fe481284b11c4d0156003800d01ea033c2ac405380a6383c71384a11c35014e02984af09523fc2029cff9094a4012026c62f009a1f12028c013001d0136003862f0caa17b435094770b2e31743da90df0ef60cfca828051207a0ffc1b4985b02ca0132028c0070caa1a842f6833f2a0a1a9c17e404d840e0144272404baa92001a021cb4f0c7a01b2007c643001d01063bb9712807b3cdc2548f3e80633f042548fbc80571bf4003401f8caa001a007c639168100363818007801e00c462e800f007a003410f81750e42001c0ed878904f2007c128828e803f003c003800b006a0b34116400d80fe00f4007827902ea00340ac8007001600d426e958500a50036007872303b61e24003800b006a090c0eb821311420104116801f0a9a0014147802b042a17ac006846d041213a2020c723010900f601e854d001e012c02a403d8096003c02a8041001e00f402140418082003c1624043801e0b0c1ba804b000e010c08a81cb0082043c007804d1af235dc4b48e6e809b01e42ad40418086015c0e4804b000e003c02c804d029e001c0e580d1040e5974020404d8086001c0e5800f00b21f1402b81c9009a002c0f7806901a21a8490685f904c2010406c838906010106003800b1536197c0204059800e012c00782ca80af010c02580070396045400780c704760b6a029c007022a072c0078305053206f40e780c3029a0ab416b867505b6506cbff8297018a08c2026c00f000e010c08a804d08f60732026c0070086072c08a804b001e002c026806900a6070c08b82db0a6e4abc0ff968705960252029c0070086072c08a8a6d01020962026c007001e053a025c00700860454007800b08fa012c05580f1051d012e0038043022a4c4c53c847d0e4a003c14782b50272051c53682d900b9010e021800f0289010e0218007001601343c4822f0096088a026c00f04f2001c0058079009a3bfc117404d801e09e403c8007001624741ef90432a9e0132025d58500fd010e00782c3001e09e402587e1000e014c02182a10e8a0034400807e80a7014c003404b800e012c029c6f30dee30ac006404b920a1e24003800b045e003c1478e0504a200340ca819103f2122c39f890280870dd400388490fc20cac81f80870a86054201ec08d0585003e0038043001d00ce08a81cb001607bc13380c705b600a40e2400f801e0064019400f80c6014c14c805704ea00f4151891f114601fc003800b000a568413a80070016012c3978059237618d4139800f00820234052406380ae0a6a029c057007a014a02bc0071c0a00ca029c78903ba1ffc003800b045e082c08e404b800e002c11096d7042100ce098803301ce012c1458741000e003414c803d03fa00141cc82a300ad00ce025828b000e002c0068795053201fc345847d14f20ad439280a12ebe0ae415e8139006605ac02e82d9097e09cca11404b800e010e00581e9008602cc0034043800a04d2020c115030100f600390e70261003e007819c80530354880400f8c7a0412003c00f18ba00a401e8053000e08bc3cb80410546499414c81e927ce4ffc3ff836f082a0bec3a84041807a31740078007045e074c0298041000205ba020c00f045e1e5cacf8053023a235c31e892f0ffe1f2a003c00700530104007c0290822003c0258042805300f4007878900a601ca007c029001e1e241d080530546001c99680748053103c025800f0f12014c46b892f00fe02240148da703d500a60448315000e01dc150817b115e103c3c4805311ae24bc041812f00c611b4449802881130c5400380770542003c0bd840f0f12014c46b892f010601fc451804b013a04bc01488931bee11b439281630409020e0258123010608f203bc315000e103c025878900a601dc091823d010b235c49780839b4e01fa03bc00f062a001c03b809d0ace012c0f5840f0f12014c0bd88d701f222e449787970c7a0dec0724077881e1e24097817b0dea22bc8679604809700f402580050742003c151803d0002020c003807681070e8400782a3007a014c04181ab0406052a041c007007a07a413880530742003c1518789120a2284041800102de092c9ff8731084203dc21182f502c60882041c3a1001e0a8c01e800100a6025c003816f013901de02981a102de0412039c90511c201ca03ac00f074206841589127020901ce09f807e801f01d401e829903d24f9c00786e300fe0dbc03985430f12014c3ae8e5111e501d620782a6807b046403a8c5d007a097c13e8053006201da03ac03d18ba0b1462e811900fe01e401e878700620a74728892f2c560b4c01e8031053a001c029812f02de01360028232807b001402683a100a60934932803d000e))) (q (q (ReplayFast.packedGroup 6 0x1bdc3a090288033001c01990fb000e00640198c5d00821d2c08e4041800a0b041244019800e55240038019000a00cc02085ef0e06010c666816119a5010e2d2848b0e661bdc36d4041800e1c0c0038019007210243c38033000a4c1c81086f7199a30343a6820a803300e4204800500761e1c01f806d00322f9c2ad872f198100fe37b8045198100ee00390fb0065005600280148073001c000803b0066012c00f85e7006a17b40cc85670002001401c828d193d00ee00380010066012c00f85e7006a17b40cc856718ba21b42f78005023a3274681838d0dee010c6824039809a18f447c4033800e000462e832300221e24381807b00962c940198fb500021c645934033800e000462e8703064601ec008804b164a1ccc1d3840f00660ae457140338e823e9200ec7b5000d002e0058005001e048c00e80010c7a06642398c5d187d0076000812303320904206878907be59ec38c8cb6802b32d41ef80c0801f001c3a5800118ba00140fa81988017002c1688001000e31740cc90fb0e0601ea005c001000e06641ef83e518ba31ac87d80108003001c0058023023e001c0cd80230016000401f81228003001c32a801d035a069c87d80050046012c00a800f0f12317401c8703033600cc03682cf0dee1ccc01d8001183e32f47518721077e4f0201dc00721f6012c019806d0dee005462e819b059e007411a800f0f1215449b388830e42308a019c00722461ddc0cd8703003a08d4025800f00661544024803b02c2103c61a4033800e159c0cd87030caa00740d690fb0046012c00a800f0f1210bc00083190b120d34455871700aa049c019403b801e1e2431e967b0cd21c5c467842b0d5100ce37b848b1dc900760038033009e11b400e899f21f6012c2a880390e0600ec02089b708a211341b784150ea22854399806c809f001c00e899f007f43ec2a8800b18ba00545af804b001e1e2401f804e8067001c005899f18ba00540198b5f003a43ec025800f0f121544028804f80da013c6084051803a00cc4cf803f8aa2002c62e801516be012c007878900925b5c3908c168067001c00e899f21f600cc0258015001e1e2462e8551007e01b41678b63009f1bdc3908d44807f012c00a800f216a017c457817b16d100ce003801d0066267c87d8005001e1e244b28535115222ac1c688cf0aa21bd4333863d17cd00ce0038703000e0a8400787b50eee0e9c1d582950d55007600390fb000a002c011804b002a003c217800102460c6438191230f1600fc02780510b1a229c459801d0366057c02b8535054200ca02bc0050046012c0078773071a32f44b685ae803b001c000800b0046048c87d8703007e013c028858d114e22cc00291230ef65e743c58015085e0c640c4804b001e3174440801d093638cc12382a101fe03b429a81070ee60e3465e896d233e16ba028c04b002a3174005846d095a12bc0298b9b1b6d00fe00387030046002c09190fb000a012c00a8c5d007e015c440801d093638cc150805908da11c401d85591a521bdc0284059800e005421780230632002c091800121f60014025800f0b1a14d4456838d112232f402d8ccc80af06cc0038005133e1ed43bd90fb26b210040538450807f001c32a81af000e1c0c035899f007e008c0058123000216342368040807f0054217802306320004025800f0f1222b4455889100aa1bdc77784bd007e156202ac6f5185d013e003800b004600540078789085e013cc1187b50eee0104236855102460c642c68411115601549dd86aa80ab1c5c4914041a7760102027c5510001013645990430c7a0182000c001002a003c005842f024604bc18c401d98ba002c00e802d02b5011638c82f880871e74396868b091623fa00ac007002a09ac0058263023d00e63ca879700d90056228801524ca013c756800718ba002c3a5834a802b11441c0800724ca114432a8039008a03ec3e8928d0029010600386c50f6900e6003800b2a921c0cbf480339c66005e1c28066801f001c019800f18ba002c00b874b023a55242a8803918d6317c03680410f0e1bdc38f819b02160df47f08b768073001c62e80170e9604742a8803918ba058408e40418066003c62e800b18d611c462f40338096003c62e800b006631ac638804900460472019c033007f11b401dc00722461c0c020403398ba008c08e920b004218e42a881f6804700fc003401798ba034a007c00718ba004c095400b801600cc007801708fa501a00bc00700161954007859300661f1462483370611002e0038655001e164c98f8007001e03d45788007001619540079549006631742f680f5000a11f401180170e3e004c0088aef15921e247da400b800a3174009800f08fa001c0058703000e003c32a920d0bda00cc07a892b2a921ed4673877b088e6054200400b800e19542f68c5d00221e240198ac90016003caa495f50b2e11b407a8b3100760134021848b16822614596404380862d3c5178b32809b3b7c74181e11ef100ee5688adb15aa0cd456c4017802e2b92011c54d1662005e5f183e117a1003e0038703002e114400380170f6a1de4aa480330caa31742f680f500160e1c011883d249e069417789250502034400983a90ab22cc4007807d1f0a3a3c9f68fa08047001c00b87b50ef251dc32a85ed01ea002c026905b00460344a7f8e970752) (ReplayFast.packedGroup 5 0x6c01680d500c5000e000801f0352317400180430022214c831801b000d002615c80088017126c24e802f01ae061a004c04b001a3b12001c1a927350006025800b057200d40068023008a000c009800105d600240074013803e00642d28c5d2d36049c24d8463001e1c5c3e1872500260d540fc8ba10ade0d3401f4001808a000c038801f00160af484082e505de0abc01a85a5001a008c004800f0ab2214c00097990ac220340bc88412126005432189971f963db401240158042085c0654009803e011400181af00160af484082e505de008c0c48035001a317401c848b0dee03bc79b8fdf1f7a3dfc77283c10692083408480090a8a03aa001c01f008a00640c4800b055e0ae401a800d0046317400a8049001e014c353803909161e6c02884b301d200f400182e119ce00c402e805900be53940da400381d2008c00582b9006a16940068c5d068a00a4808821b0a3a18f40ae811d009e048c001810d02820f7c02d4051806a122c00686f71c39012600582b9001a008c024404580160ae40068023008a01ac024c2eb00a9005600582b9006a169400682d5093a005417f40458046002c62e912f01fa0042005c00d00161aac3bb801c807f048c02480688017003402580350046007c62e87170f861c9c392801d00ae15643bb800f0d5a07e42368789007e006400b891f1c6622bc0d7806f1d3a42d40058ba0807f008c3928044806b003401f8051006901560198ce6808b31742ac8010807f012c00f803f00da011462e800d00f50146020801c807f003400f8c5d007e011403d403f80a2015400680230e661bdc2a8800f05d600040bc8d8d1fd6105c01f405580463174033811c80a3008c62e8409081a01840288b7730820152035cc5d002300440074033820600ca02ac5590aa2003a01cc1f900720f7c2a88ccc8073154401c4013a11e4d540654011802600442a88054800f061c003817e80d3002c5d5406787be32f200bc00d055e005a000c00101bd018e000812080c3000468e405f8002575a02ec00106c1016e0008bfe80b30004723405780022f72003d0fb000d0156000823680a30004b9a404f80023f4a026c0012a11011e2f78006808b179c00340438bc6001a020c7a3000d00ee3d08006807300046814035800200d2019c001071100960008c9e803317b4003401580022732007cc5d0072006400a83df0066105c01d8025001e0472012c65918d500560038019007200140198041002a009486f40418072001400c8c5d006630fc20480470dee220c65b4033800e1c0c00389c7006500660038033007200641ef8c5d082e012c87d874b0e06047432c806d0e66)) (q (ReplayFast.packedGroup 2 0x7c003804b001600440d381a3008e000c62e800f006e00e417f82fd00260ae402c401380164d6402f82b900ba01940da84a9096610e40a18ee480230004008836900990046008802b002200ec00e40118002001c9ac903d0022061c013801b005e0bda008c01f0032035400b82e0800f00040c1802f030a) (ReplayFast.packedGroup 1 0xa0004020800d003900060068011003e001c023800300020bac2ac872505fe002401940018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44632 : (runProg 6 (evenMask 217) (s44632,get4 s44632 0) p44632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h56 h63 h64 h84 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s44632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7821,(R u1 Z4 1)⟩,⟨(R Z701 u94 94),(R Z4299 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5245,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2313,Z6824,Z2313,Z2313⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3644,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z811,Z4595,Z811,Z811⟩,⟨(R u114 Z1757 114),Z5390,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2503 u128 128),Z7003,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4792,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1963,Z5630,Z1963,Z1963⟩,⟨(R u84 Z2701 84),Z7195,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,⟨(R u84 Z1219 84),Z4950,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6653,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7473,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7844 u44 44),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z4355 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2380 126),Z6869,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z294,Z3675,Z294,Z294⟩,⟨Z864,Z4644,Z864,Z864⟩,⟨(R u36 Z1819 36),(R Z5439 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u114 Z2598 114),(R Z7049 u44 44),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1090,Z4830,Z1090,Z1090⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7262,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z574,(R Z4107 u117 117),Z574,Z574⟩,⟨Z1288,Z5005,Z1288,Z1288⟩,⟨(R Z2187 u122 122),Z6729,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3046 121),Z7558,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,Z4461,Z774,Z774⟩,⟨Z1620,Z5318,Z1620,Z1620⟩,⟨(R u63 Z2411 63),Z6889,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3738,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u114 Z908 114),(R Z4713 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1874,(R Z5477 u117 117),Z1874,Z1874⟩,⟨Z2634,Z7094,Z2634,Z2634⟩⟩,⟨⟨Z477,Z3976,Z477,Z477⟩,⟨(R Z1127 u94 94),Z4869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2024,Z5766,Z2024,Z2024⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7286,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z620 u29 29),Z4219,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u28 Z1349 28),Z5037,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2225,Z6755,Z2225,Z2225⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7625,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z795,(R Z4539 u117 117),Z795,Z795⟩,⟨(R u65 Z1698 65),Z5365,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6916,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z969,Z4769,Z969,Z969⟩,⟨Z1928,(R Z5604 u117 117),Z1928,Z1928⟩,⟨Z2657,(R Z7154 u44 44),Z2657,Z2657⟩⟩,⟨⟨Z499,Z4018,Z499,Z499⟩,⟨(R u71 Z1165 71),Z4927,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5812 u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7404,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z663,Z4264,Z663,Z663⟩,⟨(R u28 Z1397 28),Z5209,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z6790,Z2272,Z2272⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7826,(R u1 Z12 1)⟩,⟨Z705,Z4308,Z705,Z705⟩,⟨(R u62 Z1513 62),Z5261,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6857,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z261,Z3651,Z261,Z261⟩,⟨(R u1 Z825 1),(R Z4607 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1771 36),Z5398,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2507,(R Z7023 u44 44),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,Z4800,Z1046,Z1046⟩,⟨Z1969,(R Z5643 u117 117),Z1969,Z1969⟩,⟨Z2731,Z7200,Z2731,Z2731⟩⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,⟨(R Z1232 u120 120),Z4958,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6681,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7482,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7848,(R u65 Z29 65)⟩,⟨(R u71 Z745 71),Z4364,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),Z5287,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2388 126),Z6876,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z298,Z3708,Z298,Z298⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4658 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1825 36),Z5457,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7061,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z452,Z3879,Z452,Z452⟩,⟨Z1101,Z4836,Z1101,Z1101⟩,⟨(R u7 Z1996 7),Z5733,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z7266,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z581,Z4189,Z581,Z581⟩,⟨(R u28 Z1300 28),Z5014,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z6733,Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z7566,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z779,Z4514,Z779,Z779⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5323 u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2423,Z6894,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z324 71),Z3756,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z938 u20 20),Z4734,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z5484 u117 117),Z1894,Z1894⟩,⟨Z2638,Z7112,Z2638,Z2638⟩⟩,⟨⟨Z482,Z3987,Z482,Z482⟩,⟨(R u7 Z1135 7),Z4878,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2038 56),(R Z5779 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7292,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4226,Z629,Z629⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨Z2232,Z6759,Z2232,Z2232⟩,⟨(R u63 Z3231 63),Z7630,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3583,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z799,Z4555,Z799,Z799⟩,⟨(R u65 Z1704 65),Z5371,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6926,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3806,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1002 84),Z4775,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1946 u46 46),Z5610,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2661,(R Z7159 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z515,Z4030,Z515,Z515⟩,⟨(R u71 Z1172 71),Z4932,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5828 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z7437,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4275,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1404 28),Z5214,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2280,Z6799,Z2280,Z2280⟩,⟨Z3353,Z7781,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7830,(R u1 Z16 1)⟩,⟨(R u7 Z714 7),Z4330,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1519 62),Z5268,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2332,Z6861,Z2332,Z2332⟩⟩,⟨⟨Z269,Z3656,Z269,Z269⟩,⟨(R u65 Z843 65),Z4623,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z5410,Z1802,Z1802⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7029,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1060 93),Z4805,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1974,Z5712,Z1974,Z1974⟩,⟨(R Z2743 u61 61),Z7218,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z551,Z4087,Z551,Z551⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4964,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2171,Z6714,Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z7494,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),Z4435,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u28 Z1607 28),(R Z5294 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u126 Z2394 126),(R Z6880 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3715,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u114 Z897 114),Z4666,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1834 36),Z5465,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7074,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨Z1106,Z4852,Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z5745,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2828 56),Z7273,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z590,Z4195,Z590,Z590⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5022,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2214 u44 44),Z6741,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7604,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z783,Z4523,Z783,Z783⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5343,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2434,Z6898,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z328 71),Z3760,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z943,Z4740,Z943,Z943⟩,⟨Z1908,Z5492,Z1908,Z1908⟩,⟨Z2645,Z7122,Z2645,Z2645⟩⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,⟨(R u7 Z1143 7),(R Z4885 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 (R u36 Z2047 36) 56),Z5791,(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R u56 Z2885 56),Z7302,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u93 Z641 93),Z4246,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1387,Z5197,Z1387,Z1387⟩,⟨Z2236,Z6763,Z2236,Z2236⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7671,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3609,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z803,Z4571,Z803,Z803⟩,⟨(R u36 Z1723 36),Z5377,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2481,Z6938,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z361 71),Z3826,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1009 84),(R Z4780 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,Z5617,Z1951,Z1951⟩,⟨Z2665,Z7166,Z2665,Z2665⟩⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,⟨(R u56 Z1186 56),Z4939,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2102 57),Z5845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z7458,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z680,Z4283,Z680,Z680⟩,⟨(R u28 Z1413 28),Z5220,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2289 u100 100),Z6810,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3373,Z7800,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,Z7834,(R u65 Z20 65)⟩,⟨(R u7 Z722 7),Z4342,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1562 63),(R Z5273 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2345 u125 125),(R Z6865 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨(R u65 Z853 65),(R Z4635 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),Z5434,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2548 121),Z7041,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1078,Z4811,Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z5718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7224,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u28 Z558 28),Z4095,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),Z4984,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6723,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7548 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z768,Z4443,Z768,Z768⟩,⟨(R u28 Z1612 28),(R Z5308 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u63 Z2404 63),Z6885,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3722,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4701,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5471,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2623,Z7081,Z2623,Z2623⟩⟩,⟨⟨Z470,Z3911,Z470,Z470⟩,⟨Z1121,Z4860,Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7278,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z596 u92 92),Z4211,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1341,Z5029,Z1341,Z1341⟩,⟨Z2221,Z6748,Z2221,Z2221⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7614 u44 44),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z87,Z3563,Z87,Z87⟩,⟨Z788,Z4528,Z788,Z788⟩,⟨(R u65 Z1689 65),(R Z5348 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z6910,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3764,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z948 84),Z4744,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u117 117),Z5598,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩⟩,⟨⟨Z490,Z4010,Z490,Z490⟩,⟨(R u7 Z1149 7),Z4921,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5798 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7381,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z653,Z4255,Z653,Z653⟩,⟨(R Z1391 u92 92),Z5201,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z6785,Z2240,Z2240⟩,⟨Z3321,Z7702,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3615,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z807,Z4584,Z807,Z807⟩,⟨(R u114 Z1744 114),Z5383,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2491,Z6957,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z365 71),Z3830,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4788,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1959,Z5623,Z1959,Z1959⟩,⟨(R u36 Z2674 36),Z7172,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,⟨(R Z1203 u20 20),Z4944,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6081,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z7469,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z687,Z4294,Z687,Z687⟩,⟨(R u93 Z1484 93),Z5239,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u100 100),Z6816,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R Z7823 u44 44),(R u1 Z5 1)⟩,⟨(R Z702 u94 94),(R Z4300 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5258,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6827,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3645,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z814 1),Z4601,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1758 114),Z5392,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2504 u128 128),Z7017,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1023,Z4794,Z1023,Z1023⟩,⟨Z1965,Z5633,Z1965,Z1965⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7197,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z543,Z4063,Z543,Z543⟩,⟨(R u84 Z1220 84),Z4953,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6669,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7479 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7845 u44 44),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),Z4361,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1582 93),(R Z5281 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2382 126),Z6872,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z295,Z3677,Z295,Z295⟩,⟨Z869,Z4653,Z869,Z869⟩,⟨(R u36 Z1821 36),Z5441,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2599 114),Z7051,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨Z1098,Z4831,Z1098,Z1098⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),Z7263,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,⟨(R u28 Z1290 28),(R Z5008 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2188 u122 122),Z6730,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3047 121),Z7559,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,Z4462,Z776,Z776⟩,⟨(R u28 Z1623 28),Z5319,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2413 63),Z6890,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3739,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u114 Z909 114),(R Z4714 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨Z2635,Z7102,Z2635,Z2635⟩⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,⟨(R Z1128 u94 94),Z4871,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7287 u44 44),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z621,Z4222,Z621,Z621⟩,⟨Z1358,(R Z5038 u117 117),Z1358,Z1358⟩,⟨Z2226,Z6756,Z2226,Z2226⟩,⟨(R u126 Z3207 126),Z7626,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z796,Z4546,Z796,Z796⟩,⟨(R u65 Z1700 65),Z5366,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6920,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z338 7),Z3801,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z997 84),Z4771,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨Z2658,Z7155,Z2658,Z2658⟩⟩,⟨⟨Z500,Z4019,Z500,Z500⟩,⟨(R u71 Z1167 71),Z4928,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5818,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z2933 57),Z7406,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z664,Z4271,Z664,Z664⟩,⟨(R u28 Z1398 28),Z5211,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z6791,Z2274,Z2274⟩,⟨Z3337,(R Z7728 u44 44),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R Z7827 u44 44),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),Z4318,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1515 62),Z5263,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2321 u61 61),Z6858,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z263,Z3652,Z263,Z263⟩,⟨(R u1 Z827 1),Z4614,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1773 36),(R Z5399 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1049 u29 29),Z4802,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1971,Z5645,Z1971,Z1971⟩,⟨Z2735,Z7201,Z2735,Z2735⟩⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,⟨Z1235,Z4959,Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z6685,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3018,(R Z7483 u44 44),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7850 u44 44),(R u65 Z30 65)⟩,⟨(R u71 Z746 71),Z4427,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),(R Z5288 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2390 126),Z6877,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3710,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z4659 u117 117),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u36 Z1828 36),(R Z5460 u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7063,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z453,Z3880,Z453,Z453⟩,⟨Z1102,Z4849,Z1102,Z1102⟩,⟨(R u7 Z1997 7),(R Z5734 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7267,Z2825,Z2825⟩⟩,⟨⟨Z583,Z4191,Z583,Z583⟩,⟨(R u28 Z1302 28),Z5016,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2210 u44 44),Z6735,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3060 121),Z7598,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z780,Z4515,Z780,Z780⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5325,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2428,Z6895,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z325 71),Z3757,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z940 u20 20),Z4735,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨Z2639,Z7113,Z2639,Z2639⟩⟩,⟨⟨Z483,Z3988,Z483,Z483⟩,⟨(R u7 Z1137 7),(R Z4879 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2041 36),Z5781,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7295,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u93 Z631 93),Z4228,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1384,(R Z5052 u117 117),Z1384,Z1384⟩,⟨Z2233,(R Z6760 u44 44),Z2233,Z2233⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7631,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3585,Z141,Z141⟩,⟨Z800,Z4559,Z800,Z800⟩,⟨Z1706,Z5373,Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z6927,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3808,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1003 84),Z4776,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1948 u46 46),Z5612,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2662,(R Z7163 u44 44),Z2662,Z2662⟩⟩,⟨⟨Z517,Z4031,Z517,Z517⟩,⟨(R u71 Z1174 71),(R Z4933 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),Z5830,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),(R Z7440 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4278,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1406 28),Z5215,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2281,Z6801,Z2281,Z2281⟩,⟨Z3355,Z7796,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z7831,(R u1 Z17 1)⟩,⟨(R u7 Z716 7),Z4334,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),Z5269,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6862,Z2336,Z2336⟩⟩,⟨⟨Z287,Z3658,Z287,Z287⟩,⟨(R u65 Z845 65),Z4624,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5413 u117 117),Z1805,Z1805⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7031 u44 44),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1072 u117 117),Z4806,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z5713 u117 117),Z1975,Z1975⟩,⟨(R Z2744 u61 61),Z7220,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u28 Z552 28),Z4091,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),Z4980,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6715,Z2173,Z2173⟩,⟨(R u57 Z3022 57),Z7496,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z754,Z4439,Z754,Z754⟩,⟨Z1608,Z5296,Z1608,Z1608⟩,⟨Z2396,Z6881,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z309 7),Z3716,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u114 Z899 114),Z4667,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1837 36),Z5466,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2613,Z7075,Z2613,Z2613⟩⟩,⟨⟨Z461,Z3884,Z461,Z461⟩,⟨Z1112,Z4854,Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z5748 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7274 u44 44),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R Z593 u92 92),Z4196,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5024,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2217,Z6743,Z2217,Z2217⟩,⟨Z3105,Z7605,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z784,Z4524,Z784,Z784⟩,⟨Z1659,Z5344,Z1659,Z1659⟩,⟨Z2438,Z6899,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3761,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z944 84),Z4741,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1919,(R Z5499 u117 117),Z1919,Z1919⟩,⟨Z2646,Z7123,Z2646,Z2646⟩⟩,⟨⟨Z487,Z3998,Z487,Z487⟩,⟨(R u7 Z1145 7),Z4887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u36 Z2049 36) 56),(R Z5792 u117 117),(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R u56 Z2888 56),Z7306,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u93 Z644 93),Z4247,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1388 u92 92),Z5198,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z6764,Z2237,Z2237⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3610,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z804,(R Z4575 u117 117),Z804,Z804⟩,⟨(R u36 Z1725 36),(R Z5378 u117 117),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2485,Z6939,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z362 71),Z3827,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1012 84),Z4782,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1955,Z5618,Z1955,Z1955⟩,⟨Z2666,(R Z7167 u44 44),Z2666,Z2666⟩⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,⟨(R u56 Z1191 56),Z4941,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2112 121),(R Z5848 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z7461,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z682,Z4284,Z682,Z682⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5236,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2290 u100 100),Z6811,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3376,Z7801,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7835,(R u65 Z21 65)⟩,⟨(R u7 Z723 7),Z4343,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1571 63),Z5275,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2346 u125 125),Z6866,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z291,Z3671,Z291,Z291⟩,⟨(R u65 Z854 65),(R Z4636 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u100 100),Z5435,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u114 Z2589 114),Z7045,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,Z4827,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5720,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z7225,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4096,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),Z4986,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u122 122),Z6725,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3032 57),Z7550,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z769,Z4450,Z769,Z769⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨Z2406,Z6886,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z316 7),Z3733,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4702,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5473,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2625,Z7087,Z2625,Z2625⟩⟩,⟨⟨Z472,Z3955,Z472,Z472⟩,⟨(R Z1123 u94 94),Z4863,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z5761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2836 63),(R Z7283 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4212,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1342 28),Z5031,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2222,Z6749,Z2222,Z2222⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7615,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z790,Z4534,Z790,Z790⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6911,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3784,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z950 84),Z4746,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u117 117),Z5599,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2652,Z7147,Z2652,Z2652⟩⟩,⟨⟨Z491,Z4011,Z491,Z491⟩,⟨(R u71 Z1158 71),Z4922,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z5800,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7390,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z654,Z4256,Z654,Z654⟩,⟨(R Z1392 u92 92),Z5203,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z6786,Z2241,Z2241⟩,⟨Z3322,Z7704,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3619,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z808,Z4590,Z808,Z808⟩,⟨(R u114 Z1746 114),Z5385,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2493,Z6976,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z366 71),Z3831,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1019 84),Z4789,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1960,Z5625,Z1960,Z1960⟩,⟨(R u56 (R u36 Z2683 36) 56),Z7181,(R u56 (R u36 Z2683 36) 56),(R u56 (R u36 Z2683 36) 56)⟩⟩,⟨⟨Z535,Z4058,Z535,Z535⟩,⟨(R u84 Z1209 84),Z4945,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),Z6329,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),(R Z7470 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,Z4295,Z689,Z689⟩,⟨(R u93 Z1485 93),Z5240,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2294 u100 100),Z6817,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,Z7824,(R u1 Z6 1)⟩,⟨(R Z703 u94 94),Z4306,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5259,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6852 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3647,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z817 1),Z4602,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R Z5393 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2505 u128 128),Z7020,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z386,Z3839,Z386,Z386⟩,⟨Z1027,(R Z4795 u117 117),Z1027,Z1027⟩,⟨Z1966,(R Z5634 u117 117),Z1966,Z1966⟩,⟨Z2720,(R Z7198 u44 44),Z2720,Z2720⟩⟩,⟨⟨Z544,Z4070,Z544,Z544⟩,⟨Z1222,Z4956,Z1222,Z1222⟩,⟨Z2136,(R Z6673 u44 44),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7480,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7846,(R u65 Z27 65)⟩,⟨(R u71 Z740 71),Z4362,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5283,Z1584,Z1584⟩,⟨(R u126 Z2384 126),(R Z6874 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z296,Z3679,Z296,Z296⟩,⟨Z881,Z4654,Z881,Z881⟩,⟨(R u36 Z1822 36),Z5454,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u114 Z2602 114),Z7056,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨Z1099,Z4833,Z1099,Z1099⟩,⟨(R u7 Z1993 7),(R Z5728 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7264,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z577,Z4115,Z577,Z577⟩,⟨(R u28 Z1291 28),Z5010,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z7560,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z777,Z4463,Z777,Z777⟩,⟨(R Z1630 u64 64),Z5320,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2418 63),Z6892,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3741,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u114 Z910 114),(R Z4715 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1885,Z5481,Z1885,Z1885⟩,⟨Z2636,Z7106,Z2636,Z2636⟩⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,⟨Z1129,Z4874,Z1129,Z1129⟩,⟨(R u36 Z2035 36),(R Z5770 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7288 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z625 u29 29),Z4223,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1378,Z5040,Z1378,Z1378⟩,⟨Z2228,Z6757,Z2228,Z2228⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7627 u44 44),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3581,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z797,Z4547,Z797,Z797⟩,⟨(R u65 Z1701 65),Z5368,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6924,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z339 7),Z3803,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z999 84),Z4773,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,Z5608,Z1937,Z1937⟩,⟨Z2659,Z7156,Z2659,Z2659⟩⟩,⟨⟨Z503,Z4022,Z503,Z503⟩,⟨(R u71 Z1169 71),Z4929,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5819 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z7416,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z674 u46 46),Z4272,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 Z1400 28),Z5212,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2275,Z6792,Z2275,Z2275⟩,⟨Z3351,(R Z7729 u44 44),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,(R Z7828 u44 44),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4320,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1516 62),(R Z5264 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2323,(R Z6859 u44 44),Z2323,Z2323⟩⟩,⟨⟨Z267,Z3653,Z267,Z267⟩,⟨(R u1 Z830 1),Z4616,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨(R u57 Z2524 57),(R Z7027 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1051 93),Z4803,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1972,(R Z5648 u117 117),Z1972,Z1972⟩,⟨(R Z2740 u61 61),Z7208,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,⟨(R u57 Z1239 57),Z4961,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6709,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7484 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R Z7851 u44 44),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),Z4431,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),Z5290,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),(R Z6878 u44 44),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3712,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z891 84),(R Z4660 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1830 36),Z5462,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7070,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z456,Z3881,Z456,Z456⟩,⟨Z1103,Z4850,Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2826 56),(R Z7268 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z585,Z4192,Z585,Z585⟩,⟨Z1313,(R Z5017 u117 117),Z1313,Z1313⟩,⟨(R Z2212 u44 44),Z6736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3069 u127 127),Z7602,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z781,Z4519,Z781,Z781⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5341,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2429,Z6896,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z326 71),Z3758,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z941 u20 20),Z4736,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5489,Z1899,Z1899⟩,⟨Z2642,Z7115,Z2642,Z2642⟩⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,⟨(R u7 Z1139 7),Z4881,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 (R u36 Z2042 36) 56),(R Z5784 u117 117),(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,⟨(R u56 Z2879 56),Z7299,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z632,Z4235,Z632,Z632⟩,⟨Z1385,Z5193,Z1385,Z1385⟩,⟨Z2234,Z6761,Z2234,Z2234⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7641,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3586,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z801,Z4562,Z801,Z801⟩,⟨Z1712,Z5374,Z1712,Z1712⟩,⟨(R (R Z2479 u44 44) u64 64),Z6931,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3809,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1006 84),Z4777,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1949 u46 46),(R Z5613 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2663,Z7164,Z2663,Z2663⟩⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R Z5833 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),Z7441,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4279,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1407 28),Z5217,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2284,Z6804,Z2284,Z2284⟩,⟨Z3357,Z7798,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7832,(R u1 Z18 1)⟩,⟨(R u7 Z719 7),Z4338,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6863,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,⟨(R u65 Z849 65),Z4631,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5432,Z1808,Z1808⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7032 u44 44),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z4808,Z1076,Z1076⟩,⟨Z1976,Z5715,Z1976,Z1976⟩,⟨(R Z2745 u61 61),Z7222,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u28 Z554 28),Z4093,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z4982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z6716,Z2175,Z2175⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7510,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z758,Z4441,Z758,Z758⟩,⟨Z1609,(R Z5303 u117 117),Z1609,Z1609⟩,⟨Z2401,Z6883,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z312 7),Z3718,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z901 84),Z4668,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u36 Z1839 36) u44 44),Z5468,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2619,Z7077,Z2619,Z2619⟩⟩,⟨⟨Z462,Z3885,Z462,Z462⟩,⟨Z1114,(R Z4855 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z5753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2831 56),Z7275,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z594,Z4203,Z594,Z594⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5025 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2219,(R Z6744 u44 44),Z2219,Z2219⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7607,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z785,Z4526,Z785,Z785⟩,⟨(R u1 Z1663 1),Z5345,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6900,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z945 84),Z4742,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1920 u117 117),Z5501,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2647,(R Z7141 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z488,Z3999,Z488,Z488⟩,⟨(R u7 Z1146 7),Z4896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z5794,Z2058,Z2058⟩,⟨(R u56 Z2890 56),Z7337,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R Z1389 u92 92),Z5199,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z6774,Z2238,Z2238⟩,⟨Z3318,(R Z7683 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z194,Z3611,Z194,Z194⟩,⟨Z805,Z4582,Z805,Z805⟩,⟨(R u36 Z1727 36),Z5380,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2487,Z6941,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z363 71),Z3828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1015 84),Z4784,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1956,Z5620,Z1956,Z1956⟩,⟨(R u56 Z2671 56),(R Z7168 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z525,Z4044,Z525,Z525⟩,⟨(R u56 Z1197 56),Z4942,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2115 121),(R Z5864 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7463,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z683,Z4286,Z683,Z683⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5237,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2291,Z6813,Z2291,Z2291⟩,⟨Z3382,Z7806,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7836,(R u65 Z22 65)⟩,⟨(R u7 Z725 7),Z4350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u29 29),Z5277,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2347 u125 125),Z6867,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z292,Z3672,Z292,Z292⟩,⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u100 100),Z5436,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u114 Z2590 114),Z7046,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,Z4828,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5721 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),Z7258,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u28 Z563 28),Z4102,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4987 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2185 u122 122),Z6726,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3033 57),Z7551,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z770,Z4451,Z770,Z770⟩,⟨(R u28 Z1617 28),Z5316,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u63 Z2407 63),Z6887,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3735,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4703,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5474,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2629,Z7089,Z2629,Z2629⟩⟩,⟨⟨Z473,Z3974,Z473,Z473⟩,⟨(R Z1124 u94 94),Z4866,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z5763,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2842 63),Z7284,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z598 u92 92),Z4214,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1346 28),(R Z5032 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2223,Z6750,Z2223,Z2223⟩,⟨(R u62 Z3190 62),Z7616,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z791,Z4535,Z791,Z791⟩,⟨(R u65 Z1694 65),Z5363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6912,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨(R u84 Z952 84),Z4749,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z5600,Z1924,Z1924⟩,⟨Z2655,Z7149,Z2655,Z2655⟩⟩,⟨⟨Z492,Z4014,Z492,Z492⟩,⟨(R u71 Z1161 71),Z4924,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5807 u117 117),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7391,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z655,Z4262,Z655,Z655⟩,⟨Z1393,(R Z5204 u117 117),Z1393,Z1393⟩,⟨Z2269,Z6788,Z2269,Z2269⟩,⟨Z3323,(R Z7714 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3620,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z809,Z4591,Z809,Z809⟩,⟨(R u114 Z1755 114),(R Z5386 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2498,Z6980,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z367 71),Z3832,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4790,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1961,Z5627,Z1961,Z1961⟩,⟨(R u114 Z2694 114),Z7187,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,⟨Z1210,Z4947,Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z6337,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z7471,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z696,(R Z4297 u117 117),Z696,Z696⟩,⟨(R u93 Z1487 93),Z5242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,⟨Z3388,(R Z7813 u44 44),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3424,Z7825,(R u1 Z7 1)⟩,⟨(R Z704 u94 94),Z4307,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5260,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6856,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u1 Z823 1),Z4603,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨(R Z2506 u128 128),Z7022,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨(R Z1044 u29 29),Z4797,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1968,Z5636,Z1968,Z1968⟩,⟨Z2725,Z7199,Z2725,Z2725⟩⟩,⟨⟨Z545,Z4071,Z545,Z545⟩,⟨(R u84 Z1225 84),Z4957,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6677,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7481,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,Z7847,(R u65 Z28 65)⟩,⟨(R u71 Z742 71),Z4363,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z5285,Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6875,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z297,Z3707,Z297,Z297⟩,⟨(R (R Z886 u20 20) u50 50),Z4655,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1824 36),Z5456,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u114 Z2605 114),Z7060,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,⟨Z1100,(R Z4834 u117 117),Z1100,Z1100⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7265,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,⟨(R u28 Z1299 28),Z5013,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2204,Z6732,Z2204,Z2204⟩,⟨(R u121 Z3058 121),(R Z7563 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z778,Z4464,Z778,Z778⟩,⟨Z1640,Z5322,Z1640,Z1640⟩,⟨(R u63 Z2420 63),Z6893,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u71 Z322 71),Z3754,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z917,(R Z4716 u117 117),Z917,Z917⟩,⟨Z1893,Z5483,Z1893,Z1893⟩,⟨Z2637,Z7110,Z2637,Z2637⟩⟩,⟨⟨Z481,Z3986,Z481,Z481⟩,⟨(R u7 Z1132 7),Z4876,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u36 Z2036 36) 56),Z5772,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7289 u44 44),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u93 Z628 93),Z4224,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1379,(R Z5047 u117 117),Z1379,Z1379⟩,⟨Z2230,Z6758,Z2230,Z2230⟩,⟨(R u63 Z3228 63),(R Z7628 u44 44),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3582,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z798,Z4548,Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5369 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6925,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3805,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1000 84),Z4774,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1945 u46 46),Z5609,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2660,Z7158,Z2660,Z2660⟩⟩,⟨⟨Z514,Z4023,Z514,Z514⟩,⟨(R u71 Z1171 71),Z4930,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5821,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2936 57),Z7418,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4274,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1401 28),Z5213,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2278,Z6793,Z2278,Z2278⟩,⟨Z3352,Z7780,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R Z7829 u44 44),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),Z4327,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1518 62),Z5266,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2325,Z6860,Z2325,Z2325⟩⟩,⟨⟨Z268,Z3654,Z268,Z268⟩,⟨(R u65 Z840 65),Z4622,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5408 u117 117),Z1791,Z1791⟩,⟨(R u57 Z2525 57),Z7028,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3860,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1054 93),Z4804,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1973,Z5710,Z1973,Z1973⟩,⟨(R Z2741 u61 61),Z7210,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u28 Z549 28),Z4086,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1265 121),(R Z4962 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z6713,Z2164,Z2164⟩,⟨(R u57 Z3020 57),(R Z7485 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7852,(R u65 Z32 65)⟩,⟨(R u71 Z749 71),Z4434,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u126 Z2393 126),(R Z6879 u44 44),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3713,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4665,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u36 Z1831 36),Z5464,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7073,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1105,Z4851,Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z5743 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7270,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z587,Z4194,Z587,Z587⟩,⟨Z1322,Z5019,Z1322,Z1322⟩,⟨(R Z2213 u44 44),Z6740,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3071,Z7603,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z782,Z4522,Z782,Z782⟩,⟨(R (R Z1656 u94 94) u128 128),Z5342,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2432,(R Z6897 u44 44),Z2432,Z2432⟩⟩,⟨⟨(R u71 Z327 71),Z3759,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z942 u20 20),Z4738,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z5490 u117 117),Z1902,Z1902⟩,⟨Z2643,Z7120,Z2643,Z2643⟩⟩,⟨⟨Z485,Z3991,Z485,Z485⟩,⟨(R u7 Z1141 7),Z4884,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z5789,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2884 56),Z7300,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4239 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1386,Z5195,Z1386,Z1386⟩,⟨Z2235,Z6762,Z2235,Z2235⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7665,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3606,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z802,Z4570,Z802,Z802⟩,⟨(R u36 Z1714 36),Z5375,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6934,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1008 84),Z4779,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1950 u46 46),Z5615,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2664,Z7165,Z2664,Z2664⟩⟩,⟨⟨Z519,(R Z4035 u117 117),Z519,Z519⟩,⟨Z1182,Z4937,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5843 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z7457 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z679,Z4282,Z679,Z679⟩,⟨(R u28 Z1410 28),(R Z5218 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2287,Z6809,Z2287,Z2287⟩,⟨Z3372,(R Z7799 u44 44),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R Z7833 u44 44),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),Z4339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),Z5272,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2344 u125 125),Z6864,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z289,Z3665,Z289,Z289⟩,⟨(R u65 Z851 65),(R Z4634 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u100 100),Z5433,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2547 121),Z7038,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3864,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,(R Z4809 u117 117),Z1077,Z1077⟩,⟨Z1977,Z5717,Z1977,Z1977⟩,⟨Z2772,(R Z7223 u44 44),Z2772,Z2772⟩⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4983,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2177,Z6718,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7520,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z762,Z4442,Z762,Z762⟩,⟨(R u28 Z1611 28),Z5305,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2402,Z6884,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z314 7),Z3719,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z902 84),(R Z4695 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5469 u117 117),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2620,(R Z7078 u44 44),Z2620,Z2620⟩⟩,⟨⟨Z467,Z3886,Z467,Z467⟩,⟨Z1118,Z4857,Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2832 56),Z7276,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z595 u92 92),Z4210,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5027,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2220,Z6746,Z2220,Z2220⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7613,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z787,Z4527,Z787,Z787⟩,⟨(R u1 Z1672 1),Z5347,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u127 127),Z6909,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3763,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z947 84),Z4743,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u117 117),(R Z5504 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2649,Z7145,Z2649,Z2649⟩⟩,⟨⟨Z489,Z4007,Z489,Z489⟩,⟨(R u7 Z1148 7),(R Z4899 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5797,Z2071,Z2071⟩,⟨(R u56 Z2897 56),Z7338,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z652,Z4254,Z652,Z652⟩,⟨(R Z1390 u92 92),Z5200,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z6777,Z2239,Z2239⟩,⟨Z3319,(R Z7701 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3613,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z806,Z4583,Z806,Z806⟩,⟨Z1743,Z5382,Z1743,Z1743⟩,⟨Z2489,Z6943,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z364 71),Z3829,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4786,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R Z5621 u117 117),Z1957,Z1957⟩,⟨(R u56 (R u36 Z2672 36) 56),(R Z7169 u44 44),(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩⟩,⟨⟨Z526,Z4055,Z526,Z526⟩,⟨(R u56 Z1198 56),Z4943,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2117 121),Z6057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z7465,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z685,Z4288,Z685,Z685⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5238,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R Z2292 u100 100),Z6815,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3384,(R Z7808 u44 44),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7843 u44 44),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z4351,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1580 93),Z5278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2377 126),Z6868,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z293,Z3674,Z293,Z293⟩,⟨Z859,Z4643,Z859,Z859⟩,⟨Z1817,Z5438,Z1817,Z1817⟩,⟨(R u114 Z2593 114),Z7048,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,Z4829,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7261 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z573,Z4103,Z573,Z573⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4989,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2186 u122 122),(R Z6727 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3034 57),(R Z7557 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z771,(R Z4455 u117 117),Z771,Z771⟩,⟨(R u28 Z1618 28),Z5317,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u63 Z2409 63),Z6888,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u71 Z318 71),Z3737,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z907,Z4704,Z907,Z907⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2632,Z7090,Z2632,Z2632⟩⟩,⟨⟨Z476,Z3975,Z476,Z476⟩,⟨(R Z1126 u94 94),Z4868,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5764 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2843 63),Z7285,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨(R u28 Z1347 28),Z5034,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2224,Z6751,Z2224,Z2224⟩,⟨(R u62 Z3192 62),Z7624,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z794,(R Z4538 u117 117),Z794,Z794⟩,⟨(R u65 Z1695 65),Z5364,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),(R Z6913 u44 44),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3787,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z958,Z4768,Z958,Z958⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨Z2656,Z7153,Z2656,Z2656⟩⟩,⟨⟨Z493,Z4015,Z493,Z493⟩,⟨(R u71 Z1163 71),Z4926,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z5809,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7392 u44 44),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z657,Z4263,Z657,Z657⟩,⟨(R u28 Z1395 28),Z5206,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,(R Z6789 u44 44),Z2271,Z2271⟩,⟨Z3326,Z7716,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3642,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z810,Z4594,Z810,Z810⟩,⟨Z1756,Z5388,Z1756,Z1756⟩,⟨(R Z2501 u128 128),Z6990,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4791,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1962,(R Z5628 u117 117),Z1962,Z1962⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7194,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z540,Z4060,Z540,Z540⟩,⟨(R u84 Z1213 84),(R Z4948 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2125 121),Z6341,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4298 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5243 u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2310,Z6823,Z2310,Z2310⟩,⟨Z3390,Z7817,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44632 ok44632)
